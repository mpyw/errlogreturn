// Package srcssa builds the SSA of the package a pass analyzes.
package srcssa

import (
	"go/ast"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/ctrlflow"
	"golang.org/x/tools/go/ssa"
)

// Build builds the SSA of the package of pass and lists its functions, as
// buildssa does: the declared ones in source order, each followed by its
// function literals, then the literals of package-level variables.
//
// It differs from buildssa in one way. buildssa declares every function,
// method, variable, constant and type of every direct import, for each package
// again, which took more memory than the bodies of the package itself (#83).
// Build declares the functions and variables that the package names. The
// builder asks for no other member: it makes a method on demand, and reads a
// constant or a type from the type information.
func Build(pass *analysis.Pass, cfgs *ctrlflow.CFGs) []*ssa.Function {
	prog := ssa.NewProgram(pass.Fset, ssa.BuilderMode(0))
	prog.SetNoReturn(cfgs.NoReturn)

	named := namedImports(pass)
	for _, p := range pass.Pkg.Imports() {
		createImport(prog, p, named[p])
	}
	pkg := prog.CreatePackage(pass.Pkg, pass.Files, pass.TypesInfo, false)
	pkg.Build()

	var fns []*ssa.Function
	var add func(fn *ssa.Function)
	add = func(fn *ssa.Function) {
		fns = append(fns, fn)
		for _, lit := range fn.AnonFuncs {
			add(lit)
		}
	}
	for _, file := range pass.Files {
		for _, decl := range file.Decls {
			if decl, ok := decl.(*ast.FuncDecl); ok {
				add(prog.FuncValue(pass.TypesInfo.Defs[decl.Name].(*types.Func)))
			}
		}
	}
	for _, lit := range pkg.Func("init").AnonFuncs {
		add(lit)
	}
	return fns
}

// namedImports lists the functions and variables of other packages that the
// package of pass names, by package.
func namedImports(pass *analysis.Pass) map[*types.Package]map[types.Object]bool {
	named := make(map[*types.Package]map[types.Object]bool)
	for _, obj := range pass.TypesInfo.Uses {
		p := obj.Pkg()
		if p == nil || p == pass.Pkg || obj.Parent() != p.Scope() {
			continue
		}
		switch obj.(type) {
		case *types.Func, *types.Var:
			if named[p] == nil {
				named[p] = make(map[types.Object]bool)
			}
			named[p][obj] = true
		}
	}
	return named
}

// createImport creates the SSA package of an import with the given members.
//
// CreatePackage takes the members of a package with no syntax from its scope,
// all of them. So the members are declared by syntax, in a const declaration:
// it gives a member no syntax of its own, whatever the kind of its object, so
// the member is the same as one taken from the scope.
func createImport(prog *ssa.Program, p *types.Package, members map[types.Object]bool) {
	info := &types.Info{Defs: make(map[*ast.Ident]types.Object, len(members))}
	spec := &ast.ValueSpec{Names: make([]*ast.Ident, 0, len(members))}
	for obj := range members {
		id := ast.NewIdent(obj.Name())
		info.Defs[id] = obj
		spec.Names = append(spec.Names, id)
	}
	file := &ast.File{Decls: []ast.Decl{&ast.GenDecl{Tok: token.CONST, Specs: []ast.Spec{spec}}}}
	prog.CreatePackage(p, []*ast.File{file}, info, true)
}
