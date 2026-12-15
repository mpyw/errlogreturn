import ErrLogReturn.Model

/-!
# The memory a function writes, and the `writes` of a summary

`summaryWrites` (`internal/summary.go`) lists, for each input of a function, the paths below it
that the function may write: by a store, by a call that writes through what it is handed, and
everything below a pointer it stores in memory (`lose`), unless it stores to the whole of a local
variable that holds an input. A store rooted at a φ-node writes below where each edge points, and
one rooted at local memory that an input is stored to, through a load of it, writes below the last
input stored there (`add`). A caller reads it where a call may have
written memory that a later read sees (`store.Index.clobbers`). It is a may field: it must hold every
path that a run writes. This file gives the memory a meaning and proves that:

* A writer is the SSA of a function, cut to the instructions that `writes` reads (`MInstr`), as one
  list in block order. The rule reads no edge, so a run here is any set of those instructions, and
  every path of the function's graph is one.
* `Writer.Ptr` is where a pointer points on such a run: an input and the access path below it, a
  local variable of the function, or other memory (a package-level variable). A load from memory
  the function did not allocate is the pointer at that access path, which is how a summary names
  it (`internal/store`). A load from a local variable is a pointer that the function stored there.
* `WSys.RealWriteD` is a path that some run writes below an input, by call depth, as
  `Sys.RealFlowD` is for `flows`.
* `WSys.writes_sound`: a table closed under the rule covers every real write, where the checks of
  `Writer.wfB`, which every extracted writer passes, and of `Writer.soundB` hold. `writesFixB` says
  that the table the analyzer stores is closed, and `WSys.stored_sound` applies there.

Not in the model: a pointer that a call returns, `append`, maps, channels, closures, and a value
that the function stores in memory it did not allocate and loads back, which the model reads by its
access path. The analyzer misses a write through the first two as well (#68).

Two worlds state rules that #68 replaced, each a write that the old rule left out of the stored
summary, so a caller was reported for an error that the call overwrote: a write through a φ-node of
two inputs (`phi_miss`), and an interface stored in a local struct and written through after a load
(`ifaceStore_miss`). Three worlds state where the analyzer is still not sound (#68): a variable that
holds one input and then another (`alias_miss`), a cursor stored a pointer it loads (`cursor_miss`),
and a call back into a function being summarized that hands it an interface (`iface_miss`).
`writes_sound` assumes that local memory that holds an input is stored nothing else (`aliasOkB`),
and that no edge of a φ-node is rooted at a φ-node or local memory (`phiFlatB`). The rule follows
such an edge too, and stops at a φ-node it is already following.
-/

namespace ErrLogReturn

/-- A path below a pointer, as `internal/store` encodes it: a field by its index (0 and up), an
element at an index that is not a constant (`store.Elem`, -1), the pointer held there
(`store.Deref`, -2), or the element at the constant index `n` (-3 - n). -/
abbrev Path := List Int

def elemStep : Int := -1
def derefStep : Int := -2

/-- The step of an element: its constant index, or `elemStep` for an index that is not one. -/
def kStep : Option Nat → Int
  | some n => -3 - (n : Int)
  | none => elemStep

/-- An instruction that `summaryWrites` reads. Each of the first seven defines `x`. -/
inductive MInstr where
  /-- A local variable (`ssa.Alloc`). -/
  | alloc (x : ValId)
  /-- A package-level variable (`ssa.Global`). -/
  | global (x : ValId)
  /-- `&a.f` (`ssa.FieldAddr`). -/
  | field (x a : ValId) (f : Nat)
  /-- `&a[k]` (`ssa.IndexAddr`); `none` is an index that is not a constant. -/
  | index (x a : ValId) (k : Option Nat)
  /-- `*a`, a pointer loaded from memory (`ssa.UnOp` with `*`). -/
  | load (x a : ValId)
  /-- `a` as another pointer type: a type assertion or a conversion. -/
  | cast (x a : ValId)
  /-- A φ-node of pointers. -/
  | phi (x : ValId) (ops : List ValId)
  /-- `*a = v`; `none` stores a value that is not a pointer, such as `nil` or a struct. -/
  | store (a : ValId) (v : Option ValId)
  /-- A call of function `h` of the system, with the pointers it is handed. -/
  | call (h : Nat) (args : List ValId)
  deriving Repr, DecidableEq

def MInstr.dst : MInstr → Option ValId
  | .alloc x => some x
  | .global x => some x
  | .field x _ _ => some x
  | .index x _ _ => some x
  | .load x _ => some x
  | .cast x _ => some x
  | .phi x _ => some x
  | .store _ _ => none
  | .call _ _ => none

/-- A function as `summaryWrites` reads it: its instructions in block order, its inputs (the
parameters), and which of them are interfaces. -/
structure Writer where
  body : List MInstr
  inputs : List ValId
  ifaces : List Bool
  deriving Repr, DecidableEq

/-- A system of writers, numbered by position. -/
abbrev WSys := List Writer

variable {F : Writer}

def Writer.defOf (F : Writer) (x : ValId) : Option MInstr := F.body.find? (·.dst == some x)

/-- `store.Locate`: the value an address starts from, and the path below it. A load, a field and
an element add a step; a type assertion and a conversion add none. -/
def Writer.locate (F : Writer) : Nat → ValId → Option (ValId × Path)
  | 0, _ => none
  | n + 1, x =>
    match F.defOf x with
    | some (.field _ a f) => (F.locate n a).map fun rp => (rp.1, rp.2 ++ [(f : Int)])
    | some (.index _ a k) => (F.locate n a).map fun rp => (rp.1, rp.2 ++ [kStep k])
    | some (.load _ a) => (F.locate n a).map fun rp => (rp.1, rp.2 ++ [derefStep])
    | some (.cast _ a) => F.locate n a
    | _ => some (x, [])

def Writer.loc (F : Writer) (x : ValId) : Option (ValId × Path) := F.locate (F.body.length + 1) x

def Writer.isAlloc (F : Writer) (x : ValId) : Bool := F.body.contains (.alloc x)

def Writer.isIface (F : Writer) (x : ValId) : Bool :=
  (F.inputs.zip F.ifaces).any fun pb => pb.1 == x && pb.2

/-- The input that local memory holds at the path `p` below the variable `y`: the last input
stored at that path, in block order (`alias`). `alias_miss` is where a variable stored one input and
then another is not the last alone. -/
def Writer.lastAt (F : Writer) (y : ValId) (p : Path) : Option Nat :=
  F.body.foldl (fun acc i =>
    match i with
    | .store a (some v) =>
      if F.loc a == some (y, p) then
        match F.inputs.findIdx? (· == v) with
        | some j => some j
        | none => acc
      else acc
    | _ => acc) none

/-- `store.Same`: two paths of one length whose steps are the same, or an element and a constant
index. -/
def sameB : Path → Path → Bool
  | [], [] => true
  | a :: p, b :: q =>
    (a == b || (a == elemStep && decide (b ≤ -3)) || (b == elemStep && decide (a ≤ -3))) && sameB p q
  | _, _ => false

/-- A path cut at its first load: the steps before it, and the steps after it. -/
def splitDeref : Path → Option (Path × Path)
  | [] => none
  | s :: p => if s == derefStep then some ([], p) else (splitDeref p).map fun q => (s :: q.1, q.2)

/-- The inputs that local memory holds at the path `pa` below the local variable `y` (`alias`): at
each path stored to, through no loaded pointer, that may be `pa`, the last input stored there
(`lastAt`). -/
def Writer.aliasesAt (F : Writer) (y : ValId) (pa : Path) : List Nat :=
  (List.range F.inputs.length).filter fun j =>
    F.isAlloc y &&
      F.body.any fun i =>
        match i with
        | .store a (some _) =>
          match F.loc a with
          | some (r, p) => r == y && !p.contains derefStep && sameB p pa && F.lastAt y p == some j
          | none => false
        | _ => false

/-- `alias[in.Addr]` at the empty path: the whole of a local variable that holds an input. A store
there loses nothing. -/
def Writer.aliasAddr (F : Writer) (a : ValId) : Bool := F.isAlloc a && (F.lastAt a []).isSome

def Writer.isPhi (F : Writer) (x : ValId) : Bool :=
  match F.defOf x with
  | some (.phi _ _) => true
  | _ => false

def Writer.phiOps (F : Writer) (x : ValId) : List ValId :=
  match F.defOf x with
  | some (.phi _ ops) => ops
  | _ => []

/-- `add` for input `j` at a root that is no φ-node: a path below `r`, when `r` is input `j`, or
local memory that holds the input where the path first loads a pointer. -/
def Writer.addBase (F : Writer) (j : Nat) (r : ValId) (path : Path) : List Path :=
  if F.inputs[j]? == some r then [path]
  else if F.inputs.contains r then []
  else
    match splitDeref path with
    | some (pa, rest) => if (F.aliasesAt r pa).contains j then [rest] else []
    | none => []

/-- `add`, with the φ-nodes being followed in `seen`: at a φ-node, the path below where each edge
points. -/
def Writer.addV (F : Writer) : Nat → List ValId → Nat → ValId → Path → List Path
  | 0, _, j, r, path => F.addBase j r path
  | n + 1, seen, j, r, path =>
    if F.isPhi r then
      if seen.contains r then []
      else (F.phiOps r).flatMap fun o =>
        match F.loc o with
        | some (r', b) => F.addV n (r :: seen) j r' (b ++ path)
        | none => []
    else F.addBase j r path

/-- `add` for input `j`: the paths below input `j` that a write at `path` below `r` writes. -/
def Writer.add (F : Writer) (j : Nat) (r : ValId) (path : Path) : List Path :=
  F.addV (F.body.length + 1) [] j r path

/-- `hit`: the path `rel` below where `x` points. -/
def Writer.hit (F : Writer) (j : Nat) (x : ValId) (rel : Path) : List Path :=
  match F.loc x with
  | some (r, base) => F.add j r (base ++ rel)
  | none => []

/-- The stores rooted at input `j` (`idx.Rooted` of the input). -/
def Writer.rootedPart (F : Writer) (j : Nat) : List Path :=
  F.body.flatMap fun i =>
    match i with
    | .store a _ =>
      match F.loc a with
      | some (r, p) => if F.inputs.contains r then F.add j r p else []
      | none => []
    | _ => []

/-- The stores rooted elsewhere: at local memory that holds input `j`, or at a φ-node (`idx.Rooted`
of the variable and of the φ-node). -/
def Writer.aliasPart (F : Writer) (j : Nat) : List Path :=
  F.body.flatMap fun i =>
    match i with
    | .store a _ =>
      match F.loc a with
      | some (r, p) => if F.inputs.contains r then [] else F.add j r p
      | none => []
    | _ => []

/-- The scan: a call writes what its callee writes below each argument, read from `v`
(`calleeWrites`), and a store of a pointer that is not an interface writes everything below it
(`lose`), unless it stores to the whole of a local variable that holds an input (`aliasAddr`), as a
cursor that steps from the input does. -/
def Writer.scanPart (F : Writer) (v : Nat → Nat → List Path) (j : Nat) : List Path :=
  F.body.flatMap fun i =>
    match i with
    | .call h args =>
      (List.range args.length).flatMap fun k =>
        match args[k]? with
        | some a => (v h k).flatMap (F.hit j a)
        | none => []
    | .store a (some w) =>
      if F.aliasAddr a then []
      else if F.isIface w then []
      else F.hit j w []
    | _ => []

/-- The paths that `summaryWrites` adds for input `j`, in its order, reading the callees' writes
from `v`. -/
def Writer.contribs (F : Writer) (v : Nat → Nat → List Path) (j : Nat) : List Path :=
  F.rootedPart j ++ F.aliasPart j ++ F.scanPart v j

/-- `summaryMaxPaths`. -/
def summaryMaxPaths : Nat := 8

/-- `summaryAddPath`: keep `p` unless a path kept is a prefix of it, drop the paths it is a prefix
of, and past `summaryMaxPaths` paths, keep the empty path alone, which is everything. -/
def addPath (ps : List Path) (p : Path) : List Path :=
  if ps.any (·.isPrefixOf p) then ps
  else
    let kept := ps.filter fun q => !p.isPrefixOf q
    if kept.length ≥ summaryMaxPaths then [[]] else kept ++ [p]

/-- `summaryWrites` of input `j`. -/
def Writer.writesBy (F : Writer) (v : Nat → Nat → List Path) (j : Nat) : List Path :=
  (F.contribs v j).foldl addPath []

/-! ## The order the analyzer meets the writers in

`checker.summary` stores the entry of a function before it fills it in, and the entry says that the
function writes everything below each input that is a pointer and not an interface. A call that
comes back to a function being summarized reads that. -/

/-- The callees of a writer, in the order its calls are met (`summaryLogs` asks for them, before
`summaryWrites` reads them). -/
def Writer.asks (F : Writer) : List Nat :=
  F.body.filterMap fun i =>
    match i with
    | .call h _ => some h
    | _ => none

abbrev WMemo := List (Nat × List (List Path))

def WMemo.get? (m : WMemo) (g : Nat) : Option (List (List Path)) := (m.find? (·.1 == g)).map (·.2)

def WMemo.add (m : WMemo) (g : Nat) (w : List (List Path)) : WMemo :=
  if (m.get? g).isSome then m else m ++ [(g, w)]

/-- The entry of a function being summarized: everything below an input that is a pointer, and
nothing below an interface. -/
def WSys.inProgress (S : WSys) (h k : Nat) : List Path :=
  match S[h]? with
  | some F => if F.ifaces.getD k false then [] else [[]]
  | none => []

/-- What a writer reads of input `k` of `h`: its summary when that is complete, and the entry
being summarized otherwise. -/
def WSys.view (S : WSys) (m : WMemo) (h k : Nat) : List Path :=
  match m.get? h with
  | some w => w.getD k []
  | none => S.inProgress h k

/-- `checker.summary` for `writes`. -/
def WSys.summarize (S : WSys) : Nat → List Nat → WMemo → Nat → WMemo
  | 0, _, m, _ => m
  | fuel + 1, stack, m, g =>
    if (m.get? g).isSome || stack.contains g then m
    else
      match S[g]? with
      | none => m
      | some F =>
        let m1 := F.asks.foldl (fun m h => S.summarize fuel (g :: stack) m h) m
        m1.add g ((List.range F.inputs.length).map fun j => F.writesBy (S.view m1) j)

/-- `Run`: the writers in source order. -/
def WSys.analyze (S : WSys) : WMemo :=
  (List.range S.length).foldl (fun m g => S.summarize (S.length + 1) [] m g) []

/-- The table the analyzer stores. -/
def WSys.stored (S : WSys) (g j : Nat) : List Path :=
  ((S.analyze.get? g).bind (·[j]?)).getD []

/-- The stored table is closed under the rule: every path that the rule adds, reading the stored
table, has a prefix in it. -/
def WSys.writesFixB (S : WSys) : Bool :=
  (List.range S.length).all fun g =>
    match S[g]? with
    | none => true
    | some F =>
      (List.range F.inputs.length).all fun j =>
        (F.contribs S.stored j).all fun c => (S.stored g j).any (·.isPrefixOf c)

/-! ## The checks

`wfB` holds of every writer that the extractor builds from Go's SSA: the inputs are distinct and
defined by no instruction, `locate` follows each definition, and no local variable's address is
stored or handed to a call. `soundB` is what the proof needs beyond it, and the analyzer gets wrong
where it fails. -/

/-- `x` is the address of local memory: it is rooted at a local variable and loads nothing. -/
def Writer.localAddr (F : Writer) (x : ValId) : Bool :=
  match F.loc x with
  | some (r, p) => F.isAlloc r && !p.contains derefStep
  | none => false

/-- `locate` of `x` is `locate` of `a` with `s` added. -/
def Writer.locStep (F : Writer) (x a : ValId) (s : List Int) : Bool :=
  match F.loc a, F.loc x with
  | some (r, p), some (r', p') => r' == r && p' == p ++ s
  | _, _ => false

def Writer.locEqB (F : Writer) : Bool :=
  F.inputs.all (fun p => F.loc p == some (p, [])) &&
    F.body.all fun i =>
      match i with
      | .alloc x => F.loc x == some (x, [])
      | .global x => F.loc x == some (x, [])
      | .phi x _ => F.loc x == some (x, [])
      | .field x a f => F.locStep x a [(f : Int)]
      | .index x a k => F.locStep x a [kStep k]
      | .load x a => F.locStep x a [derefStep]
      | .cast x a => F.locStep x a []
      | .store _ _ => true
      | .call _ _ => true

def Writer.wfB (F : Writer) : Bool :=
  F.inputs.length == F.ifaces.length && decide F.inputs.Nodup &&
    F.body.all (fun i => i.dst.all fun x => !F.inputs.contains x) && F.locEqB &&
    F.body.all fun i =>
      match i with
      | .store _ (some v) => !F.localAddr v
      | .call _ args => args.all fun a => !F.localAddr a
      | _ => true

/-- The first check of `wfB` that fails, for the differential test's message. -/
def Writer.wfError (F : Writer) : Option String :=
  if F.inputs.length != F.ifaces.length then some "inputs and ifaces differ in length"
  else if !decide F.inputs.Nodup then some "an input is named twice"
  else if !F.body.all (fun i => i.dst.all fun x => !F.inputs.contains x) then
    some "an instruction defines an input"
  else if !F.locEqB then some "locate does not follow a definition"
  else if !F.wfB then some "a local variable's address is stored or handed to a call"
  else none

/-- No φ-node of pointers: the differential test counts the writers that have one. -/
def Writer.noPhiB (F : Writer) : Bool :=
  F.body.all fun i =>
    match i with
    | .phi _ _ => false
    | _ => true

/-- Each φ-node of pointers is defined once, is no local variable, and each of its edges is rooted at
neither a φ-node nor local memory. -/
def Writer.phiFlatB (F : Writer) : Bool :=
  F.body.all fun i =>
    match i with
    | .phi x ops =>
      F.defOf x == some (.phi x ops) && !F.isAlloc x &&
        ops.all fun o =>
          !F.localAddr o &&
            match F.loc o with
            | some (r, _) => !F.isPhi r
            | none => true
    | _ => true

/-- Local memory that holds an input is stored nothing else: every input stored there is the last
(`lastAt`), and no other value is stored to the whole of a variable that holds an input. A variable
stored two inputs fails it (`alias_miss`), and so does a cursor stored a pointer it loads
(`cursor_miss`). -/
def Writer.aliasOkB (F : Writer) : Bool :=
  F.body.all fun i =>
    match i with
    | .store b (some w) =>
      (match F.loc b with
        | some (y, p) =>
          !(F.isAlloc y && !p.contains derefStep) ||
            (List.range F.inputs.length).all fun k => F.inputs[k]? != some w || F.lastAt y p == some k
        | none => true) &&
        (!F.isAlloc b || F.inputs.contains w || F.lastAt b [] == none)
    | _ => true

def Writer.soundB (F : Writer) : Bool := F.phiFlatB && F.aliasOkB

/-! ## Runs -/

/-- Where a pointer points: into the memory of an input, of a local variable, or other memory. -/
inductive Root where
  | input (j : Nat)
  | var (x : ValId)
  | other
  deriving DecidableEq

/-- A step that a run takes, for the step `a` that the analyzer names: the same, or an element at
some index for an index that is not a constant. -/
def StepOk (a s : Int) : Prop := s = a ∨ (a = elemStep ∧ s ≤ -3)

/-- `x` points to the path `c` below `r` on some run. -/
inductive Writer.Ptr (F : Writer) : ValId → Root → Path → Prop where
  | input {j : Nat} {p : ValId} : F.inputs[j]? = some p → F.Ptr p (.input j) []
  | alloc {x : ValId} : MInstr.alloc x ∈ F.body → F.Ptr x (.var x) []
  | global {x : ValId} : MInstr.global x ∈ F.body → F.Ptr x .other []
  | field {x a : ValId} {f : Nat} {r : Root} {c : Path} :
      MInstr.field x a f ∈ F.body → F.Ptr a r c → F.Ptr x r (c ++ [(f : Int)])
  | index {x a : ValId} {k : Option Nat} {r : Root} {c : Path} {s : Int} :
      MInstr.index x a k ∈ F.body → F.Ptr a r c → StepOk (kStep k) s → F.Ptr x r (c ++ [s])
  /-- A pointer loaded from memory that the function did not allocate: the pointer at that access
  path. -/
  | load {x a : ValId} {r : Root} {c : Path} :
      MInstr.load x a ∈ F.body → F.Ptr a r c → (∀ y, r ≠ .var y) → F.Ptr x r (c ++ [derefStep])
  /-- A pointer loaded from a local variable: one that the function stored there. -/
  | loadVar {x a b v : ValId} {y : ValId} {c : Path} {r : Root} {c' : Path} :
      MInstr.load x a ∈ F.body → F.Ptr a (.var y) c → MInstr.store b (some v) ∈ F.body →
      F.Ptr b (.var y) c → F.Ptr v r c' → F.Ptr x r c'
  | cast {x a : ValId} {r : Root} {c : Path} :
      MInstr.cast x a ∈ F.body → F.Ptr a r c → F.Ptr x r c
  | phi {x o : ValId} {ops : List ValId} {r : Root} {c : Path} :
      MInstr.phi x ops ∈ F.body → o ∈ ops → F.Ptr o r c → F.Ptr x r c

/-- A store of the writer writes the path `c` below input `j`. -/
def Writer.Writes (F : Writer) (j : Nat) (c : Path) : Prop :=
  ∃ a v, MInstr.store a v ∈ F.body ∧ F.Ptr a (.input j) c

/-- A run of `g`, with calls nested at most `d` deep, writes the path `c` below its input `j`: by a
store, or by a call whose callee writes below the input it is handed. -/
def WSys.RealWriteD (S : WSys) : Nat → Nat → Nat → Path → Prop
  | 0, g, j, c => ∃ F, S[g]? = some F ∧ F.Writes j c
  | d + 1, g, j, c => ∃ F, S[g]? = some F ∧ (F.Writes j c ∨
      ∃ h args k a c1 q, MInstr.call h args ∈ F.body ∧ args[k]? = some a ∧
        F.Ptr a (.input j) c1 ∧ S.RealWriteD d h k q ∧ c = c1 ++ q)

/-- The analyzer's path `p` names each step of the path `c` a run takes. -/
def Matches : Path → Path → Prop
  | [], [] => True
  | a :: p, s :: c => StepOk a s ∧ Matches p c
  | _, _ => False

/-- A summary's path `p` covers the path `c`: it names a prefix of it. -/
def Covers (p c : Path) : Prop := ∃ c1 c2, c = c1 ++ c2 ∧ Matches p c1

/-! ## Paths -/

theorem Matches.append : ∀ {p c p' c' : Path}, Matches p c → Matches p' c' → Matches (p ++ p') (c ++ c')
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨hs, h⟩, h' => ⟨hs, Matches.append h h'⟩

theorem Matches.nil_left : ∀ {c : Path}, Matches [] c → c = []
  | [], _ => rfl

theorem Matches.split : ∀ {p r c : Path}, Matches (p ++ r) c →
    ∃ c1 c2, c = c1 ++ c2 ∧ Matches p c1 ∧ Matches r c2
  | [], _, c, h => ⟨[], c, rfl, trivial, h⟩
  | _ :: _, _, _ :: c, ⟨hs, h⟩ =>
    let ⟨c1, c2, he, h1, h2⟩ := Matches.split h
    ⟨_ :: c1, c2, by rw [he]; rfl, ⟨hs, h1⟩, h2⟩

theorem Matches.step {a : Int} : StepOk a a := Or.inl rfl

theorem Matches.refl : ∀ (p : Path), Matches p p
  | [] => trivial
  | _ :: p => ⟨Matches.step, Matches.refl p⟩

theorem Covers.of_matches {p c : Path} (h : Matches p c) : Covers p c := ⟨c, [], by simp, h⟩

theorem Covers.append {p c : Path} (q : Path) : Covers p c → Covers p (c ++ q)
  | ⟨c1, c2, he, hm⟩ => ⟨c1, c2 ++ q, by rw [he, List.append_assoc], hm⟩

theorem Covers.prepend {b c1 p q : Path} (hm : Matches b c1) : Covers p q → Covers (b ++ p) (c1 ++ q)
  | ⟨q1, q2, he, hq⟩ => ⟨c1 ++ q1, q2, by rw [he, List.append_assoc], Matches.append hm hq⟩

theorem Covers.of_prefix {p p' c : Path} (hp : p <+: p') : Covers p' c → Covers p c
  | ⟨c1, c2, he, hm⟩ => by
    obtain ⟨r, rfl⟩ := hp
    obtain ⟨d1, d2, hd, h1, -⟩ := Matches.split hm
    exact ⟨d1, d2 ++ c2, by rw [he, hd, List.append_assoc], h1⟩

/-- Every path added, and every path kept before, has a prefix in what `addPath` keeps. -/
theorem addPath_covers (ps : List Path) (p : Path) :
    ∀ q, q ∈ ps ∨ q = p → ∃ q' ∈ addPath ps p, q' <+: q := by
  intro q hq
  unfold addPath
  by_cases hany : ps.any (·.isPrefixOf p) = true
  · simp only [hany, ite_true]
    rcases hq with hq | rfl
    · exact ⟨q, hq, List.prefix_refl q⟩
    · obtain ⟨q', hq', hp⟩ := List.any_eq_true.mp hany
      exact ⟨q', hq', List.isPrefixOf_iff_prefix.mp hp⟩
  · simp only [Bool.not_eq_true] at hany
    simp only [hany, Bool.false_eq_true, ↓reduceIte]
    split
    · exact ⟨[], by simp, List.nil_prefix⟩
    · rcases hq with hq | rfl
      · by_cases hpq : p.isPrefixOf q = true
        · exact ⟨p, by simp, List.isPrefixOf_iff_prefix.mp hpq⟩
        · exact ⟨q, by simp [hq, hpq], List.prefix_refl q⟩
      · exact ⟨q, by simp, List.prefix_refl q⟩

theorem foldl_addPath_covers : ∀ (l : List Path) (init : List Path),
    ∀ q, q ∈ init ∨ q ∈ l → ∃ q' ∈ l.foldl addPath init, q' <+: q
  | [], init, q, hq => by
    rcases hq with hq | hq
    · exact ⟨q, hq, List.prefix_refl q⟩
    · simp at hq
  | p :: l, init, q, hq => by
    simp only [List.foldl_cons]
    have hstep : ∀ q, q ∈ init ∨ q = p → ∃ q' ∈ addPath init p, q' <+: q := addPath_covers init p
    rcases hq with hq | hq
    · obtain ⟨q1, h1, hp1⟩ := hstep q (Or.inl hq)
      obtain ⟨q2, h2, hp2⟩ := foldl_addPath_covers l (addPath init p) q1 (Or.inl h1)
      exact ⟨q2, h2, hp2.trans hp1⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · obtain ⟨q1, h1, hp1⟩ := hstep q (Or.inr rfl)
        obtain ⟨q2, h2, hp2⟩ := foldl_addPath_covers l (addPath init q) q1 (Or.inl h1)
        exact ⟨q2, h2, hp2.trans hp1⟩
      · exact foldl_addPath_covers l (addPath init p) q (Or.inr hq)

/-- `writesBy` covers every path that the rule adds. -/
theorem Writer.writesBy_covers (F : Writer) (v : Nat → Nat → List Path) (j : Nat) {c : Path}
    (h : c ∈ F.contribs v j) : ∃ p ∈ F.writesBy v j, p <+: c :=
  foldl_addPath_covers _ [] c (Or.inr h)

/-! ## Where a pointer points, and what the rule names it -/

/-- The facts of `wfB` and `soundB` that the proof reads. -/
structure Writer.Ok (F : Writer) : Prop where
  nodup : F.inputs.Nodup
  fresh : ∀ i ∈ F.body, ∀ x, i.dst = some x → x ∉ F.inputs
  locInput : ∀ p ∈ F.inputs, F.loc p = some (p, [])
  locAlloc : ∀ x, MInstr.alloc x ∈ F.body → F.loc x = some (x, [])
  locPhi : ∀ x ops, MInstr.phi x ops ∈ F.body → F.loc x = some (x, [])
  field : ∀ x a f, MInstr.field x a f ∈ F.body → F.locStep x a [(f : Int)] = true
  index : ∀ x a k, MInstr.index x a k ∈ F.body → F.locStep x a [kStep k] = true
  load : ∀ x a, MInstr.load x a ∈ F.body → F.locStep x a [derefStep] = true
  cast : ∀ x a, MInstr.cast x a ∈ F.body → F.locStep x a [] = true
  escStore : ∀ a v, MInstr.store a (some v) ∈ F.body → F.localAddr v = false
  phiDef : ∀ x ops, MInstr.phi x ops ∈ F.body → F.defOf x = some (.phi x ops) ∧ F.isAlloc x = false
  phiOp : ∀ x ops, MInstr.phi x ops ∈ F.body → ∀ o ∈ ops,
    F.localAddr o = false ∧ ∀ r b, F.loc o = some (r, b) → F.isPhi r = false
  aliasLast : ∀ b w y p k, MInstr.store b (some w) ∈ F.body → F.loc b = some (y, p) →
    F.isAlloc y = true → derefStep ∉ p → F.inputs[k]? = some w → F.lastAt y p = some k
  aliasWhole : ∀ b w, MInstr.store b (some w) ∈ F.body → F.isAlloc b = true → w ∉ F.inputs →
    F.lastAt b [] = none

theorem Matches.nil_right : ∀ {p : Path}, Matches p [] → p = []
  | [], _ => rfl

theorem Writer.locStep_spec {x a : ValId} {s : List Int} {r : ValId} {p : Path}
    (h : F.locStep x a s = true) (ha : F.loc a = some (r, p)) : F.loc x = some (r, p ++ s) := by
  unfold Writer.locStep at h
  rw [ha] at h
  cases hx : F.loc x with
  | none => simp [hx] at h
  | some rp =>
    obtain ⟨r', p'⟩ := rp
    simp only [hx, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]

theorem Writer.ok (hw : F.wfB = true) (hs : F.soundB = true) : F.Ok := by
  unfold Writer.wfB at hw
  unfold Writer.soundB at hs
  simp only [Bool.and_eq_true] at hs
  obtain ⟨hs, hal⟩ := hs
  unfold Writer.phiFlatB at hs
  unfold Writer.aliasOkB at hal
  have alias : ∀ b w, MInstr.store b (some w) ∈ F.body → _ := fun b w hx =>
    List.all_eq_true.mp hal _ hx
  simp only [Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨-, hnd⟩, hfr⟩, hloc⟩, hesc⟩ := hw
  unfold Writer.locEqB at hloc
  simp only [Bool.and_eq_true] at hloc
  obtain ⟨hin, hbody⟩ := hloc
  have body : ∀ i ∈ F.body, _ := fun i hi => List.all_eq_true.mp hbody i hi
  have phi : ∀ x ops, MInstr.phi x ops ∈ F.body → _ := fun x ops hx => List.all_eq_true.mp hs _ hx
  refine {
    nodup := of_decide_eq_true hnd
    fresh := ?_
    locInput := fun p hp => by simpa using List.all_eq_true.mp hin p hp
    locAlloc := fun x hx => by simpa using body _ hx
    locPhi := fun x ops hx => by simpa using body _ hx
    field := fun x a f hx => body _ hx
    index := fun x a k hx => body _ hx
    load := fun x a hx => body _ hx
    cast := fun x a hx => body _ hx
    escStore := fun a v hx => by simpa using List.all_eq_true.mp hesc _ hx
    phiDef := ?_
    phiOp := ?_
    aliasLast := ?_
    aliasWhole := ?_ }
  · intro i hi x hx
    have := List.all_eq_true.mp hfr i hi
    rw [hx] at this
    simpa using this
  · intro x ops hx
    have := phi x ops hx
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
    exact ⟨this.1.1, this.1.2⟩
  · intro x ops hx o ho
    have := phi x ops hx
    simp only [Bool.and_eq_true] at this
    have := List.all_eq_true.mp this.2 o ho
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    refine ⟨this.1, fun r b hl => ?_⟩
    have h2 := this.2
    rw [hl] at h2
    simpa using h2
  · intro b w y p k hx hl hy hd hk
    have := (alias b w hx)
    simp only [hl, Bool.and_eq_true] at this
    have h1 := this.1
    simp only [hy, Bool.true_and, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h1
    rcases h1 with h1 | h1
    · simp [hd] at h1
    · have hk' := List.all_eq_true.mp h1 k
        (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hk).1)
      simpa [hk] using hk'
  · intro b w hx hb hw'
    have := alias b w hx
    simp only [Bool.and_eq_true] at this
    simpa [hb, hw'] using this.2

theorem Writer.Ptr.input_lt {x : ValId} {r : Root} {c : Path} (h : F.Ptr x r c) :
    ∀ j, r = .input j → j < F.inputs.length := by
  induction h with
  | input hp => intro j hj; cases hj; exact (List.getElem?_eq_some_iff.mp hp).1
  | alloc _ => intro j hj; cases hj
  | global _ => intro j hj; cases hj
  | field _ _ ih => exact ih
  | index _ _ _ ih => exact ih
  | load _ _ _ ih => exact ih
  | loadVar _ _ _ _ _ _ _ ih => exact ih
  | cast _ _ ih => exact ih
  | phi _ _ _ ih => exact ih

/-- An input points to nothing but itself. -/
theorem Writer.Ok.ptr_input (hok : F.Ok) {i : Nat} {v : ValId} (hv : F.inputs[i]? = some v)
    {r : Root} {c : Path} (h : F.Ptr v r c) : r = .input i ∧ c = [] := by
  have hmem : v ∈ F.inputs := List.mem_of_getElem? hv
  cases h with
  | input hp =>
    have hi : i < F.inputs.length := (List.getElem?_eq_some_iff.mp hv).1
    have := (hok.nodup.getElem?_inj hi).mp (hv.trans hp.symm)
    subst this
    exact ⟨rfl, rfl⟩
  | alloc hm => exact absurd hmem (hok.fresh _ hm v rfl)
  | global hm => exact absurd hmem (hok.fresh _ hm v rfl)
  | field hm _ => exact absurd hmem (hok.fresh _ hm v rfl)
  | index hm _ _ => exact absurd hmem (hok.fresh _ hm v rfl)
  | load hm _ _ => exact absurd hmem (hok.fresh _ hm v rfl)
  | loadVar hm _ _ _ _ => exact absurd hmem (hok.fresh _ hm v rfl)
  | cast hm _ => exact absurd hmem (hok.fresh _ hm v rfl)
  | phi hm _ _ => exact absurd hmem (hok.fresh _ hm v rfl)

theorem kStep_ne_deref (k : Option Nat) : kStep k ≠ derefStep := by
  cases k <;> simp [kStep, derefStep, elemStep] <;> omega

/-- A pointer into a local variable is rooted at the variable, and loads nothing: no local
variable's address is stored, so none is loaded, and no φ-node merges one. -/
theorem Writer.Ok.ptr_var (hok : F.Ok) {x : ValId} {r : Root} {c : Path} (h : F.Ptr x r c) :
    ∀ y, r = .var y →
      ∃ b, F.loc x = some (y, b) ∧ Matches b c ∧ F.isAlloc y = true ∧ derefStep ∉ b := by
  induction h with
  | input _ => intro y hy; cases hy
  | @alloc x hm =>
    intro y hy
    cases hy
    exact ⟨[], hok.locAlloc x hm, trivial, by simp [Writer.isAlloc, hm], by simp⟩
  | global _ => intro y hy; cases hy
  | @field x a f r c hm _ ih =>
    intro y hy
    obtain ⟨b, hb, hmb, hal, hd⟩ := ih y hy
    refine ⟨b ++ [(f : Int)], F.locStep_spec (hok.field x a f hm) hb,
      Matches.append hmb (Matches.refl _), hal, ?_⟩
    intro hm'
    rcases List.mem_append.mp hm' with hm' | hm'
    · exact hd hm'
    · simp [derefStep] at hm'
  | @index x a k r c s hm _ hs ih =>
    intro y hy
    obtain ⟨b, hb, hmb, hal, hd⟩ := ih y hy
    refine ⟨b ++ [kStep k], F.locStep_spec (hok.index x a k hm) hb,
      Matches.append hmb ⟨hs, trivial⟩, hal, ?_⟩
    simp only [List.mem_append, hd, List.mem_singleton, false_or]
    exact fun h => kStep_ne_deref k h.symm
  | load _ _ hnv _ => intro y hy; exact absurd hy (hnv y)
  | @loadVar x a b v y' c r c' hm _ hst _ _ _ _ ihv =>
    intro y hy
    obtain ⟨bv, hlv, -, hal, hd⟩ := ihv y hy
    have := hok.escStore b v hst
    simp [Writer.localAddr, hlv, hal, hd] at this
  | @cast x a r c hm _ ih =>
    intro y hy
    obtain ⟨b, hb, hmb, hal, hd⟩ := ih y hy
    exact ⟨b, by simpa using F.locStep_spec (hok.cast x a hm) hb, hmb, hal, hd⟩
  | @phi x o ops r c hm ho _ ih =>
    intro y hy
    obtain ⟨b, hb, -, hal, hd⟩ := ih y hy
    have := (hok.phiOp x ops hm o ho).1
    simp [Writer.localAddr, hb, hal, hd] at this

theorem Writer.alloc_of_isAlloc {y : ValId} (h : F.isAlloc y = true) : MInstr.alloc y ∈ F.body := by
  simpa [Writer.isAlloc] using h

theorem Writer.defOf_spec {x : ValId} {i : MInstr} (h : F.defOf x = some i) :
    i ∈ F.body ∧ i.dst = some x := by
  unfold Writer.defOf at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- An input is no φ-node. -/
theorem Writer.Ok.isPhi_input (hok : F.Ok) {p : ValId} (hp : p ∈ F.inputs) : F.isPhi p = false := by
  unfold Writer.isPhi
  cases hd : F.defOf p with
  | none => rfl
  | some i =>
    obtain ⟨hm, hx⟩ := F.defOf_spec hd
    exact absurd hp (hok.fresh i hm p hx)

/-- A local variable is no φ-node. -/
theorem Writer.Ok.isPhi_alloc (hok : F.Ok) {y : ValId} (hy : F.isAlloc y = true) :
    F.isPhi y = false := by
  unfold Writer.isPhi
  cases hd : F.defOf y with
  | none => rfl
  | some i =>
    obtain ⟨hm, hx⟩ := F.defOf_spec hd
    cases i with
    | phi x ops =>
      simp only [MInstr.dst, Option.some.injEq] at hx
      subst hx
      rw [(hok.phiDef x ops hm).2] at hy
      exact absurd hy (by decide)
    | _ => rfl

theorem Writer.addV_base {r : ValId} (h : F.isPhi r = false) :
    ∀ n seen j path, F.addV n seen j r path = F.addBase j r path
  | 0, _, _, _ => rfl
  | _ + 1, _, _, _ => by simp [Writer.addV, h]

theorem Writer.add_base {r : ValId} (h : F.isPhi r = false) (j : Nat) (path : Path) :
    F.add j r path = F.addBase j r path := F.addV_base h _ _ _ _

theorem Writer.addBase_input {j : Nat} {p : ValId} (path : Path) (hp : F.inputs[j]? = some p) :
    F.addBase j p path = [path] := by
  simp [Writer.addBase, hp]

theorem splitDeref_append : ∀ {pa : Path} (b : Path), derefStep ∉ pa →
    splitDeref (pa ++ derefStep :: b) = some (pa, b)
  | [], b, _ => by simp [splitDeref]
  | s :: pa, b, h => by
    simp only [List.mem_cons, not_or] at h
    have hs : (s == derefStep) = false := by simpa using Ne.symm h.1
    simp [splitDeref, hs, splitDeref_append b h.2]

theorem Writer.addBase_alias {j : Nat} {y : ValId} {pa : Path} (b : Path) (hy : y ∉ F.inputs)
    (hd : derefStep ∉ pa) (ha : j ∈ F.aliasesAt y pa) : F.addBase j y (pa ++ derefStep :: b) = [b] := by
  have hj : (F.inputs[j]? == some y) = false := by
    cases h : F.inputs[j]? with
    | none => rfl
    | some z =>
      have : z ≠ y := fun e => hy (e ▸ List.mem_of_getElem? h)
      simp [this]
  have hc : F.inputs.contains y = false := by simpa using hy
  simp [Writer.addBase, hj, hy, splitDeref_append b hd, ha]

/-- Two paths that name each step of one path are the same (`store.Same`). -/
theorem sameB_of_matches : ∀ {c p q : Path}, Matches p c → Matches q c → sameB p q = true := by
  intro c
  induction c with
  | nil => intro p q hp hq; cases p <;> cases q <;> simp_all [Matches, sameB]
  | cons s c ih =>
    intro p q hp hq
    cases p with
    | nil => exact absurd hp (by simp [Matches])
    | cons a p =>
      cases q with
      | nil => exact absurd hq (by simp [Matches])
      | cons b q =>
        obtain ⟨ha, hp⟩ := hp
        obtain ⟨hb, hq⟩ := hq
        simp only [sameB, ih hp hq, Bool.and_true]
        unfold StepOk elemStep at ha hb
        unfold elemStep
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
        omega

theorem Covers.nil : Covers [] [] := ⟨[], [], rfl, trivial⟩

theorem Covers.cons {a s : Int} {rel crel : Path} (hs : StepOk a s) :
    Covers rel crel → Covers (a :: rel) (s :: crel)
  | ⟨c1, c2, he, hm⟩ => ⟨s :: c1, c2, by rw [he]; rfl, ⟨hs, hm⟩⟩

/-- What the rule names a pointer into input `j`: where it is rooted, so that the rule's `add` there
covers each path below it that a run writes (`N`), or a path that the rule adds already covers it
(`C`). -/
def Writer.Named (F : Writer) (j : Nat) (x : ValId) (c : Path) : Prop :=
  ∃ y b, F.loc x = some (y, b) ∧
    ∀ rel crel, Covers rel crel → ∃ q ∈ F.add j y (b ++ rel), Covers q (c ++ crel)

theorem Writer.Named.step {j : Nat} {x a : ValId} {c : Path} {st s : Int}
    (hl : F.locStep x a [st] = true) (hs : StepOk st s) : F.Named j a c → F.Named j x (c ++ [s])
  | ⟨y, b, ha, h⟩ => ⟨y, b ++ [st], F.locStep_spec hl ha, fun rel crel hc => by
      obtain ⟨q, hq, hcq⟩ := h (st :: rel) (s :: crel) (Covers.cons hs hc)
      exact ⟨q, by simpa using hq, by simpa using hcq⟩⟩

theorem Writer.Ok.ptr_named (hok : F.Ok) (v : Nat → Nat → List Path) {x : ValId} {r : Root}
    {c : Path} (h : F.Ptr x r c) : ∀ j, r = .input j →
      F.Named j x c ∨ (∃ p ∈ F.contribs v j, Covers p c) := by
  induction h with
  | @input j' p hp =>
    intro j hj
    cases hj
    have hpi := List.mem_of_getElem? hp
    refine Or.inl ⟨p, [], hok.locInput p hpi, fun rel crel hc => ⟨rel, ?_, by simpa using hc⟩⟩
    rw [F.add_base (hok.isPhi_input hpi), List.nil_append, F.addBase_input _ hp]
    simp
  | alloc _ => intro j hj; cases hj
  | global _ => intro j hj; cases hj
  | @field x a f r c hm _ ih =>
    intro j hj
    rcases ih j hj with hn | ⟨p, hp, hc⟩
    · exact Or.inl (hn.step (hok.field x a f hm) Matches.step)
    · exact Or.inr ⟨p, hp, hc.append _⟩
  | @index x a k r c s hm _ hs ih =>
    intro j hj
    rcases ih j hj with hn | ⟨p, hp, hc⟩
    · exact Or.inl (hn.step (hok.index x a k hm) hs)
    · exact Or.inr ⟨p, hp, hc.append _⟩
  | @load x a r c hm _ _ ih =>
    intro j hj
    rcases ih j hj with hn | ⟨p, hp, hc⟩
    · exact Or.inl (hn.step (hok.load x a hm) Matches.step)
    · exact Or.inr ⟨p, hp, hc.append _⟩
  | @loadVar x a b w y' c r c' hm ha hst hb hw _ _ ihw =>
    intro j hj
    obtain ⟨bb, hlb, hmbb, hal, hdb⟩ := hok.ptr_var hb y' rfl
    obtain ⟨ba, hla, hmba, -, hda⟩ := hok.ptr_var ha y' rfl
    have hym : MInstr.alloc y' ∈ F.body := F.alloc_of_isAlloc hal
    have hyi : y' ∉ F.inputs := hok.fresh _ hym y' rfl
    by_cases hin : w ∈ F.inputs
    · obtain ⟨i, hwi⟩ := List.mem_iff_getElem?.mp hin
      obtain ⟨hri, hc'⟩ := hok.ptr_input hwi hw
      rw [hj] at hri
      cases hri
      subst hc'
      have hlx := F.locStep_spec (hok.load x a hm) hla
      have hlast := hok.aliasLast b w y' bb j hst hlb hal hdb hwi
      have hmem : j ∈ F.aliasesAt y' ba := by
        unfold Writer.aliasesAt
        simp only [List.mem_filter, List.mem_range, hal, Bool.true_and]
        refine ⟨(List.getElem?_eq_some_iff.mp hwi).1, List.any_eq_true.mpr ⟨.store b (some w), hst, ?_⟩⟩
        simp [hlb, hdb, sameB_of_matches hmbb hmba, hlast]
      refine Or.inl ⟨y', ba ++ [derefStep], hlx, fun rel crel hc => ⟨rel, ?_, by simpa using hc⟩⟩
      rw [F.add_base (hok.isPhi_alloc hal), List.append_assoc, List.singleton_append,
        F.addBase_alias rel hyi hda hmem]
      simp
    · have hif : F.isIface w = false := by
        cases hi : F.isIface w with
        | false => rfl
        | true =>
          unfold Writer.isIface at hi
          obtain ⟨pb, hpb, he⟩ := List.any_eq_true.mp hi
          simp only [Bool.and_eq_true, beq_iff_eq] at he
          exact absurd (he.1 ▸ (List.of_mem_zip hpb).1) hin
      have hadd : F.aliasAddr b = false := by
        unfold Writer.aliasAddr
        cases hb' : F.isAlloc b with
        | false => rfl
        | true => simp [hok.aliasWhole b w hst hb' hin]
      have hmem : ∀ q, q ∈ F.hit j w [] → q ∈ F.contribs v j := by
        intro q hq
        unfold Writer.contribs Writer.rootedPart Writer.aliasPart Writer.scanPart
        simp only [List.mem_append, List.mem_flatMap]
        refine Or.inr ⟨.store b (some w), hst, ?_⟩
        simp [hif, hadd, hq]
      rcases ihw j hj with ⟨yw, bw, hlw, hw'⟩ | hc
      · obtain ⟨q, hq, hcq⟩ := hw' [] [] Covers.nil
        refine Or.inr ⟨q, hmem _ ?_, by simpa using hcq⟩
        simpa [Writer.hit, hlw] using hq
      · exact Or.inr hc
  | @cast x a r c hm _ ih =>
    intro j hj
    rcases ih j hj with ⟨y, b, hl, hn⟩ | hc
    · exact Or.inl ⟨y, b, by simpa using F.locStep_spec (hok.cast x a hm) hl, hn⟩
    · exact Or.inr hc
  | @phi x o ops r c hm ho _ ih =>
    intro j hj
    rcases ih j hj with ⟨y, b, hl, hn⟩ | hc
    · refine Or.inl ⟨x, [], hok.locPhi x ops hm, fun rel crel hc => ?_⟩
      obtain ⟨q, hq, hcq⟩ := hn rel crel hc
      have hyp := (hok.phiOp x ops hm o ho).2 y b hl
      rw [F.add_base hyp] at hq
      refine ⟨q, ?_, hcq⟩
      have hdef := (hok.phiDef x ops hm).1
      have hpx : F.isPhi x = true := by simp [Writer.isPhi, hdef]
      have hops : F.phiOps x = ops := by simp [Writer.phiOps, hdef]
      have hlen : ∃ n, F.body.length + 1 = n + 1 := ⟨_, rfl⟩
      obtain ⟨n, hn'⟩ := hlen
      unfold Writer.add
      rw [hn']
      simp only [Writer.addV, hpx, hops, List.contains_nil, Bool.false_eq_true, ↓reduceIte,
        List.nil_append, List.mem_flatMap]
      refine ⟨o, ho, ?_⟩
      rw [hl]
      dsimp only
      rw [F.addV_base hyp]
      exact hq
    · exact Or.inr hc

/-- **A table that the rule keeps covers every real write.** When every path that the rule adds,
reading `t` for the callees, has a prefix in `t`, each path that some run of a function writes below
its input, at any call depth, is covered by `t`. -/
theorem WSys.writes_sound (S : WSys) (hok : ∀ (g : Nat) (F : Writer), S[g]? = some F → F.Ok)
    (t : Nat → Nat → List Path)
    (hclosed : ∀ (g : Nat) (F : Writer) (j : Nat) (c : Path), S[g]? = some F → j < F.inputs.length → c ∈ F.contribs t j →
      ∃ p ∈ t g j, p <+: c) :
    ∀ d g j c, S.RealWriteD d g j c → ∃ p ∈ t g j, Covers p c := by
  have close : ∀ (g : Nat) (F : Writer) (j : Nat) (c p : Path), S[g]? = some F → j < F.inputs.length → p ∈ F.contribs t j →
      Covers p c → ∃ p ∈ t g j, Covers p c := fun g F j c p hg hj hp hc =>
    let ⟨p', hp', hpre⟩ := hclosed g F j p hg hj hp
    ⟨p', hp', Covers.of_prefix hpre hc⟩
  have direct : ∀ (g : Nat) (F : Writer) (j : Nat) (c : Path), S[g]? = some F → F.Writes j c → ∃ p ∈ t g j, Covers p c := by
    intro g F j c hg ⟨a, w, hst, hp⟩
    have hF := hok g F hg
    have hj := hp.input_lt j rfl
    rcases hF.ptr_named t hp j rfl with ⟨y, b, hl, hn⟩ | ⟨p, hp, hc⟩
    · obtain ⟨q, hq, hcq⟩ := hn [] [] Covers.nil
      refine close g F j c q hg hj ?_ (by simpa using hcq)
      unfold Writer.contribs Writer.rootedPart Writer.aliasPart Writer.scanPart
      simp only [List.mem_append, List.mem_flatMap]
      simp only [List.append_nil] at hq
      by_cases hyi : y ∈ F.inputs
      · exact Or.inl (Or.inl ⟨.store a w, hst, by simp [hl, hyi, hq]⟩)
      · exact Or.inl (Or.inr ⟨.store a w, hst, by simp [hl, hyi, hq]⟩)
    · exact close g F j c p hg hj hp hc
  intro d
  induction d with
  | zero => intro g j c ⟨F, hg, hw⟩; exact direct g F j c hg hw
  | succ d ih =>
    intro g j c ⟨F, hg, hw⟩
    rcases hw with hw | ⟨h, args, k, a, c1, q, hcall, hk, hp, hq, rfl⟩
    · exact direct g F j c hg hw
    obtain ⟨p, hpt, hcov⟩ := ih h k q hq
    have hF := hok g F hg
    have hj := hp.input_lt j rfl
    have hmem : ∀ x, x ∈ F.hit j a p → x ∈ F.contribs t j := by
      intro x hx
      unfold Writer.contribs Writer.rootedPart Writer.aliasPart Writer.scanPart
      simp only [List.mem_append, List.mem_flatMap]
      refine Or.inr ⟨.call h args, hcall, ?_⟩
      simp only [List.mem_flatMap, List.mem_range]
      refine ⟨k, (List.getElem?_eq_some_iff.mp hk).1, ?_⟩
      simp only [hk, List.mem_flatMap]
      exact ⟨p, hpt, hx⟩
    rcases hF.ptr_named t hp j rfl with ⟨y, b, hl, hn⟩ | ⟨p0, hp0, hc⟩
    · obtain ⟨q', hq', hcq⟩ := hn p q hcov
      exact close g F j _ q' hg hj (hmem _ (by simpa [Writer.hit, hl] using hq')) hcq
    · exact close g F j _ p0 hg hj hp0 (hc.append q)

/-- **The `writes` that the analyzer stores is sound** where every writer passes the checks and the
table is closed, which `writesFixB` checks. -/
theorem WSys.stored_sound (S : WSys)
    (hok : ∀ (g : Nat) (F : Writer), S[g]? = some F → F.wfB = true ∧ F.soundB = true) (hfix : S.writesFixB = true) :
    ∀ d g j c, S.RealWriteD d g j c → ∃ p ∈ S.stored g j, Covers p c := by
  refine S.writes_sound (fun g F hg => Writer.ok (hok g F hg).1 (hok g F hg).2) S.stored ?_
  intro g F j c hg hj hc
  have hgn : g < S.length := (List.getElem?_eq_some_iff.mp hg).1
  have := List.all_eq_true.mp hfix g (List.mem_range.mpr hgn)
  rw [hg] at this
  have := List.all_eq_true.mp (List.all_eq_true.mp this j (List.mem_range.mpr hj)) c hc
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp this
  exact ⟨p, hp, List.isPrefixOf_iff_prefix.mp hpre⟩

/-! ## The writes that the old rules missed, and the ones the analyzer still misses (#68)

Each world is the SSA of a Go function, the one the issue runs through `analysistest`, cut to the
instructions that `summaryWrites` reads. Its type is

    type T struct{ err error } -/

/-- `func phiW(p, q *T) { x := p; if c() { x = q }; x.err = nil }`: `x` is a φ-node. -/
def phiW : Writer where
  body := [.phi 3 [1, 2], .field 4 3 0, .store 4 none]
  inputs := [1, 2]
  ifaces := [false, false]

def phiWWorld : WSys := [phiW]

/-- **A write through a φ-node of two inputs writes each (#68).** `store.Locate` stops at the
φ-node, which is no input and no local memory, so the old rule, which read the root as it stands
(`addBase`), dropped the store. The run that does not take the branch writes `p.err`, and the one
that does writes `q.err`. The rule follows each edge of the φ-node (`addV`), and the stored summary
has both writes. -/
theorem phi_miss :
    phiW.wfB = true ∧ phiW.soundB = true ∧
    phiWWorld.RealWriteD 0 0 0 [0] ∧ phiWWorld.RealWriteD 0 0 1 [0] ∧
    phiW.addBase 0 3 [0] = [] ∧ phiW.addBase 1 3 [0] = [] ∧
    phiWWorld.stored 0 0 = [[0]] ∧ phiWWorld.stored 0 1 = [[0]] ∧ phiWWorld.writesFixB = true := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨phiW, rfl, 4, none, by simp [phiW],
      .field (a := 3) (f := 0) (by simp [phiW])
        (.phi (o := 1) (ops := [1, 2]) (by simp [phiW]) (by simp) (.input rfl))⟩
  · exact ⟨phiW, rfl, 4, none, by simp [phiW],
      .field (a := 3) (f := 0) (by simp [phiW])
        (.phi (o := 2) (ops := [1, 2]) (by simp [phiW]) (by simp) (.input rfl))⟩

/-- `func aliasW(p, q *T) { x := p; if c() { x = q }; px := &x; px.err = nil }`: `x` is a local
variable, stored `p` and then `q`. -/
def aliasW : Writer where
  body := [.alloc 3, .store 3 (some 1), .store 3 (some 2), .load 4 3, .field 5 4 0, .store 5 none]
  inputs := [1, 2]
  ifaces := [false, false]

def aliasWWorld : WSys := [aliasW]

/-- **A variable that holds one input and then another is the last alone (#68).** The rule reads a
variable an input is stored to as the last input stored at that path (`lastAt`), so `x` is `q`
alone, and the write through it is `q.err` alone. The run that does not take the branch loads `p`
from `x` and writes `p.err`, which the stored summary leaves out. `aliasOkB` fails, so
`stored_sound` does not apply. The rule that read `x` as each input stored to it listed `p.err`
here, and in `x := p; x = q; x.err = nil` too, which never writes `p.err`: the model has no order of
instructions, so it does not tell the two apart, and the analyzer keeps the last input. -/
theorem alias_miss :
    aliasW.wfB = true ∧ aliasW.aliasOkB = false ∧ aliasWWorld.RealWriteD 0 0 0 [0] ∧
    aliasW.lastAt 3 [] = some 1 ∧ aliasW.aliasesAt 3 [] = [1] ∧
    aliasWWorld.stored 0 0 = [] ∧ aliasWWorld.stored 0 1 = [[0]] := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, by decide⟩
  exact ⟨aliasW, rfl, 5, none, by simp [aliasW],
    .field (a := 4) (f := 0) (by simp [aliasW])
      (.loadVar (a := 3) (b := 3) (v := 1) (by simp [aliasW]) (.alloc (by simp [aliasW]))
        (by simp [aliasW]) (.alloc (by simp [aliasW])) (.input rfl))⟩

/-- `func cursorW(p *T) { cur := p; f := func() { _ = cur }; f(); cur = cur.next; cur.err = nil }`,
with `type T struct{ err error; next *T }`: `cur` is a local variable, stored `p` and then a pointer
loaded from it. -/
def cursorW : Writer where
  body := [.alloc 2, .store 2 (some 1), .load 3 2, .field 4 3 1, .load 5 4, .store 2 (some 5),
    .load 6 2, .field 7 6 0, .store 7 none]
  inputs := [1]
  ifaces := [false]

def cursorWWorld : WSys := [cursorW]

theorem cursor_not_covers : ¬ Covers [0] [1, derefStep, 0] := by
  rintro ⟨c1, c2, he, hm⟩
  cases c1 with
  | nil => exact hm.elim
  | cons s c1 =>
    cases c1 with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, -⟩ := he
      simp [Matches, StepOk, elemStep] at hm
    | cons _ _ => exact hm.2.elim

/-- **A store to a variable that holds an input loses nothing (#68).** `cur` holds `p`, so the store
of `cur.next` to it is read through `alias`, as a cursor that steps from its input and only reads
does not write what it steps to. Here it writes: the run writes `p.next.err`, and the stored summary
has `p.err` alone, which does not cover it. `aliasOkB` fails, so `stored_sound` does not apply. The
rule that lost the pointer stored there listed everything below `p.next` here, and in a cursor that
only reads too (`aliaswrites`). -/
theorem cursor_miss :
    cursorW.wfB = true ∧ cursorW.aliasOkB = false ∧
    cursorWWorld.RealWriteD 0 0 0 [1, derefStep, 0] ∧
    cursorWWorld.stored 0 0 = [[0]] ∧ ¬ Covers [0] [1, derefStep, 0] := by
  refine ⟨by decide, by decide, ?_, by decide, cursor_not_covers⟩
  exact ⟨cursorW, rfl, 7, none, by simp [cursorW],
    .field (a := 6) (f := 0) (by simp [cursorW])
      (.loadVar (a := 2) (b := 2) (v := 5) (by simp [cursorW]) (.alloc (by simp [cursorW]))
        (by simp [cursorW]) (.alloc (by simp [cursorW]))
        (.load (a := 4) (by simp [cursorW])
          (.field (a := 3) (f := 1) (by simp [cursorW])
            (.loadVar (a := 2) (b := 2) (v := 1) (by simp [cursorW]) (.alloc (by simp [cursorW]))
              (by simp [cursorW]) (.alloc (by simp [cursorW])) (.input rfl)))
          (by intro y h; cases h)))⟩

/-- `func swapW(a, b any) { if c() { swapW(b, a); return }; a.(*T).err = nil }` -/
def swapW : Writer where
  body := [.call 0 [2, 1], .cast 3 1, .field 4 3 0, .store 4 none]
  inputs := [1, 2]
  ifaces := [true, true]

def swapWWorld : WSys := [swapW]

/-- The same function with pointer inputs: `func swapP(a, b *T)`. -/
def swapP : Writer := { swapW with ifaces := [false, false] }

def swapPWWorld : WSys := [swapP]

/-- The run of `swapW` that writes `a.err` itself. -/
theorem swap_writes_a : swapWWorld.RealWriteD 0 0 0 [0] :=
  ⟨swapW, rfl, 4, none, by simp [swapW],
    .field (a := 3) (f := 0) (by simp [swapW]) (.cast (a := 1) (by simp [swapW]) (.input rfl))⟩

/-- **A call back into a function being summarized writes nothing below an interface.** The
entry that `checker.summary` stores first writes everything below a pointer and nothing below an
interface. `swapW` calls itself with its inputs swapped, and reads that entry, so its summary has
`a.err` and not `b.err`, which the run through the call writes. The checks of the proof hold, and
the stored table is not closed, so `stored_sound` does not apply. With pointer inputs, the entry
writes everything, and the stored table is closed. -/
theorem iface_miss :
    swapW.wfB = true ∧ swapW.soundB = true ∧ swapWWorld.RealWriteD 1 0 1 [0] ∧
    swapWWorld.stored 0 0 = [[0]] ∧ swapWWorld.stored 0 1 = [] ∧ swapWWorld.writesFixB = false ∧
    swapPWWorld.stored 0 1 = [[]] ∧ swapPWWorld.writesFixB = true := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, by decide, by decide⟩
  exact ⟨swapW, rfl, Or.inr ⟨0, [2, 1], 0, 2, [], [0], by simp [swapW], rfl, .input rfl,
    swap_writes_a, rfl⟩⟩

/-- `func ifStoreW(e any) { var s struct{ v any }; s.v = e; s.v.(*T).err = nil }` -/
def ifStoreW : Writer where
  body := [.alloc 2, .field 3 2 0, .store 3 (some 1), .field 4 2 0, .load 5 4, .cast 6 5,
    .field 7 6 0, .store 7 none]
  inputs := [1]
  ifaces := [true]

def ifStoreWWorld : WSys := [ifStoreW]

/-- **An interface stored in local memory is the input there (#68).** `lose` leaves out an
interface, and the write through it after a load is rooted at the variable `s` with the path
`[0, derefStep, 0]`. The old rule read a variable only as a whole that an input is stored to, so a
path that does not start with the load named nothing (`aliasesAt 2 []` is empty), and the write was
dropped. The run writes `e.err`. The rule reads the memory at the path before the first load
(`aliasesAt 2 [0]`), and the stored summary writes `e.err` and no more. -/
theorem ifaceStore_miss :
    ifStoreW.wfB = true ∧ ifStoreW.soundB = true ∧ ifStoreWWorld.RealWriteD 0 0 0 [0] ∧
    ifStoreW.aliasesAt 2 [] = [] ∧ ifStoreW.aliasesAt 2 [0] = [0] ∧
    ifStoreWWorld.stored 0 0 = [[0]] ∧ ifStoreWWorld.writesFixB = true := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, by decide⟩
  exact ⟨ifStoreW, rfl, 7, none, by simp [ifStoreW],
    .field (a := 6) (f := 0) (by simp [ifStoreW]) (.cast (a := 5) (by simp [ifStoreW])
      (.loadVar (a := 4) (b := 3) (v := 1) (by simp [ifStoreW])
        (.field (a := 2) (f := 0) (by simp [ifStoreW]) (.alloc (by simp [ifStoreW])))
        (by simp [ifStoreW])
        (.field (a := 2) (f := 0) (by simp [ifStoreW]) (.alloc (by simp [ifStoreW])))
        (.input rfl)))⟩

end ErrLogReturn
