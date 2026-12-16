#!/usr/bin/env bash
# Seeds known bugs one at a time and requires a check to catch each one.
# A check that still passes with its bug seeded proves nothing, so this
# fails when one does, or when a bug no longer applies to the code.
#
# It runs the analyzer's code, through the tests. Run it where that is
# allowed. It needs the Lean model built: cd proof && lake build.

set -uo pipefail
cd "$(dirname "$0")/.."

export ELR_LEAN_MODEL="$PWD/proof/.lake/build/bin/elrmodel"

# ELR_CONTROLS_SHARD=k/n runs only the controls whose place in this file
# is k modulo n, counting from 1, so n runs, one per k, run each control
# once. A control on a file other than Go edits it in place, so shards run
# in parallel only in checkouts of their own, as CI's jobs are. Unset, all run.
shard=${ELR_CONTROLS_SHARD:-1/1}
if ! [[ $shard =~ ^([1-9][0-9]*)/([1-9][0-9]*)$ ]] || [ "${BASH_REMATCH[1]}" -gt "${BASH_REMATCH[2]}" ]; then
    echo "ELR_CONTROLS_SHARD is $shard, not k/n with 1 <= k <= n, such as 2/4" >&2
    exit 2
fi
shard_k=${BASH_REMATCH[1]} shard_n=${BASH_REMATCH[2]}
# ELR_CONTROLS_FILTER, a bash regex, runs only the controls of the shard whose
# name, file, bug or command it matches, such as Sys\.lean|gen_test\.go.
filter=${ELR_CONTROLS_FILTER:-}
# ELR_CONTROLS_JOBS is how many controls on Go files run at once. The
# default is the number of CPUs.
jobs_max=${ELR_CONTROLS_JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 2)}
if ! [[ $jobs_max =~ ^[1-9][0-9]*$ ]]; then
    echo "ELR_CONTROLS_JOBS is $jobs_max, not a positive number" >&2
    exit 2
fi

# Colors on a terminal and in GitHub Actions, unless NO_COLOR is set.
c_green= c_red= c_yellow= c_dim= c_off=
if [ -z "${NO_COLOR:-}" ] && { [ -t 1 ] || [ "${GITHUB_ACTIONS:-}" = true ]; }; then
    c_green=$'\033[32m' c_red=$'\033[1;31m' c_yellow=$'\033[33m' c_dim=$'\033[2m' c_off=$'\033[0m'
fi

# Each control writes its outcome to $work/<place>, then the seconds it took to
# $work/<place>.secs. A line is printed as each finishes, and the outcomes in
# the order of this file once all have.
work=$(mktemp -d)
place=0 ran=0 counting=false finished=0 start=$SECONDS
running=()

# control [--lean] <name> <file> <perl substitution> <command that must fail>
#
# A bug in a Go file is never written to the checkout. The edited copy reaches
# the go command through -overlay, set in GOFLAGS so that the go commands the
# tests start build it too, and so that a file the tests embed
# (testdata/oracle/rt/rt.go) is read from the copy. So controls on Go files run
# in parallel. The tests write only below t.TempDir(), and the oracle's own go
# build clears GOFLAGS but builds only files it writes from the embedded copy.
#
# A bug in any other file is written in place, so it runs alone: the running
# controls finish first, and later ones wait for it.
#
# With --lean, the bug is in the Lean model. elrmodel is built with it,
# and the bug must still build, so that the command catches it, not lake
# build. Then elrmodel is built again from the restored file, so that
# later controls run the real model.
#
# A bug in a Go file must still compile, tests included, so that the command
# catches it, not the compiler.
control() {
    place=$((place + 1))
    if [ $(((place - 1) % shard_n + 1)) -ne "$shard_k" ]; then
        return
    fi
    if [ -n "$filter" ] && ! [[ "$*" =~ $filter ]]; then
        return
    fi
    ran=$((ran + 1))
    if $counting; then
        return
    fi
    local lean=false
    if [ "$1" = --lean ]; then
        lean=true
        shift
    fi
    if ! $lean && [[ $2 == *.go ]]; then
        while [ "$(jobs -rp | wc -l)" -ge "$jobs_max" ]; do
            print_finished
            sleep 0.2
        done
        timed overlay_control "$@" &
        running+=("$place")
    else
        if [ ${#running[@]} -gt 0 ]; then
            progress "${c_dim}$(printf "%-12s" waiting)${c_off}" "for $(jobs -rp | wc -l | tr -d " ") running controls, to run $1 alone"
            while [ ${#running[@]} -gt 0 ]; do
                print_finished
                sleep 0.2
            done
        fi
        wait
        running+=("$place")
        timed in_place_control "$lean" "$@"
        print_finished
    fi
}

# timed <function> <args> runs a control, writing its outcome and the seconds
# it took.
timed() {
    local t0=$SECONDS
    "$@" >"$work/$place" 2>&1
    echo $((SECONDS - t0)) >"$work/$place.secs"
}

# print_finished prints a line for each running control that has finished.
print_finished() {
    local p line still=()
    for p in ${running[@]+"${running[@]}"}; do
        if [ ! -f "$work/$p.secs" ]; then
            still+=("$p")
            continue
        fi
        finished=$((finished + 1))
        if [ ! -s "$work/$p" ]; then
            echo "BROKEN control $p: it wrote no outcome" >"$work/$p"
        fi
        while IFS= read -r line; do
            progress "$(colored "${line%% *}")" "${line#* }  ${c_dim}$(cat "$work/$p.secs")s${c_off}"
        done <"$work/$p"
    done
    running=(${still[@]+"${still[@]}"})
}

# progress <kind> <text> prints a line with the count of finished controls and
# the time since the start.
progress() {
    local secs=$((SECONDS - start))
    printf '%s%*d/%d  %d:%02d%s  %-12s  %s\n' "$c_dim" "${#total}" "$finished" "$total" \
        $((secs / 60)) $((secs % 60)) "$c_off" "$1" "$2"
}

colored() {
    case $1 in
    caught) printf '%s%-12s%s' "$c_green" "$1" "$c_off" ;;
    MISSED) printf '%s%-12s%s' "$c_red" "$1" "$c_off" ;;
    *) printf '%s%-12s%s' "$c_yellow" "$1" "$c_off" ;;
    esac
}

# seed <name> <file> <perl substitution> <copy> writes the file with the bug to
# copy. It prints why the control proves nothing when the bug does not apply.
seed() {
    local name="$1" file="$2" subst="$3" copy="$4" unmatched
    if [ ! -f "$file" ]; then
        echo "BROKEN $name: no file $file"
        return 1
    fi
    cp "$file" "$copy"
    unmatched=$(unmatched_clause "$file" "$subst")
    perl -0pi -e "$subst" "$copy"
    if cmp -s "$file" "$copy"; then
        echo "INCONCLUSIVE $name: the bug no longer applies to $file"
        return 1
    elif [ -n "$unmatched" ]; then
        echo "INCONCLUSIVE $name: part of the bug no longer applies to $file: $unmatched"
        return 1
    fi
}

# judge <name> <log> <command that must fail> runs the command and prints the
# outcome. A catch by the go test timeout is marked, since controls that run
# at once slow each other down.
judge() {
    local name="$1" log="$2"
    shift 2
    if "$@" >"$log" 2>&1; then
        echo "MISSED $name: the check passed with the bug seeded"
    elif grep -q '^panic: test timed out' "$log"; then
        echo "caught $name (by the go test timeout)"
    else
        echo "caught $name"
    fi
}

overlay_control() {
    local name="$1" file="$2" subst="$3"
    shift 3
    local dir copy compile
    dir=$(mktemp -d "$work/overlay.XXXXXX")
    copy="$dir/$(basename "$file")"
    seed "$name" "$file" "$subst" "$copy" || return
    printf '{"Replace":{"%s":"%s"}}\n' "$PWD/$file" "$copy" >"$dir/overlay.json"
    export GOFLAGS="${GOFLAGS:+$GOFLAGS }-overlay=$dir/overlay.json"
    # A file under testdata is no package of the module's tests: it is built
    # alone.
    if [[ $file == */testdata/* ]]; then
        compile=(go build -o /dev/null "./$(dirname "$file")")
    else
        compile=(go test -tags leanmodel -count=1 -run "^\$" "./$(dirname "$file")")
    fi
    if ! "${compile[@]}" >/dev/null 2>&1; then
        echo "BROKEN $name: the bug doesn't compile, so the compiler catches it, not the check"
    else
        judge "$name" "$dir/check.log" "$@"
    fi
}

in_place_control() {
    local lean="$1" name="$2" file="$3" subst="$4"
    shift 4
    local seeded
    seeded=$(mktemp "$work/seeded.XXXXXX")
    seed "$name" "$file" "$subst" "$seeded" || return
    pending_file=$file pending_backup=$(mktemp "$work/backup.XXXXXX")
    cp "$file" "$pending_backup"
    cp "$seeded" "$file"
    if $lean && ! rebuild_lean; then
        echo "BROKEN $name: the Lean model doesn't build with the bug, so lake build catches it, not the check"
    else
        judge "$name" "$(mktemp "$work/check.XXXXXX")" "$@"
    fi
    restore_pending
    if $lean && ! rebuild_lean; then
        echo "BROKEN $name: the Lean model doesn't build once $file is restored"
    fi
}

# unmatched_clause <file> <perl substitution> prints the first s/// of a substitution
# that changes nothing in the file. A bug of several clauses of which one has stopped
# matching is a weaker bug, and the check may catch it for another reason, or not.
unmatched_clause() {
    perl -0e '
        my ($file, $subst) = @ARGV;
        open my $fh, "<", $file or die "$file: $!";
        local $/;
        my $orig = <$fh>;
        for my $clause (split m{(?<=/); (?=s/)}, $subst) {
            my $text = $orig;
            eval "\$text =~ $clause; 1" or die "$clause: $@";
            if ($text eq $orig) {
                print $clause;
                last;
            }
        }
    ' "$1" "$2"
}

rebuild_lean() { (cd proof && lake build elrmodel >/dev/null 2>&1); }

# restore_pending puts back the file a control edits in place. The trap runs it
# when the script stops, so an interrupted run leaves no bug seeded.
pending_file= pending_backup=
restore_pending() {
    if [ -n "$pending_file" ]; then
        cp "$pending_backup" "$pending_file"
        pending_file= pending_backup=
    fi
}
cleanup() {
    restore_pending
    if [ -n "$work" ] && [ -d "$work" ]; then
        rm -r -- "$work"
    fi
}
trap cleanup EXIT
trap 'kill $(jobs -p) 2>/dev/null; wait; cleanup; exit 130' INT TERM

controls() {

# The walk resolves the φ-nodes of a block it enters to the edge it came in on
# (checkWalk.enter). Each of these bugs makes it resolve them wrong, or not.
control "a merge entered after the log takes the first edge" internal/check.go \
    's/w\.path\.Phis\[phi\] = phi\.Edges\[pred\]\n/w.path.Phis[phi] = phi.Edges[0]\n/' \
    go test -tags leanmodel -count=1 -run TestAnalyzerAgreesWithLean ./internal/leanwalk
control "a merge entered after the log is not resolved" internal/check.go \
    's/if pred >= 0 && pred < len\(phi\.Edges\) \{/if false \&\& pred >= 0 \&\& pred < len(phi.Edges) {/' \
    go test -tags leanmodel -count=1 -run TestAnalyzerAgreesWithLean ./internal/leanwalk
# An edge is read as it stood when the walk entered the merge's block
# (cond.Path.Edge), and a stored value as it stood at the store (walker.written).
# Read by reference, at the end of the walk, a swap round a loop, prev, cur =
# cur, mk(), takes the new cur for the old: Fresh.swap_unsound (#60).
control "an edge is read at the end of the walk" internal/cond/cond.go \
    's/return e, d - 1, ok/return e, at, ok/' \
    go test -tags leanmodel -count=1 -run TestAnalyzerAgreesWithLean ./internal/leanwalk
control "a stored value is read at the end of the walk" internal/walker.go \
    's/\tw\.at = w\.path\.Ran\(s\.At\.Block\(\), w\.at\)\n//' \
    go test -count=1 -run '^TestAnalyzer$' .
control "the Lean port reads an edge at the trail after its block" proof/ErrLogReturn/Walk.lean \
    's/\| some φ => \(φ\.edge p\)\.map fun e => \(e, p :: rest\)/| some φ => (φ.edge p).map fun e => (e, t :: p :: rest)/' \
    bash -c 'cd proof && lake build'
# A merge the walk has not entered stands for itself (walker.visit). The
# rejected rule expanded it to all of its edges: Phi.expand_unsound.
control "a merge the walk has not entered stands for all its edges" internal/walker.go \
    's/case w\.expand:/case w.expand || w.must == nil:/' \
    go test -tags leanmodel -count=1 -run TestAnalyzerAgreesWithLean ./internal/leanwalk
# The return is read through the merges the walk resolved, and the walk
# follows every edge of a branch, and a block it entered again for another
# state of what was logged is not skipped (checkSeen).
control "a return is read without the resolved merges" internal/check.go \
    's/(c\.walkerErrs\(fn, \[\]ssa\.Value\{r\}, ret, )path(, via, along\))/${1}nil${2}/' \
    go test -tags leanmodel -count=1 -run TestAnalyzerAgreesWithLean ./internal/leanwalk
control "the walk follows only the first edge of a branch" internal/check.go \
    's/for _, s := range cond\.Succs\(b, &w\.path, known\) \{/for _, s := range cond.Succs(b, \&w.path, known)[:min(1, len(b.Succs))] {/' \
    go test -tags leanmodel -count=1 -run TestAnalyzerAgreesWithLean ./internal/leanwalk
control "a block is seen once whatever the path has done" internal/check.go \
    's/return checkSeen\{b: s, hash: h\}/return checkSeen{b: s}/' \
    go test -tags leanmodel -count=1 -run TestAnalyzerAgreesWithLean ./internal/leanwalk
control "a return after the log in its own block is skipped" internal/check.go \
    's/for _, in := range b\.Instrs\[from:\] \{\n\t\tret, ok := in\.\(\*ssa\.Return\)/for _, in := range b.Instrs[from+1:] {\n\t\tret, ok := in.(*ssa.Return)/' \
    go test -tags leanmodel -count=1 -run TestAnalyzerAgreesWithLean ./internal/leanwalk
# A block entered again around a loop defines its values afresh, and the
# error a call returns in the next iteration is not the one logged in this
# one (checkShares, the fresh argument): Fresh.fresh_new, and the rejected
# rule of Fresh.naive_unsound.
control "a value defined again around a loop is taken for the one logged" internal/check.go \
    's/got, fresh := w\.logged, w\.prev\n/got, fresh := w.logged, map[*ssa.BasicBlock]*ssa.BasicBlock(nil)\n/' \
    go test -tags leanmodel -count=1 -run TestAnalyzerAgreesWithLean ./internal/leanwalk
# A path enters a block once. Round a loop, the fresh-value rule has already
# judged it.
control "the walk enters a block it has entered" internal/check.go \
    's/if _, again := w\.prev\[s\]; again \|\| s == w\.logBlock \{/if s == w.logBlock {/' \
    go test -tags leanmodel -count=1 -run TestAnalyzerAgreesWithLean ./internal/leanwalk
# Floors: a generator that stops writing a shape fails the test, instead of
# passing it by not trying.
control "the generator writes no loop" internal/leanwalk/gen_test.go \
    's/if depth < g\.depth && g\.loops < 2 && !g\.helper \{/if false {/; s/case !g\.helper && g\.genPick\(22\):\n\t\tf\.body = append\(f\.body, g\.genLoopMotif\(\)\.\.\.\)/case false:\n\t\tf.body = append(f.body, g.genLoopMotif()...)/' \
    go test -tags leanmodel -count=1 -run TestAnalyzerAgreesWithLean ./internal/leanwalk
# The proofs hold for any text Main.lean prints, so only the differential
# test sees a bug in it: the floors count what it prints, and the test
# holds each return and each log call to the analyzer's.
control --lean "the Lean model reports with the rejected rule that compares SSA values alone" proof/Main.lean \
    's/\("reports", toJson \(P\.reports\.map/("reports", toJson ((P.reportsWith false true).map/' \
    go test -tags leanmodel -count=1 -run TestAnalyzerAgreesWithLean ./internal/leanwalk
control --lean "the Lean model's rejected rule reports nothing" proof/Main.lean \
    's/\("expand", toJson \(P\.expandReports\.map siteJson\)\)/("expand", toJson ([] : List Json))/' \
    go test -tags leanmodel -count=1 -run TestAnalyzerAgreesWithLean ./internal/leanwalk
control --lean "the Lean model names the log's block as the return's" proof/Main.lean \
    's/\("ret", toJson r\.ret\)/("ret", toJson r.site.1)/' \
    go test -tags leanmodel -count=1 -run TestAnalyzerAgreesWithLean ./internal/leanwalk
control --lean "the Lean model numbers the log calls of a block from 1" proof/Main.lean \
    's/\("site", siteJson r\.site\)/("site", siteJson (r.site.1, r.site.2 + 1))/' \
    go test -tags leanmodel -count=1 -run TestAnalyzerAgreesWithLean ./internal/leanwalk
control --lean "the Lean model counts no edge of a merge" proof/Main.lean \
    's/\(\(P\.phiAny x\)\.map \(·\.edges\.length\)\)\.getD 0/(0 : Nat)/' \
    go test -tags leanmodel -count=1 -run TestAnalyzerAgreesWithLean ./internal/leanwalk

# A loop ends by a test of its counter, and the walk from a log does not take an
# exit that cannot follow it (loop.Exits): Retry.loop_exit, and the rejected rule
# of Retry.loop_exit_naive.
control "the walk takes every exit of a counted loop" internal/check.go \
    's/exits:  loop\.Exits\(b\),/exits:  nil,/; s/\z/\nvar _ = loop.Exits\n/' \
    go test -tags leanmodel -count=1 -run TestAnalyzerAgreesWithLean ./internal/leanwalk
control "an exit is kept whatever the guard says on the last attempt" internal/loop/loop.go \
    's/ \|\| !logsAt\(h, b, phi, lc, body\) \{/ {/' \
    go test -tags leanmodel -count=1 -run TestAnalyzerAgreesWithLean ./internal/leanwalk
control "the exits of a loop with one test and no guard are dropped" internal/loop/loop.go \
    's/if len\(lc\.tests\) == 1 && !readsCounter\(h, b, lc\.isTest, reads\) \{/if false \&\& !readsCounter(h, b, lc.isTest, reads) {/' \
    go test -tags leanmodel -count=1 -run TestAnalyzerAgreesWithLean ./internal/leanwalk
control "a test after the log is read at the value before it" internal/loop/loop.go \
    's/\tif after \{\n\t\tlast \+= step\n\t\}/\tif false {\n\t\tlast += step\n\t}/' \
    go test -tags leanmodel -count=1 -run TestAnalyzerAgreesWithLean ./internal/leanwalk
control "the generator writes no counted loop" internal/leanwalk/gen_test.go \
    's/case !g\.helper && g\.genPick\(20\):\n\t\tf\.body = append\(f\.body, g\.genRetryMotif\(\)\.\.\.\)/case false:\n\t\tf.body = append(f.body, g.genRetryMotif()...)/; s/if g\.genPick\(45\) \{\n\t\ts\.count = /if false {\n\t\ts.count = /; s/if g\.genPick\(35\) \{\n\t\treturn g\.genCountHeader\(\)/if false {\n\t\treturn g.genCountHeader()/' \
    go test -tags leanmodel -count=1 -run TestAnalyzerAgreesWithLean ./internal/leanwalk
control --lean "the Lean model reports with the rejected rule that takes every exit of a loop" proof/Main.lean \
    's/\("reports", toJson \(P\.reports\.map/("reports", toJson ((P.reportsWith true false).map/' \
    go test -tags leanmodel -count=1 -run TestAnalyzerAgreesWithLean ./internal/leanwalk
# A log call under branches whose comparisons of a counter contradict never runs, and is not
# reported (checkConditions, Prog.dead, #70).
control "a log call under contradicting comparisons of a counter is a log site" internal/check.go \
    's/if _, ok := checkConditions\(b\); !ok \{/if _, ok := checkConditions(b); false \&\& !ok {/' \
    go test -count=1 -run '^TestAnalyzer$' .
# The proofs state the rule's reading of a retry loop. A port that reads the last value of
# the counter wrong fails them, before the differential test runs.
control "the Lean port keeps an exit whatever the guard says on the last attempt" proof/ErrLogReturn/Loop.lean \
    's/if !lc\.known \|\| t\.value != lc\.last \|\| !P\.logsAt h b c lc\.last isTest bd/if !lc.known || t.value != lc.last/' \
    bash -c 'cd proof && lake build'
control "the Lean port reads the guard at the value before the last" proof/ErrLogReturn/Loop.lean \
    's/\| \.cmp _ op k => op\.holds last k == yes/| .cmp _ op k => op.holds (last - 1) k == yes/' \
    bash -c 'cd proof && lake build'

# A helper's summary says which inputs it logs on every path that returns, and a caller that
# hands it an error and returns that error is reported (summaryLogs). TestSummaryAgreesWithLean
# holds that to the model (MustLog.lean for one function, Sys.lean across calls): the nil edge counts (nil_edge_counts), only on the nil side
# (nil_side_unsound), a merge counts what every edge carries (merge_any_edge_unsound), every
# return must have logged (may_unsound), and a call of the function itself counts for nothing
# (recursive_miss).
control "the summary ignores the nil edge" internal/summary.go \
    's/if i, ok := summaryNilEdge\(p, b, pos\); ok \{/if i, ok := summaryNilEdge(p, b, pos); ok \&\& false {/' \
    go test -tags leanmodel -count=1 -run TestSummaryAgreesWithLean ./internal/leanwalk
control "the summary takes the side where the input is not nil for the nil edge" internal/summary.go \
    's/nilSide := p\.Succs\[0\]\n\tif cmp\.Op == token\.NEQ \{\n\t\tnilSide = p\.Succs\[1\]/nilSide := p.Succs[1]\n\tif cmp.Op == token.NEQ {\n\t\tnilSide = p.Succs[0]/' \
    go test -tags leanmodel -count=1 -run TestSummaryAgreesWithLean ./internal/leanwalk
control "a merge carries what any edge carries" internal/walker.go \
    's/maps\.DeleteFunc\(common, func\(in ssa\.Value, _ bool\) bool \{ return !x\.inputs\[in\] \}\)/maps.Copy(common, x.inputs)/' \
    go test -tags leanmodel -count=1 -run TestSummaryAgreesWithLean ./internal/leanwalk
control "a helper logs an input when one of its returns has" internal/summary.go \
    's/logs := summaryFull\(n\)\n\treturns := false/logs := make([]bool, n)\n\treturns := false/; s/logs\[k\] = logs\[k\] && out\[b\.Index\]\[k\]/logs[k] = logs[k] || out[b.Index][k]/' \
    go test -tags leanmodel -count=1 -run TestSummaryAgreesWithLean ./internal/leanwalk
control "a call back into a function being summarized reads a summary that logs every input" internal/summary.go \
    's/s := &summary\{flows: make\(\[\]uint64, len\(ins\)\), logs: make\(\[\]bool, len\(ins\)\)/s := \&summary{flows: make([]uint64, len(ins)), logs: summaryFull(len(ins))/' \
    go test -tags leanmodel -count=1 -run TestSummaryAgreesWithLean ./internal/leanwalk
control "the generator writes no test against nil" internal/leanwalk/gen_test.go \
    's/if g\.helper && g\.genPick\(35\) \{\n\t\tf\.body = append\(g\.genNilMotif\(\)/if false {\n\t\tf.body = append(g.genNilMotif()/; s/if g\.helper && g\.genPick\(30\) \{\n\t\ts\.guard = g\.genNilGuard/if false {\n\t\ts.guard = g.genNilGuard/' \
    go test -tags leanmodel -count=1 -run TestSummaryAgreesWithLean ./internal/leanwalk
control "the generator writes no call of a helper" internal/leanwalk/gen_test.go \
    's/if g\.helper && g\.genPick\(9\) \{/if false {/; s/case g\.helper && g\.genPick\(30\):/case false:/; s/if g\.helper && g\.genPick\(25\) \{\n\t\t\/\/ A call/if false {\n\t\t\/\/ A call/' \
    go test -tags leanmodel -count=1 -run TestSummaryAgreesWithLean ./internal/leanwalk
# A call to another helper reads that helper's summary (sinkAt, compose_logs), the one of the
# same position as the argument it hands over, and the helpers are met in source order, so that
# a helper in a cycle reads the entry of one still being summarized (order_matters, mutual_miss).
control "a call to a helper reads what the helper logs as nothing" internal/sink.go \
    's/if i < len\(s\.logs\) && s\.logs\[i\] \{/if i < len(s.logs) \&\& s.logs[i] \&\& cl.fn == nil {/' \
    go test -tags leanmodel -count=1 -run TestSummaryAgreesWithLean ./internal/leanwalk
control "a call reads the first input of its callee for every argument" internal/sink.go \
    's/if i < len\(s\.logs\) && s\.logs\[i\] \{/if i < len(s.logs) \&\& s.logs[min(i, 0)] {/' \
    go test -tags leanmodel -count=1 -run TestSummaryAgreesWithLean ./internal/leanwalk
control "the helpers are summarized from the last to the first" internal/run.go \
    's/for _, fn := range fns \{\n\t\tc\.summary\(fn\)\n\t\}/for _, fn := range slices.Backward(fns) {\n\t\tc.summary(fn)\n\t}/' \
    go test -tags leanmodel -count=1 -run TestSummaryAgreesWithLean ./internal/leanwalk
control "the generator writes no call of a helper other than itself" internal/leanwalk/gen_test.go \
    's/callee := g\.r\.IntN\(n\)\n/callee := g.self\n/' \
    go test -tags leanmodel -count=1 -run TestSummaryAgreesWithLean ./internal/leanwalk
control "the generator writes clusters of one helper" internal/leanwalk/gen_test.go \
    's/\[\]int\{1, 1, 1, 2, 2, 2, 3, 3, 4\}\[r\.IntN\(9\)\]/1/' \
    go test -tags leanmodel -count=1 -run TestSummaryAgreesWithLean ./internal/leanwalk
control --lean "the Lean model's summary ignores the nil edge" proof/Main.lean \
    's/\("must", toJson \(view g k\)\)/("must", toJson (S.noNilLogs view g k))/' \
    go test -tags leanmodel -count=1 -run TestSummaryAgreesWithLean ./internal/leanwalk
control --lean "the Lean model's summary assumes the summary it builds" proof/Main.lean \
    's/\("must", toJson \(view g k\)\)/("must", toJson (opt g k))/' \
    go test -tags leanmodel -count=1 -run TestSummaryAgreesWithLean ./internal/leanwalk
control --lean "the Lean model's summary meets the helpers in the other order" proof/Main.lean \
    's/let view := S\.analyzeAll\.logs/let view := (S.analyze (List.range S.length).reverse).logs/' \
    go test -tags leanmodel -count=1 -run TestSummaryAgreesWithLean ./internal/leanwalk
# The proofs state each rule's reading of a world. A port that takes the wrong side for the
# nil edge, counts a call of the function itself, or reads a call to another helper wrong
# (Sys.lean), fails them before the test runs.
control "the Lean port takes the side where the input is not nil for the nil edge" proof/ErrLogReturn/MustLog.lean \
    's/x == p && t == \(if yesIsNil then y else n\)\n  \| _ => false\n\n\/-- The rejected rule/x == p \&\& t == (if yesIsNil then n else y)\n  | _ => false\n\n\/-- The rejected rule/' \
    bash -c 'cd proof && lake build'
control "the Lean port counts a call of the function itself" proof/ErrLogReturn/MustLog.lean \
    's/\| \.callSelf a => self && carries a/| .callSelf a => carries a/' \
    bash -c 'cd proof && lake build'
control "the Lean port counts a call to a helper whatever it hands over" proof/ErrLogReturn/Sys.lean \
    's/(\| \.callFn h args _ => \(List\.range args\.length\)\.any fun k => v h k) && argCarries carries args k/$1/' \
    bash -c 'cd proof && lake build'
control "the Lean port reads a helper that is not summarized as logging every input" proof/ErrLogReturn/Sys.lean \
    's/(\| some l => l\.getD k false\n  \| none => )false/${1}true/' \
    bash -c 'cd proof && lake build'
control "the Lean port summarizes a helper again while it is being summarized" proof/ErrLogReturn/Sys.lean \
    's/if \(m\.get\? g\)\.isSome \|\| stack\.contains g then m/if (m.get? g).isSome then m/' \
    bash -c 'cd proof && lake build'

# A helper's summary says which inputs may reach its result (flows), and a call
# result is read through the callee's flows (walker.call, calleeFlows).
# TestSummaryAgreesWithLean holds that to the model (Flows.lean, flows_sound): a
# φ-node reaches what any edge reaches, a result what a flowing argument
# reaches, and a logged result counts for logs by that may-flow (pick_unsound, #62).
control "a call result reaches no input" internal/walker.go \
    's/whole, fields := w\.c\.calleeFlows\(call, idx\)\n\tfor _, in := range whole \{/whole, fields := w.c.calleeFlows(call, idx)\n\tfor _, in := range whole[:0] {/' \
    go test -tags leanmodel -count=1 -run TestSummaryAgreesWithLean ./internal/leanwalk
control "the extractor reads the result of a helper as a fresh error" internal/leanwalk/extract_test.go \
    's/if id, ok := ids\[in\]; ok \{\n(\t+)call\["dst"\] = id\n/if id, ok := ids[in]; ok {\n${1}blk.Body = append(blk.Body, map[string]any{"call": id})\n/' \
    go test -tags leanmodel -count=1 -run TestSummaryAgreesWithLean ./internal/leanwalk
control "the generator keeps no result of a call" internal/leanwalk/gen_test.go \
    's/if s\.kind == genCallFn \{/if false {/' \
    go test -tags leanmodel -count=1 -run TestSummaryAgreesWithLean ./internal/leanwalk
# flows is the least table the rule keeps: a call back into a function whose flows are being
# found reads them again until they stop changing (summaryFlows, inPlace_miss, #65).
control "a call back into a function whose flows are being found reads them once" internal/summary.go \
    's/for changed := true; fr\.low == d && changed; \{/for changed := false; fr.low == d \&\& changed; {/' \
    go test -count=1 -run '^TestAnalyzer$' .
control --lean "the Lean model's flows read a φ-node by every edge" proof/Main.lean \
    's/\("may", toJson \(S\.flowsAll g k\)\)/("may", toJson (S.mustFlows S.flowsAll g k))/' \
    go test -tags leanmodel -count=1 -run TestSummaryAgreesWithLean ./internal/leanwalk
control --lean "the Lean model's summary reads a logged call result as carrying nothing" proof/Main.lean \
    's/\("must", toJson \(view g k\)\)/("must", toJson (S.noResultLogs view g k))/' \
    go test -tags leanmodel -count=1 -run TestSummaryAgreesWithLean ./internal/leanwalk
# The proofs state the flows rule (flows_sound). A port that drops the call
# result, or follows one edge of a φ-node, fails them before the test runs.
control "the Lean port's flows read no call result" proof/ErrLogReturn/Sys.lean \
    's/(P\.flowsFrom v p n e\.2\)) \|\|\n      P\.resultAny x fun h args =>\n        \(List\.range args\.length\)\.any fun k => v h k && argCarries \(P\.flowsFrom v p n\) args k/$1/' \
    bash -c 'cd proof && lake build'
control "the Lean port's flows follow the first edge of a φ-node" proof/ErrLogReturn/Sys.lean \
    's/φ\.dst == x && φ\.edges\.any fun e => P\.flowsFrom v p n e\.2/φ.dst == x \&\& (φ.edges.take 1).any fun e => P.flowsFrom v p n e.2/' \
    bash -c 'cd proof && lake build'

# A writer's summary lists the paths below each input that it may write (summaryWrites).
# TestWritesAgreesWithLean holds that to the model (Writes.lean, stored_sound): a store rooted
# at an input, at a variable that holds it, or at a φ-node, a call, a pointer stored in memory,
# the bound of summaryMaxPaths, and the entry of a writer being summarized, which writes
# everything below a pointer and nothing below an interface (iface_miss, #68).
control "a store through a variable that holds an input writes nothing" internal/summary.go \
    's/alias\[a\] = i\n/_, _ = a, i\n/' \
    go test -tags leanmodel -count=1 -run TestWritesAgreesWithLean ./internal/leanwalk
# A φ-node writes each input its edges reach (#68, testdata/src/wprobe). A variable stored one
# input and then another is the last alone, and a store to a variable that holds an input loses
# nothing, so a reassigned variable and a cursor that only reads write nothing they do not
# (testdata/src/aliaswrites). An interface stored in a local struct writes nothing, as on main
# (ifaceStore_miss), so a helper that overwrites it before the write lists no write of the input.
control "a variable that holds an input is the first input stored to it" internal/summary.go \
    's/\t\t\t\t\t\tlocals = append\(locals, a\)\n\t\t\t\t\t\}\n\t\t\t\t\talias\[a\] = i\n/\t\t\t\t\t\tlocals = append(locals, a)\n\t\t\t\t\t\talias[a] = i\n\t\t\t\t\t}\n/' \
    go test -count=1 -run '^TestAnalyzer$' .
control "a store to a variable that holds an input loses what it stores" internal/summary.go \
    's/if _, a := alias\[in\.Addr\]; !a \{/if _, a := alias[in.Addr]; true || !a {/' \
    go test -count=1 -run '^TestAnalyzer$' .
control "a write through a φ-node writes nothing" internal/summary.go \
    's/range phi\.Edges \{/range phi.Edges[:0] {/' \
    go test -count=1 -run '^TestAnalyzer$' .
control "a pointer stored in memory is not lost" internal/summary.go \
    's/\t\t\thit\(v, nil\)\n/\t\t\t_ = v\n/' \
    go test -tags leanmodel -count=1 -run TestWritesAgreesWithLean ./internal/leanwalk
control "a call writes nothing below its arguments" internal/summary.go \
    's/for _, w := range c\.calleeWrites\(in\.Common\(\)\) \{/for _, w := range c.calleeWrites(in.Common())[:0] {/' \
    go test -tags leanmodel -count=1 -run TestWritesAgreesWithLean ./internal/leanwalk
control "summaryMaxPaths is 16" internal/summary.go \
    's/const summaryMaxPaths = 8/const summaryMaxPaths = 16/' \
    go test -tags leanmodel -count=1 -run TestWritesAgreesWithLean ./internal/leanwalk
control "a call back into a writer being summarized reads it as writing nothing" internal/summary.go \
    's/\t\t\ts\.writes\[i\] = \[\]\[\]int\{\{\}\}\n/\t\t\ts.writes[i] = nil\n/' \
    go test -tags leanmodel -count=1 -run TestWritesAgreesWithLean ./internal/leanwalk
control "a call back into a writer being summarized writes everything below an interface" internal/summary.go \
    's/summaryPointer\(in\) && !iface \{/summaryPointer(in) \&\& (iface || !iface) {/' \
    go test -tags leanmodel -count=1 -run TestWritesAgreesWithLean ./internal/leanwalk
control "the generator writes no variable that holds a pointer" internal/leanwalk/writes_test.go \
    's/case n < 88:/case false:/' \
    go test -tags leanmodel -count=1 -run TestWritesAgreesWithLean ./internal/leanwalk
control "the generator writes no call of a writer" internal/leanwalk/writes_test.go \
    's/case n < 69:/case false:/' \
    go test -tags leanmodel -count=1 -run TestWritesAgreesWithLean ./internal/leanwalk
control "the extractor reads a type assertion as the interface it asserts" internal/leanwalk/writes_test.go \
    's/w\.body = append\(w\.body, map\[string\]any\{"op": "cast", "x": id\(in\), "a": id\(in\.X\)\}\)/ids[in] = id(in.X)/' \
    go test -tags leanmodel -count=1 -run TestWritesAgreesWithLean ./internal/leanwalk
control --lean "the Lean model's writes leave out the scan" proof/Main.lean \
    's/\("writes", toJson \(\(List\.range F\.inputs\.length\)\.map fun k => S\.stored g k\)\)/("writes", toJson ((List.range F.inputs.length).map fun k => (F.rootedPart k ++ F.aliasPart k).foldl addPath []))/' \
    go test -tags leanmodel -count=1 -run TestWritesAgreesWithLean ./internal/leanwalk
# The proofs state the writes rule (writes_sound). A port that drops a lost pointer, reads a
# variable as the first input stored to it, loses a pointer stored to one that holds an input,
# reads a variable that holds an input without its load, follows no φ-node, proves the rule with
# any φ-node, or with an interface stored in a local struct, fails them before the test runs.
control "the Lean port drops a pointer stored in memory" proof/ErrLogReturn/Writes.lean \
    's/      else F\.hit j w \[\]/      else []/' \
    bash -c 'cd proof && lake build'
control "the Lean port reads a variable as the first input stored to it" proof/ErrLogReturn/Writes.lean \
    's/\| some j => some j\n/| some j => acc.or (some j)\n/' \
    bash -c 'cd proof && lake build'
control "the Lean port loses a pointer stored to a variable that holds an input" proof/ErrLogReturn/Writes.lean \
    's/      if F\.aliasAddr a then \[\]/      if F.isAlloc a \&\& F.inputs.contains w then []/' \
    bash -c 'cd proof && lake build'
control "the Lean port keeps the load of a variable that holds an input" proof/ErrLogReturn/Writes.lean \
    's/path\.head\? == some derefStep then\n    \[path\.tail\]/path.head? == some derefStep then\n    [path]/' \
    bash -c 'cd proof && lake build'
control "the Lean port takes an interface stored in a local struct to be sound" proof/ErrLogReturn/Writes.lean \
    's/F\.aliasOkB && F\.ifaceOkB/F.aliasOkB/' \
    bash -c 'cd proof && lake build'
control "the Lean port follows no φ-node" proof/ErrLogReturn/Writes.lean \
    's/    if F\.isPhi r then\n/    if false then\n/' \
    bash -c 'cd proof && lake build'
control "the Lean port takes any φ-node to be sound" proof/ErrLogReturn/Writes.lean \
    's/def Writer\.soundB \(F : Writer\) : Bool := F\.phiFlatB/def Writer.soundB (F : Writer) : Bool := true/' \
    bash -c 'cd proof && lake build'

# The oracle runs the generated programs (internal/leanwalk/oracle_test.go, on the runtime in
# internal/leanwalk/testdata/oracle/rt), and holds the model and the analyzer to what the runs do.
# A claim of the model that the analyzer does not make, Prog.genuine, is held by the oracle
# alone. A bug in how the oracle runs a program, or reads a run, must fail it, not pass it by
# backing nothing. The walk's controls run 1000 programs, which keeps each to a few minutes.
oracle_walk=(env ELR_LEAN_PROGRAMS=1000 go test -tags leanmodel -count=1 -run TestAnalyzerAgreesWithLean ./internal/leanwalk)
oracle_summary=(go test -tags leanmodel -count=1 -run TestSummaryAgreesWithLean ./internal/leanwalk)
control --lean "the Lean model calls every log call genuine" proof/Main.lean \
    's/\("genuine", toJson \(P\.genuine\.map siteJson\)\)/("genuine", toJson (P.sites.map fun (b, i, _) => siteJson (b, i)))/' \
    "${oracle_walk[@]}"
control "the oracle records each log call at the line below it" internal/leanwalk/testdata/oracle/rt/rt.go \
    's/cur\.logs = append\(cur\.logs, event\{line, id\(err\)\}\)/cur.logs = append(cur.logs, event{line + 1, id(err)})/' \
    "${oracle_walk[@]}"
control "the oracle takes every condition one way" internal/leanwalk/testdata/oracle/rt/rt.go \
    's/func C\(\) bool \{ return cur\.choose\(2, true\) == 1 \}/func C() bool { return cur.choose(1, true) == 1 }/' \
    "${oracle_walk[@]}"
control "the oracle starts every counted loop at the same value" internal/leanwalk/testdata/oracle/rt/rt.go \
    's/return IntMin \+ cur\.choose\(IntMax-IntMin\+1, false\)/return IntMin + cur.choose(1, false)/' \
    "${oracle_walk[@]}"
control "the oracle runs every function at the first budget only" internal/leanwalk/oracle_test.go \
    's/for _, budget := range oracleBudgets\[1:\] \{/for _, budget := range oracleBudgets[1:1] {/' \
    "${oracle_walk[@]}"
control "the oracle hands every input the same error" internal/leanwalk/testdata/oracle/rt/rt.go \
    's/inputs\[k\] = Err\{-1 - k\}/inputs[k] = Err{-1}/' \
    "${oracle_summary[@]}"
control "the oracle reads the first return of a run as the run's" internal/leanwalk/testdata/oracle/rt/rt.go \
    's/func Ret\(line int, err error\) \{ cur\.ret = &event\{line, id\(err\)\} \}/func Ret(line int, err error) {\n\tif cur.ret == nil {\n\t\tcur.ret = \&event{line, id(err)}\n\t}\n}/' \
    "${oracle_summary[@]}"
}

# Count the controls this run takes, so that each line can say how far it is.
counting=true
controls
total=$ran
if [ "$total" -eq 0 ]; then
    echo "no control ran in shard $shard" >&2
    exit 2
fi
place=0 ran=0 counting=false
controls
while [ ${#running[@]} -gt 0 ]; do
    print_finished
    sleep 0.2
done
wait

echo
echo "== $total controls, in file order"
missed=0
for ((p = 1; p <= place; p++)); do
    [ -f "$work/$p" ] || continue
    while IFS= read -r line; do
        printf '%s  %s\n' "$(colored "${line%% *}")" "${line#* }"
    done <"$work/$p"
    if grep -qv '^caught ' "$work/$p"; then
        missed=$((missed + 1))
    fi
done
if [ "$missed" -ne 0 ]; then
    echo "$missed of $total controls not caught"
    exit 1
fi
echo "all $total controls caught"
