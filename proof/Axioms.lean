import ErrLogReturn

-- verify.sh reads what these print: each theorem may rest only on Lean's
-- standard axioms, so none of them is proved with sorry.
#print axioms ErrLogReturn.block_lt
#print axioms ErrLogReturn.Block.mem_defs_call
#print axioms ErrLogReturn.Block.mem_defs_phi
#print axioms ErrLogReturn.expand_unsound
#print axioms ErrLogReturn.head_cons
#print axioms ErrLogReturn.identity_misses
#print axioms ErrLogReturn.identity_silent
#print axioms ErrLogReturn.logsFrom_mem
#print axioms ErrLogReturn.mem_reports
#print axioms ErrLogReturn.merge_reports_hold
#print axioms ErrLogReturn.nestedWorld_wf
#print axioms ErrLogReturn.phiOf_defs
#print axioms ErrLogReturn.phiOf_mem
#print axioms ErrLogReturn.phiWorld_wf
#print axioms ErrLogReturn.reports_genuine
#print axioms ErrLogReturn.resolved_at
#print axioms ErrLogReturn.resolved_dst
#print axioms ErrLogReturn.returns_append
#print axioms ErrLogReturn.sites_mem
#print axioms ErrLogReturn.sound
#print axioms ErrLogReturn.succs_of_not_lt
#print axioms ErrLogReturn.threeWorld_wf
#print axioms ErrLogReturn.trace_ne_nil
#print axioms ErrLogReturn.trace_resolves
#print axioms ErrLogReturn.Trail.exists
#print axioms ErrLogReturn.Trail.last
#print axioms ErrLogReturn.Trail.length_le
#print axioms ErrLogReturn.Trail.lt_n
#print axioms ErrLogReturn.Trail.mem_trails
#print axioms ErrLogReturn.Trail.nodup
#print axioms ErrLogReturn.Trail.pairwise
#print axioms ErrLogReturn.Trail.succ
#print axioms ErrLogReturn.Trail.suffix
#print axioms ErrLogReturn.Trail.tail
#print axioms ErrLogReturn.val_call
#print axioms ErrLogReturn.val_defined
#print axioms ErrLogReturn.val_other
#print axioms ErrLogReturn.val_phi
#print axioms ErrLogReturn.val_resolved
#print axioms ErrLogReturn.walks_complete
#print axioms ErrLogReturn.walks_trail
#print axioms ErrLogReturn.wfB_sound
