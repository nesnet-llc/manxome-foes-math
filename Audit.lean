import PlatosKey

/-!
List the interface and the transitive axioms of the claims in the paper.
Run separately with `lake env lean Audit.lean`.
-/
#print PlatosKey.Clause
#print PlatosKey.Clause.fails
#print PlatosKey.Satisfiable
#print PlatosKey.Reads
#print PlatosKey.Weighted
#print PlatosKey.Allowed
#print PlatosKey.Banned
#print PlatosKey.Refutes
#print PlatosKey.Span.Term
#print PlatosKey.Span.Refutes
#check PlatosKey.Span.note
#check PlatosKey.primeSquare
#check PlatosKey.no_fixed_cutoff
#check PlatosKey.Upper.one_round
#check PlatosKey.Span.exhaustive
#check PlatosKey.size_lower_bound
#print axioms PlatosKey.Weighted.unsat
#print axioms PlatosKey.bans_sound
#print axioms PlatosKey.glue
#print axioms PlatosKey.uniformAtlas
#print axioms PlatosKey.Draw.matchingAtlas
#print axioms PlatosKey.field_barrier
#print axioms PlatosKey.Compiler.compile
#print axioms PlatosKey.Upper.one_round
#print axioms PlatosKey.primeSquare
#print axioms PlatosKey.no_fixed_cutoff
#print axioms PlatosKey.Span.embed
#print axioms PlatosKey.Span.one_round
#print axioms PlatosKey.Span.note
#print axioms PlatosKey.Span.exhaustive
#print axioms PlatosKey.size_lower_bound
