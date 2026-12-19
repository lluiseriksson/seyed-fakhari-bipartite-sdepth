import BipartiteSdepth

open BipartiteSdepth

#print axioms betaOut_modular
#print axioms alphaIn_submodular
#print axioms barrier_submodular
#print axioms barrier_bump_eq
#print axioms barrier_bump_le
#print axioms minimizer_touches_a0
#print axioms minimizer_nonempty
#print axioms maxMin_unique
#print axioms maxMin_exists
#print axioms upward_closure_preserves_maxMin
#print axioms upward_closure_preserves_bump_ge
#print axioms cap_preserves_maxMin
#print axioms firstTrue_unique
#print axioms ray_filtration_unique
#print axioms certK2k1_valid
#print axioms certK2k1_in_power
#print axioms certP4k2_valid
#print axioms certP4k2_in_power
#print axioms certC4k2_valid
#print axioms certC4k2_in_power

def main : IO Unit :=
  IO.println "AuditAxioms complete."
