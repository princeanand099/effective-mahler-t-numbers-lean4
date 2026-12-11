import EffectiveMahlerTNumbers.MainTheorem

/-!
# Axiom Audit

Verifies that the unified main theorem, the six uniform finite-prefix computability
theorems, Corollary 1.2(i), and all major intermediate theorems depend exclusively on
Lean's three standard logical axioms: `propext`, `Classical.choice`, and `Quot.sound`.
-/

#print axioms EffectiveMahlerTNumbers.theorem_main
#print axioms EffectiveMahlerTNumbers.computableRat_archCApproxUniform
#print axioms EffectiveMahlerTNumbers.computableRat₂_archCFUniform
#print axioms EffectiveMahlerTNumbers.computableRat_archRFUniform
#print axioms EffectiveMahlerTNumbers.computableRat_padicCApproxUniform
#print axioms EffectiveMahlerTNumbers.computableRat₂_padicCFUniform
#print axioms EffectiveMahlerTNumbers.computable_padicBFUniform
#print axioms EffectiveMahlerTNumbers.corollary_1_2_i
#print axioms EffectiveMahlerTNumbers.theorem_1_1_and_cor_1_2_strict
#print axioms EffectiveMahlerTNumbers.theorem_1_3_computable_uniform
#print axioms EffectiveMahlerTNumbers.realKoksmaWStar_le_koksmaWStar
#print axioms EffectiveMahlerTNumbers.theorem_1_1_and_cor_1_2_computable
#print axioms EffectiveMahlerTNumbers.theorem_1_3_computable
#print axioms EffectiveMahlerTNumbers.theorem_1_1_and_cor_1_2
#print axioms EffectiveMahlerTNumbers.theorem_1_3
#print axioms EffectiveMahlerTNumbers.theorem_1_4_arch
#print axioms EffectiveMahlerTNumbers.theorem_1_4_padic
#print axioms EffectiveMahlerTNumbers.lemma_2_3
#print axioms EffectiveMahlerTNumbers.lemma_2_4
#print axioms EffectiveMahlerTNumbers.primorial_le_four_pow
#print axioms EffectiveMahlerTNumbers.lcm_range_le_sixteen_pow
