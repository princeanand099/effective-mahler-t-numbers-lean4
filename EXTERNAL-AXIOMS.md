# External Axioms

This repository introduces **zero** custom axioms and **zero** unproven hypotheses. Every result is proved directly on top of Lean 4 (`v4.35.0`) and Mathlib (`v4.35.0`).

Running `lake env lean EffectiveMahlerTNumbers/AuditAxioms.lean` prints:

```text
'EffectiveMahlerTNumbers.theorem_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'EffectiveMahlerTNumbers.theorem_1_1_and_cor_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'EffectiveMahlerTNumbers.theorem_1_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'EffectiveMahlerTNumbers.theorem_1_4_arch' depends on axioms: [propext, Classical.choice, Quot.sound]
'EffectiveMahlerTNumbers.theorem_1_4_padic' depends on axioms: [propext, Classical.choice, Quot.sound]
'EffectiveMahlerTNumbers.lemma_2_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'EffectiveMahlerTNumbers.lemma_2_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'EffectiveMahlerTNumbers.primorial_le_four_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'EffectiveMahlerTNumbers.lcm_range_le_sixteen_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
```
