# Proof Path

This document maps the manuscript *Effective Constructions of Real, Complex, and $p$-Adic Mahler $T$-Numbers* (Prince Anand, December 2026) to the Lean 4 modules in this repository.

## Module Dependency Graph

```text
comparator/ChallengeDefs.lean
 ├── EffectiveMahlerTNumbers/Section2Translates.lean
 │    ├── EffectiveMahlerTNumbers/Sections4And5RealComplex.lean
 │    └── EffectiveMahlerTNumbers/Section6Padic.lean
 └── EffectiveMahlerTNumbers/Section3HermitePade.lean
      ├── EffectiveMahlerTNumbers/Sections4And5RealComplex.lean
      └── EffectiveMahlerTNumbers/Section6Padic.lean
           └── EffectiveMahlerTNumbers/MainTheorem.lean
                ├── EffectiveMahlerTNumbers.lean
                ├── EffectiveMahlerTNumbers/AuditAxioms.lean
                └── comparator/Solution.lean
```

## Manuscript-to-Lean Correspondence

| Manuscript Result | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 1 definitions ($H(P)$, $w_n$, $w_n^*$, $T$-numbers) | `comparator/ChallengeDefs.lean` | `polyHeight`, `IsPrimitiveMinimalPolyC`, `IsPrimitiveMinimalPolyQp`, `mahlerW`, `koksmaWStar`, `padicMahlerW`, `padicKoksmaWStar`, `IsRealTNumber`, `IsComplexTNumber`, `IsPadicTNumber` |
| Lemma 2.1 (primorial & LCM bounds) | `EffectiveMahlerTNumbers/Section3HermitePade.lean` | `primorial_le_four_pow`, `lcm_range_le_sixteen_pow` |
| Lemma 2.2 ($q$-adic valuations of arithmetic progressions) | `EffectiveMahlerTNumbers/Section3HermitePade.lean` | `lemma_2_2_padicValNat`, `lemma_2_2_dvd` |
| Lemma 2.3 (archimedean dyadic translates) | `EffectiveMahlerTNumbers/Section2Translates.lean` | `archTranslatePoly`, `realBinomRoot`, `lemma_2_3` |
| Lemma 2.4 ($p$-adic binomial roots & monic translates) | `EffectiveMahlerTNumbers/Section2Translates.lean` | `padicBinomRoot`, `padicBinomApprox`, `padicTranslatePoly`, `lemma_2_4` |
| Lemmas 3.1–3.2 (Hermite–Padé vanishing & determinant) | `EffectiveMahlerTNumbers/Section3HermitePade.lean` | `padeTaylorCoeff_eq_zero`, `padeDet_eq_monomial`, `padeDet_eval_ne_zero` |
| Propositions 3.3–3.4 (archimedean & $p$-adic Padé bounds) | `EffectiveMahlerTNumbers/Section3HermitePade.lean` | `padeQArch_abs_le`, `padeRArch_abs_le`, `padeQPadic_abs_le`, `padeRPadic_norm_le` |
| Theorem 1.4(i)–(ii) (linear independence measures) | `EffectiveMahlerTNumbers/Section3HermitePade.lean` | `theorem_1_4_arch`, `theorem_1_4_padic` |
| Lemmas 4.1–4.3 (archimedean epoch-gated dyadic tree) | `EffectiveMahlerTNumbers/Sections4And5RealComplex.lean` | `archPhi`, `archRatApprox`, `lemma_4_1_i`, `lemma_4_1_iii`, `lemma_4_1_iv`, `lemma_4_2_i`, `lemma_4_2_ii`, `lemma_4_3_ii` |
| Lemma 5.1, Propositions 5.2–5.3 (archimedean height transfer) | `EffectiveMahlerTNumbers/Sections4And5RealComplex.lean` | `lemma_5_1_i`, `lemma_5_1_ii`, `lemma_5_1_iii`, `proposition_5_2`, `proposition_5_3` |
| Theorem 1.1 & Corollary 1.2(i)–(ii) (real & complex $T$-numbers) | `EffectiveMahlerTNumbers/Sections4And5RealComplex.lean` | `theorem_1_1_and_cor_1_2` |
| Lemmas 6.1–6.3, Propositions 6.4–6.5, Theorem 1.3 ($p$-adic $T$-numbers) | `EffectiveMahlerTNumbers/Section6Padic.lean` | `padicPhi`, `lemma_6_1_i`, `lemma_6_2_ii`, `lemma_6_3_i`, `proposition_6_4`, `proposition_6_5`, `theorem_1_3` |
| Unified main theorem | `EffectiveMahlerTNumbers/MainTheorem.lean`, `comparator/Challenge.lean` | `EffectiveMahlerTNumbers.theorem_main` |
