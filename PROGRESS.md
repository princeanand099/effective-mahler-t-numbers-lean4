# Module Inventory

8 library modules under `EffectiveMahlerTNumbers/`, together with standalone comparator modules under `comparator/`.

| Module | Contents |
| :--- | :--- |
| `EffectiveMahlerTNumbers.Section2Translates` | `polyHeight` bounds, `koksmaWStar_le_mahlerW`, `padicKoksmaWStar_le_padicMahlerW`, `archTranslatePoly`, Lemma 2.3 (`lemma_2_3`), `padicBinomRoot`, `padicBinomApprox_spec`, `padicTranslatePoly`, Lemma 2.4 (`lemma_2_4`) |
| `EffectiveMahlerTNumbers.Section3HermitePade` | Lemma 2.1 (`primorial_le_four_pow`, `lcm_range_le_sixteen_pow`), Lemma 2.2 (`lemma_2_2_padicValNat`, `lemma_2_2_dvd`), Lemmas 3.1–3.2 (`padeTaylorCoeff_eq_zero`, `padeDet_eq_monomial`), Propositions 3.3–3.4, Theorem 1.4(i)–(ii) (`theorem_1_4_arch`, `theorem_1_4_padic`) |
| `EffectiveMahlerTNumbers.Sections4And5RealComplex` | `archEnv`, `approxEta`, `archTreeData`, `archPhi`, `archRatApprox`, Lemmas 4.1–4.3, Lemma 5.1, Propositions 5.2–5.3, `normPoly`, Theorem 1.1 and Corollary 1.2(i)–(ii) (`theorem_1_1_and_cor_1_2`) |
| `EffectiveMahlerTNumbers.ComputabilityArch` | `archcRat`, `archCRat`, `archModulus`, `archRatApproxPrefix`, formal `Primrec`/`Computable`/`ComputableRat` proofs for Lemma 4.3 & archimedean witnesses (`theorem_1_1_and_cor_1_2_computable`) |
| `EffectiveMahlerTNumbers.Section6Padic` | `padicEpoch`, `padicTree`, `padicPhi`, `padicA`, Lemmas 6.1–6.3, Propositions 6.4–6.5, Theorem 1.3 (`theorem_1_3`) |
| `EffectiveMahlerTNumbers.ComputabilityPadic` | Fixed-`p` and joint `p`-uniform rational/integer witnesses (`padicCConstRat`, `padicCConstRatUniform`, `padicCExpRat`, `padicModulusUniform`, `padicAPrefixUniform`) and formal `Primrec`/`Computable`/`ComputableRat` proofs (`theorem_1_3_computable`, `theorem_1_3_computable_uniform`) |
| `EffectiveMahlerTNumbers.MainTheorem` | `realKoksmaWStar_le_koksmaWStar`, `theorem_1_1_and_cor_1_2_strict`, unified main theorem (`EffectiveMahlerTNumbers.theorem_main`), and standalone Corollary 1.2(i) (`EffectiveMahlerTNumbers.corollary_1_2_i`) |
| `EffectiveMahlerTNumbers.AuditAxioms` | `#print axioms` audit across 15 declarations |
