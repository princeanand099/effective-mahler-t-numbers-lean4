# Proof Architecture

1. **Arithmetical Preliminaries (Section 2)**
   - `Section3HermitePade` proves the elementary primorial and least common multiple bounds $\vartheta(m) \le 4^m$ and $\mathrm{lcm}(1, \dots, M) \le 16^M$ (`primorial_le_four_pow`, `lcm_range_le_sixteen_pow`, Lemma 2.1) and bounds the $q$-adic valuation of products of arithmetic progressions (`lemma_2_2_padicValNat`, `lemma_2_2_dvd`, Lemma 2.2).
   - `Section2Translates` proves Mahler and Koksma exponent comparisons (`koksmaWStar_le_mahlerW`, `padicKoksmaWStar_le_padicMahlerW`, `mahlerW_lt_top_of_measure`, `padicMahlerW_lt_top_of_measure`), establishes Eisenstein irreducibility, primitivity, and two-sided height bounds for archimedean dyadic translates (`lemma_2_3`), and constructs the convergent $p$-adic binomial root (`padicBinomRoot`), modular integer truncations (`padicBinomApprox_spec`), and monic $p$-adic translates (`lemma_2_4`).

2. **Hermite–Padé Linear Independence Measures (Section 3)**
   - `Section3HermitePade` defines the rational Hermite–Padé coefficients `padeCoeff` and polynomials `padePoly`, proves vanishing order $(n + 1)N$ at $z = 0$ (`padeTaylorCoeff_eq_zero`, Lemma 3.1) and monomial determinant nonvanishing (`padeDet_eq_monomial`, Lemma 3.2), establishes single-exponential archimedean and $p$-adic bounds (`padeQArch_abs_le`, `padeRArch_abs_le`, `padeQPadic_abs_le`, `padeRPadic_norm_le`, Propositions 3.3–3.4), and proves Theorem 1.4(i)–(ii) (`theorem_1_4_arch`, `theorem_1_4_padic`).

3. **Archimedean and Complex Epoch-Gated Construction (Sections 4–5)**
   - `Sections4And5RealComplex` constructs the computable archimedean epoch-gated height envelope and dyadic tree (`archEnv`, `approxEta`, `archTreeData`, `archPhi`, `archRatApprox`), proves convergence, Cantor separation, epoch termination, bounded gaps, and rational approximation (Lemmas 4.1–4.3), establishes height cutoffs and bounded-gap denominator transfer (`lemma_5_1_i`, `proposition_5_2`, `proposition_5_3`), and proves Theorem 1.1 and Corollary 1.2(i)–(ii) via norm polynomials (`normPoly`, `theorem_1_1_and_cor_1_2`).

4. **$p$-Adic Epoch-Gated Construction (Section 6)**
   - `Section6Padic` constructs the parallel computable $p$-adic epoch-gated tree in $\mathbb{Z}_p$ (`padicEpoch`, `padicTree`, `padicPhi`, `padicA`), proves ultrametric convergence, Cantor separation, integer approximation, and bounded-gap height transfer (`lemma_6_1_i`, `lemma_6_2_ii`, `lemma_6_2_iv_approx`, `lemma_6_3_i`, `proposition_6_4`, `proposition_6_5`), and proves Theorem 1.3 (`theorem_1_3`).

5. **Verification**
   - `MainTheorem` combines `theorem_1_1_and_cor_1_2` and `theorem_1_3` into `EffectiveMahlerTNumbers.theorem_main`.
   - `AuditAxioms` prints axiom dependencies for 9 declarations.
   - `comparator/` provides standalone statement definitions (`ChallengeDefs.lean`), the locked zero-hypothesis statement (`Challenge.lean`), and the re-export entry point (`Solution.lean`) checked by `lake comparator`.
