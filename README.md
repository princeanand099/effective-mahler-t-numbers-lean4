# Effective Constructions of Real, Complex, and $`p`$-Adic Mahler $`T`$-Numbers

Prince Anand · December 2026

We prove in Lean 4 the existence of fixed total Turing-computable finite-prefix functionals `cApprox`, `CF`, `rF`, `cpApprox`, `CpF`, and `bF` (quantified uniformly over $`\tau`$, primes $`p`$, and binary streams $`\varepsilon`$) such that for every integer sequence $`(\tau_d)_{d \ge 2}`$ with $`\tau_d \ge 4 d^2`$, setting $`\tilde{\tau}_d = \max_{2 \le j \le d} \tau_j`$ and $`E(n) = \prod_{2 \le d \le n} (d\,\tilde{\tau}_d)`$, there exist continuous injections

$$
\Phi : \{0,1\}^{\mathbb{N}} \to \left(\frac{5}{4}, \frac{7}{4}\right), \qquad \Phi_{\mathbb{C}}(\varepsilon) = \Phi(\varepsilon) + i \in \mathbb{C} \setminus \mathbb{R}, \qquad \Phi_p : \{0,1\}^{\mathbb{N}} \to \mathbb{Z}_p
$$

(for every prime $`p`$) whose images are Cantor sets of real, non-real complex, and $`p`$-adic Mahler $`T`$-numbers satisfying $`\tau_d - 1 \le w_d^{*,\mathbb{R}}(\xi) \le w_d^*(\xi) \le w_d(\xi)`$ for real $`\xi`$, $`w_{2d}(\zeta) \ge (\tau_d - 2)/2`$ for complex $`\zeta`$, and $`\tau_d - 1 \le w_d^*(\xi) \le w_d(\xi)`$ (over algebraic $`\alpha \in \mathbb{Q}_p`$, as in Section 1 of the manuscript) for $`p`$-adic $`\xi`$, for all $`d \ge 2`$.

All transcendence measures use the exact manuscript constants `exactArchC`, `exactArchc`, `exactPadicC`, and `exactPadicc` from equations (5.5)–(5.6) and (6.19)–(6.20), together with the Corollary 1.2(ii) complex measure derived from them. On 0-based prefixes `tauPref k = [τ 0, ..., τ (k - 1)]` (indices `0`, `1` unused) and `bitPref ε k = [ε 0, ..., ε (k - 1)]`, for all $`n \ge 1`$ and every prime $`p`$, the functionals evaluate `CF (tauPref (n + 1)) n = exactArchC τ n` and `CpF (tauPref (n + 1)) n = exactPadicC τ n` exactly, return strictly positive rational lower bounds to `exactArchc τ n` and `exactPadicc τ p n` within $`2^{-M}`$ for every $`M \ge 1`$, and approximate $`\Phi(\varepsilon)`$ within $`2^{-M}`$ via `rF (tauPref (M + 2)) (bitPref ε M) M` and $`\Phi_p(\varepsilon)`$ within $`p^{-M}`$ via `bF (tauPref (M + 2)) p (bitPref ε M) M` (corresponding to the manuscript's $`C_F, c_F, r_F, \widetilde{C}_F, \widetilde{c}_F, b_F`$).

The proof derives archimedean and $`p`$-adic linear independence measures for powers of binomial roots $`(1 + 1/m)^{1/d}`$ and $`(1 + k p^v)^{1/d}`$ via simultaneous Hermite–Padé approximants to $`(1 - z)^{r/d}`$, embeds dyadic rational and monic $`p`$-adic translates of these generators into epoch-gated nested-interval trees using the exact threshold recurrences of Sections 4 and 6, verifies uniform Mathlib Turing computability (`Computable` / `ComputableRat` / `ComputableRat₂`) on finite prefixes jointly in $`p`$, and controls low-degree integer polynomials via bounded-gap height transfer and norm polynomials $`N(X) = P(X+i)P(X-i)`$.

## Lean formalization

The Lean 4 development (pinned to `v4.35.0` in `lean-toolchain`, with Mathlib4 and `leanprover/comparator` pinned in `lakefile.toml`) formalizes Theorem 1.1, Corollary 1.2(i)–(ii), Theorem 1.3, and Theorem 1.4(i)–(ii) of the accompanying manuscript ([PDF](Effectiverealcomplexpadicmahlertnumbers.pdf), [LaTeX](effectiverealcomplexpadicmahlertnumbers.tex)) with no hypotheses and no external axioms. `comparator/Challenge.lean` contains only the single declaration `EffectiveMahlerTNumbers.theorem_main`, formulated solely on top of Mathlib via `comparator/ChallengeDefs.lean`.

*Note on the manuscript:* Because the Lean 4 formalization was completed after the manuscript was originally drafted, the accompanying PDF/LaTeX write-up may still contain minor repairable errors or discrepancies relative to the formal proof. The manuscript has been synced to the Lean formalization as closely as possible, and community pull requests to further align the exposition with the formal proof are welcome.

| Manuscript Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| Unified Main Theorem (Theorem 1.1, Corollary 1.2, Theorem 1.3 with uniform finite-prefix computability in `τ`, `p`, `ε`, exact constants (5.5)–(5.6) & (6.19)–(6.20), and `realKoksmaWStar`) | `EffectiveMahlerTNumbers.theorem_main` | `EffectiveMahlerTNumbers/MainTheorem.lean`, `comparator/Challenge.lean` |
| Standalone Definitions and Exact Paper Constants (eqs. (1.1)–(1.4), (4.1), (4.3)–(4.4), (4.6)–(4.7), (5.4)–(5.6), (6.1)–(6.2), (6.4)–(6.5), (6.7)–(6.8), (6.19)–(6.20)) | `exactArchC`, `exactArchc`, `exactPadicC`, `exactPadicc`, `realKoksmaWStar`, `koksmaWStar`, `mahlerW`, `padicKoksmaWStar`, `padicMahlerW` | `comparator/ChallengeDefs.lean` |
| Corollary 1.2(i) specialization ($`\tau_d = 4d^2`$, $`\varepsilon = 0^{\infty}`$, including $`\xi + i`$, with an existentially quantified computable rational lower sequence `c : ℕ → ℚ`; instantiating `theorem_main` gives `exactArchc`) | `EffectiveMahlerTNumbers.corollary_1_2_i` | `EffectiveMahlerTNumbers/MainTheorem.lean` |
| Section 2 (Primorial/LCM bounds & arithmetic progressions: Lemmas 2.1–2.2) | `primorial_le_four_pow`, `lcm_range_le_sixteen_pow`, `lemma_2_2_padicValNat`, `lemma_2_2_dvd` | `EffectiveMahlerTNumbers/Section3HermitePade.lean` |
| Section 2 (Archimedean dyadic & monic $`p`$-adic translates: Lemmas 2.3–2.4) | `lemma_2_3`, `padicBinomRoot`, `padicBinomApprox_spec`, `lemma_2_4`, `koksmaWStar_le_mahlerW`, `padicKoksmaWStar_le_padicMahlerW` | `EffectiveMahlerTNumbers/Section2Translates.lean` |
| Section 3 (Hermite–Padé approximants, Props. 3.3–3.4, Theorem 1.4(i)–(ii)) | `padeTaylorCoeff_eq_zero`, `padeDet_eq_monomial`, `padeQArch_abs_le`, `padeRArch_abs_le`, `padeQPadic_abs_le`, `padeRPadic_norm_le`, `theorem_1_4_arch`, `theorem_1_4_padic` | `EffectiveMahlerTNumbers/Section3HermitePade.lean` |
| Shared Uniform Finite-Prefix Helpers | `invSqrtApprox`, `clampTau`, `clampTauMono` | `EffectiveMahlerTNumbers/UniformHelpers.lean` |
| Sections 4–5 (Archimedean epoch-gated tree, exact `archT`/`archE1`, Theorem 1.1, Corollary 1.2) | `archEnv`, `approxEta`, `archTreeData`, `archPhi`, `archRatApprox`, `lemma_4_1_i`, `lemma_4_2_i`, `lemma_4_3_ii`, `lemma_5_1_i`, `proposition_5_2`, `proposition_5_3`, `theorem_1_1_and_cor_1_2` | `EffectiveMahlerTNumbers/Sections4And5RealComplex.lean` |
| Lemma 4.3 & Archimedean Uniform Finite-Prefix Computability | `archCApproxUniform`, `archCFUniform`, `archRFUniform`, `archc_eq_exactArchc`, `computableRat_archCApproxUniform`, `computableRat₂_archCFUniform`, `computableRat_archRFUniform` | `EffectiveMahlerTNumbers/ComputabilityArch.lean`, `EffectiveMahlerTNumbers/UniformExactArch.lean` |
| Section 6 ($`p`$-Adic epoch-gated tree, exact `padicT`/`padicE1`, Theorem 1.3) | `padicEpoch`, `padicTree`, `padicPhi`, `padicA`, `lemma_6_1_i`, `lemma_6_2_ii`, `lemma_6_2_iv_approx`, `lemma_6_3_i`, `proposition_6_4`, `proposition_6_5`, `theorem_1_3` | `EffectiveMahlerTNumbers/Section6Padic.lean` |
| Lemma 6.2(iv) & Joint $`(\tau, p)`$-Uniform Finite-Prefix Computability | `padicCApproxUniform`, `padicCFUniform`, `padicBFUniform`, `padicCConst_eq_exactPadicc`, `computableRat_padicCApproxUniform`, `computableRat₂_padicCFUniform`, `computable_padicBFUniform` | `EffectiveMahlerTNumbers/ComputabilityPadic.lean`, `EffectiveMahlerTNumbers/UniformExactPadic.lean` |

## Setup

Install `elan` if `lake` is not already available, then clone and build:

```bash
git clone https://github.com/princeanand099/effective-mahler-t-numbers-lean4.git
cd effective-mahler-t-numbers-lean4
lake exe cache get
lake build EffectiveMahlerTNumbers Solution
```

## Verification

```bash
sha256sum -c statement_lock.sha256
lake env lean EffectiveMahlerTNumbers/AuditAxioms.lean
lake comparator
```

`EffectiveMahlerTNumbers/AuditAxioms.lean` checks axiom dependencies across 21 declarations (`propext`, `Classical.choice`, `Quot.sound`); `lake comparator` checks the standalone challenge statement `EffectiveMahlerTNumbers.theorem_main` in `comparator/Challenge.lean` against `comparator/Solution.lean`.

## Repository Documentation

- [`PROOF-PATH.md`](PROOF-PATH.md): Module dependency structure and proof architecture.
- [`PROGRESS.md`](PROGRESS.md): Module inventory (11 library modules).
- [`EXTERNAL-AXIOMS.md`](EXTERNAL-AXIOMS.md): Axiom dependency record.
- [`ATTRIBUTION.md`](ATTRIBUTION.md) and [`CITATION.cff`](CITATION.cff): References and citation metadata.

## Citation

```bibtex
@misc{Anand2026MahlerTNumbers,
  author       = {Prince Anand},
  title        = {{Effective Constructions of Real, Complex, and $p$-Adic Mahler $T$-Numbers}},
  howpublished = {\url{https://github.com/princeanand099/effective-mahler-t-numbers-lean4}},
  month        = {December},
  year         = {2026}
}
```
