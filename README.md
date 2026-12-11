# Effective Constructions of Real, Complex, and p-Adic Mahler T-Numbers

Prince Anand · December 2026

We prove in Lean 4 that for every integer sequence $`(\tau_d)_{d \ge 2}`$ with $`\tau_d \ge 4 d^2`$, setting $`\tilde{\tau}_d = \max_{2 \le j \le d} \tau_j`$ and $`E(n) = \prod_{2 \le d \le n} (d\,\tilde{\tau}_d)`$, there exist continuous injections
$$\Phi : \{0,1\}^{\mathbb{N}} \to \left(\frac{5}{4}, \frac{7}{4}\right), \qquad \Phi_{\mathbb{C}}(\varepsilon) = \Phi(\varepsilon) + i \in \mathbb{C} \setminus \mathbb{R}, \qquad \Phi_p : \{0,1\}^{\mathbb{N}} \to \mathbb{Z}_p$$
(for every prime $`p`$) whose images are Cantor sets of real, non-real complex, and $`p`$-adic Mahler $`T`$-numbers.

Every point $`\xi`$ in the real image satisfies $`\tau_d - 1 \le w_d^{*,\mathbb{R}}(\xi) \le w_d^*(\xi) \le w_d(\xi)`$ for all $`d \ge 2`$ (and every $`\xi \in \Phi_p(\{0,1\}^{\mathbb{N}})`$ satisfies $`\tau_d - 1 \le w_d^*(\xi) \le w_d(\xi)`$, while every $`\zeta \in \Phi_{\mathbb{C}}(\{0,1\}^{\mathbb{N}})`$ satisfies $`w_{2d}(\zeta) \ge (\tau_d - 2)/2`$), together with uniform effective rational transcendence measures $`(c, C)`$ and $`(c_p, C_p)`$ having explicit closed-form exponents $`C_n = 2n(n + 3/2)^2 E(n) + n + 3/2`$ and $`C_n^{(p)} = 2n(n + 3/2)^2 E(n) + n + 5/2`$ (independent of $`p`$) in every degree $`n \ge 1`$, plus finite-prefix rational/integer approximants $`r, b`$ with moduli $`L, L_p`$ that are formally Turing-computable (`Computable` / `ComputableRat` in Mathlib, and jointly computable in the prime $`p`$ for the $`p`$-adic family) whenever $`\tau`$ is computable.

The proof derives archimedean and $`p`$-adic linear independence measures for powers of binomial roots $`(1 + 1/m)^{1/d}`$ and $`(1 + k p^v)^{1/d}`$ via simultaneous Hermite–Padé approximants to $`(1 - z)^{j/d}`$, embeds dyadic rational and monic $`p`$-adic translates of these generators into epoch-gated nested-interval trees, proves formal Turing computability (including joint computability in $`p`$) for all tree parameters, approximants, and rational transcendence-measure bounds, and controls low-degree integer polynomials via bounded-gap height transfer and norm polynomials $`N(X) = P(X+i)P(X-i)`$.

## Lean formalization

The Lean 4 development (pinned to `v4.35.0` in `lean-toolchain`, with Mathlib4 and `leanprover/comparator` pinned in `lakefile.toml`) formalizes Theorem 1.1, Corollary 1.2(i)–(ii), Theorem 1.3, and Theorem 1.4(i)–(ii) with no hypotheses and no external axioms.

| Manuscript Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| Unified Main Theorem (Theorem 1.1, Corollary 1.2, Theorem 1.3 with joint $`p`$-uniform computability, explicit exponents (5.5)/(6.19), and `realKoksmaWStar`) | `EffectiveMahlerTNumbers.theorem_main` | `EffectiveMahlerTNumbers/MainTheorem.lean`, `comparator/Challenge.lean` |
| Corollary 1.2(i) (Bugeaud's Problem 10, $`\tau_d = 4d^2`$, $`\varepsilon = 0^{\infty}`$) | `EffectiveMahlerTNumbers.corollary_1_2_i` | `EffectiveMahlerTNumbers/MainTheorem.lean` |
| Section 2 (Primorial/LCM bounds & arithmetic progressions: Lemmas 2.1–2.2) | `primorial_le_four_pow`, `lcm_range_le_sixteen_pow`, `lemma_2_2_padicValNat`, `lemma_2_2_dvd` | `EffectiveMahlerTNumbers/Section3HermitePade.lean` |
| Section 2 (Archimedean dyadic & monic $`p`$-adic translates: Lemmas 2.3–2.4) | `lemma_2_3`, `padicBinomRoot`, `padicBinomApprox_spec`, `lemma_2_4`, `koksmaWStar_le_mahlerW`, `padicKoksmaWStar_le_padicMahlerW` | `EffectiveMahlerTNumbers/Section2Translates.lean` |
| Section 3 (Hermite–Padé approximants, Props. 3.3–3.4, Theorem 1.4(i)–(ii)) | `padeTaylorCoeff_eq_zero`, `padeDet_eq_monomial`, `padeQArch_abs_le`, `padeRArch_abs_le`, `padeQPadic_abs_le`, `padeRPadic_norm_le`, `theorem_1_4_arch`, `theorem_1_4_padic` | `EffectiveMahlerTNumbers/Section3HermitePade.lean` |
| Sections 4–5 (Archimedean epoch-gated tree, Theorem 1.1, Corollary 1.2) | `archTreeData`, `archPhi`, `archRatApprox`, `lemma_4_1_i`, `lemma_4_2_i`, `lemma_4_3_ii`, `lemma_5_1_i`, `proposition_5_2`, `proposition_5_3`, `theorem_1_1_and_cor_1_2` | `EffectiveMahlerTNumbers/Sections4And5RealComplex.lean` |
| Lemma 4.3 & Archimedean Formal Turing Computability | `archcRat`, `archCRat`, `archModulus`, `archRatApproxPrefix`, `theorem_1_1_and_cor_1_2_computable`, `theorem_1_1_and_cor_1_2_strict`, `realKoksmaWStar_le_koksmaWStar` | `EffectiveMahlerTNumbers/ComputabilityArch.lean`, `EffectiveMahlerTNumbers/MainTheorem.lean` |
| Section 6 ($`p`$-Adic epoch-gated tree, Theorem 1.3) | `padicTree`, `padicPhi`, `padicA`, `lemma_6_1_i`, `lemma_6_2_ii`, `lemma_6_2_iv_approx`, `lemma_6_3_i`, `proposition_6_4`, `proposition_6_5`, `theorem_1_3` | `EffectiveMahlerTNumbers/Section6Padic.lean` |
| Lemma 6.2(iv) & Joint $`p`$-Uniform Formal Turing Computability | `padicCConstRatUniform`, `padicCExpRat`, `padicModulusUniform`, `padicAPrefixUniform`, `theorem_1_3_computable`, `theorem_1_3_computable_uniform` | `EffectiveMahlerTNumbers/ComputabilityPadic.lean` |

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

`EffectiveMahlerTNumbers/AuditAxioms.lean` checks axiom dependencies across 15 declarations (`propext`, `Classical.choice`, `Quot.sound`); `lake comparator` checks the standalone challenge statement `EffectiveMahlerTNumbers.theorem_main` in `comparator/Challenge.lean` against `comparator/Solution.lean`.

## Repository Documentation

- [`PROOF-PATH.md`](PROOF-PATH.md): Module dependency structure and proof architecture.
- [`PROGRESS.md`](PROGRESS.md): Module inventory (8 library modules).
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
