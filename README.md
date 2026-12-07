# Effective Constructions of Real, Complex, and p-Adic Mahler T-Numbers

We prove in Lean 4 that for every integer sequence $(\tau_d)_{d \ge 2}$ satisfying $\tau_d \ge 4 d^2$, there exist continuous injections $\Phi : \{0,1\}^{\mathbb{N}} \to (5/4, 7/4)$, $\Phi_{\mathbb{C}}(\varepsilon) = \Phi(\varepsilon) + i \in \mathbb{C} \setminus \mathbb{R}$, and $\Phi_p : \{0,1\}^{\mathbb{N}} \to \mathbb{Z}_p$ (for every prime $p$) whose images consist of real, non-real complex, and $p$-adic Mahler $T$-numbers with prescribed superlinear growth of the Mahler and Koksma approximation exponents, uniform effective transcendence measures in every degree, and explicit rational or integer approximants.

## Lean Formalization

The development is pinned to Lean 4 `v4.35.0` (`lean-toolchain`), Mathlib4 `v4.35.0`, and `leanprover/comparator` `v4.35.0` (`lakefile.toml`), with zero external axioms and zero unproven hypotheses.

| Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| Unified Main Theorem (Theorem 1.1, Corollary 1.2, Theorem 1.3) | `EffectiveMahlerTNumbers.theorem_main` | `EffectiveMahlerTNumbers/MainTheorem.lean`, `comparator/Challenge.lean` |
| Lemmas 2.1–2.2 (Primorial, LCM, and arithmetic progression valuations) | `primorial_le_four_pow`, `lcm_range_le_sixteen_pow`, `lemma_2_2_padicValNat`, `lemma_2_2_dvd` | `EffectiveMahlerTNumbers/Section3HermitePade.lean` |
| Lemmas 2.3–2.4 (Archimedean dyadic and monic $p$-adic translates) | `lemma_2_3`, `padicBinomRoot`, `padicBinomApprox_spec`, `lemma_2_4` | `EffectiveMahlerTNumbers/Section2Translates.lean` |
| Lemmas 3.1–3.2, Propositions 3.3–3.4, Theorem 1.4(i)–(ii) (Hermite–Padé measures) | `padeTaylorCoeff_eq_zero`, `padeDet_eq_monomial`, `theorem_1_4_arch`, `theorem_1_4_padic` | `EffectiveMahlerTNumbers/Section3HermitePade.lean` |
| Sections 4–5 (Archimedean epoch-gated tree, Theorem 1.1, Corollary 1.2) | `archPhi`, `proposition_5_2`, `proposition_5_3`, `theorem_1_1_and_cor_1_2` | `EffectiveMahlerTNumbers/Sections4And5RealComplex.lean` |
| Section 6 ($p$-Adic epoch-gated tree, Theorem 1.3) | `padicPhi`, `proposition_6_4`, `proposition_6_5`, `theorem_1_3` | `EffectiveMahlerTNumbers/Section6Padic.lean` |

## Setup

```bash
git clone https://github.com/princeanand099/effective-mahler-t-numbers-lean4.git
cd effective-mahler-t-numbers-lean4
lake exe cache get
lake build ChallengeDefs Challenge EffectiveMahlerTNumbers Solution
```

## Verification

```bash
sha256sum -c statement_lock.sha256
lake env lean EffectiveMahlerTNumbers/AuditAxioms.lean
lake comparator
```

- [`PROOF-PATH.md`](PROOF-PATH.md): Module dependency structure and proof architecture.
- [`PROGRESS.md`](PROGRESS.md): Module inventory.
- [`EXTERNAL-AXIOMS.md`](EXTERNAL-AXIOMS.md): Axiom dependency record.
- [`ATTRIBUTION.md`](ATTRIBUTION.md) and [`CITATION.cff`](CITATION.cff): License and citation metadata.
