# Effective Constructions of Real, Complex, and p-Adic Mahler T-Numbers

We prove in Lean 4 that for every integer sequence $(\tau_d)_{d \ge 2}$ satisfying $\tau_d \ge 4 d^2$, there exist continuous injections $\Phi : \{0,1\}^{\mathbb{N}} \to (5/4, 7/4)$, $\Phi_{\mathbb{C}}(\varepsilon) = \Phi(\varepsilon) + i \in \mathbb{C} \setminus \mathbb{R}$, and $\Phi_p : \{0,1\}^{\mathbb{N}} \to \mathbb{Z}_p$ (for every prime $p$) whose images consist of real, non-real complex, and $p$-adic Mahler $T$-numbers with prescribed superlinear growth of the Mahler and Koksma approximation exponents, uniform effective transcendence measures in every degree, and explicit rational or integer approximants.

The formalization follows Prince Anand's manuscript *Effective Constructions of Real, Complex, and $p$-Adic Mahler $T$-Numbers* (December 2026) on top of Lean 4 (`v4.35.0`) and Mathlib (`v4.35.0`) with zero external axioms and zero unproven hypotheses.

## Proof Structure

1. **Arithmetical preliminaries (`EffectiveMahlerTNumbers/Section2Translates.lean`, `Section3HermitePade.lean`)**:
   - Elementary primorial and least common multiple bounds ($\vartheta(m) \le 4^m$ and $\operatorname{lcm}(1, \dots, M) \le 16^M$) and $q$-adic valuation bounds for products of arithmetic progressions (Lemmas 2.1–2.2).
   - Minimal polynomials, Eisenstein irreducibility, primitivity, and two-sided height bounds for archimedean dyadic translates $(p + \eta)/2^e$ and monic $p$-adic translates $a + p^e \eta$, together with convergent $p$-adic binomial roots and modular integer truncations (Lemmas 2.3–2.4).
2. **Hermite–Padé linear independence measures (`EffectiveMahlerTNumbers/Section3HermitePade.lean`)**:
   - Explicit rational Hermite–Padé approximants to $(1 - z)^{j/d}$, vanishing order $(n+1)N$ at $z = 0$, non-vanishing monomial determinant $\Delta(z)$, cleared integer coefficients, and single-exponential archimedean and $p$-adic remainder bounds (Lemmas 3.1–3.2, Propositions 3.3–3.4).
   - Archimedean and $p$-adic linear independence measures for $(1 + 1/m)^{1/d}$ and $(1 + k p^v)^{1/d}$ whose height exponents depend only on the polynomial degree $n$ (Theorem 1.4(i)–(ii)).
3. **Archimedean epoch-gated tree and complex extension (`EffectiveMahlerTNumbers/Sections4And5RealComplex.lean`)**:
   - Epoch-gated dyadic nested-interval tree $\Phi : \{0,1\}^{\mathbb{N}} \to (5/4, 7/4)$, convergence, Cantor separation, epoch termination, rational approximants, bounded-gap denominator growth, and uniform transcendence measures (Lemmas 4.1–4.3, Lemma 5.1, Propositions 5.2–5.3, Theorem 1.1).
   - Complex translation $\Phi_{\mathbb{C}}(\varepsilon) = \Phi(\varepsilon) + i \in \mathbb{C} \setminus \mathbb{R}$ via norm polynomials $N(X) = P(X+i)P(X-i)$ (Corollary 1.2).
4. **$p$-Adic epoch-gated tree (`EffectiveMahlerTNumbers/Section6Padic.lean`)**:
   - Parallel $p$-adic epoch-gated tree $\Phi_p : \{0,1\}^{\mathbb{N}} \to \mathbb{Z}_p$, ultrametric convergence, Cantor separation, integer approximants, bounded-gap transfer, and uniform $p$-adic transcendence measures (Lemmas 6.1–6.3, Propositions 6.4–6.5, Theorem 1.3).
5. **Unified entry point (`EffectiveMahlerTNumbers/MainTheorem.lean`, `comparator/Challenge.lean`)**:
   - `EffectiveMahlerTNumbers.theorem_main` unifies Theorem 1.1, Corollary 1.2, and Theorem 1.3 into a single theorem checked against `comparator/Challenge.lean` by `lean-comparator`.

## Verification

```bash
sha256sum -c statement_lock.sha256
lake build ChallengeDefs Challenge EffectiveMahlerTNumbers Solution
lake env lean EffectiveMahlerTNumbers/AuditAxioms.lean
lake comparator --inadvisably-no-sandbox
```

See [PROOF-PATH.md](PROOF-PATH.md) for the module dependency map, [PROGRESS.md](PROGRESS.md) for verification status, and [EXTERNAL-AXIOMS.md](EXTERNAL-AXIOMS.md) for the axiom audit.
