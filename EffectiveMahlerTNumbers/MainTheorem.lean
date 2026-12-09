import ChallengeDefs
import EffectiveMahlerTNumbers.ComputabilityArch
import EffectiveMahlerTNumbers.ComputabilityPadic

/-!
# Unified Main Theorem and Corollary 1.2(i)

Combines Theorem 1.1, Corollary 1.2(i)–(ii), and Theorem 1.3 into the single
comparator-verified theorem `EffectiveMahlerTNumbers.theorem_main` with explicit
rational transcendence-measure bounds and formal Mathlib Turing computability
(`Computable` / `ComputableRat`), together with the standalone unconditional
`corollary_1_2_i` resolving Bugeaud's Problem 10 for `τ_d = 4 d^2`, `ε = (0, 0, ...)`.
-/

namespace EffectiveMahlerTNumbers

/-- Unified main theorem (Theorem 1.1, Corollary 1.2, and Theorem 1.3):
For any sequence of integers `(τ_d)_{d ≥ 2}` with `τ_d ≥ 4 d^2`, there exist:
1. A continuous injection `Φ : {0,1}^ℕ → (5/4, 7/4)`, rational transcendence-measure sequences
   `c, C : ℕ → ℚ`, a finite-prefix modulus `L : ℕ → ℕ`, and a finite-prefix rational approximant
   `r : List Bool → ℕ → ℚ` such that:
   - whenever `τ` is Turing-computable (`Computable τ`), `c`, `C`, `L`, and `r` are formally
     Turing-computable (`ComputableRat` / `Computable` / `ComputableRat₂`);
   - for every `ε : ℕ → Bool` and `M ≥ 1`, `|Φ ε - r (ε|_L(M)) M| < 2^{-M}`;
   - every `ξ = Φ(ε)` is a real Mahler T-number with `w_d(ξ) ≥ w_d^*(ξ) ≥ τ_d - 1` for all
     `d ≥ 2` and uniform effective transcendence measure `|P(ξ)| ≥ c_n · H(P)^{-C_n}`.
2. The complex translate `Φ_ℂ(ε) = Φ(ε) + i ∈ ℂ \ ℝ`, a continuous injection whose image
   consists of non-real complex Mahler T-numbers with `w_{2d}(ζ) ≥ (τ_d - 2)/2` and explicit
   effective transcendence measures derived from `(c, C)`.
3. For every prime `p`, a continuous injection `Φ_p : {0,1}^ℕ → ℤ_p`, rational transcendence-
   measure sequences `cp, Cp : ℕ → ℚ`, a finite-prefix modulus `Lp : ℕ → ℕ`, and a finite-prefix
   integer approximant `b : List Bool → ℕ → ℤ` such that:
   - whenever `Computable τ`, `cp`, `Cp`, `Lp`, and `b` are formally Turing-computable;
   - for every `ε : ℕ → Bool` and `M ≥ 1`, `‖Φ_p(ε) - b (ε|_Lp(M)) M‖_p < p^{-M}`;
   - every `ξ = Φ_p(ε)` is a p-adic Mahler T-number with `w_d(ξ) ≥ w_d^*(ξ) ≥ τ_d - 1` for
     all `d ≥ 2` and uniform effective p-adic transcendence measure
     `‖P(ξ)‖_p ≥ cp_n · H(P)^{-Cp_n}`. -/
theorem theorem_main (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) :
    (∃ (Φ : (ℕ → Bool) → ℝ) (c C : ℕ → ℚ) (L : ℕ → ℕ) (r : List Bool → ℕ → ℚ),
      Continuous Φ ∧ Function.Injective Φ ∧
      (∀ ε, (5 : ℝ) / 4 < Φ ε ∧ Φ ε < (7 : ℝ) / 4) ∧
      (∀ n ≥ 1, (0 : ℚ) < c n ∧ (0 : ℚ) < C n) ∧
      (Computable τ → ComputableRat c ∧ ComputableRat C ∧ Computable L ∧ ComputableRat₂ r) ∧
      (∀ ε M, 1 ≤ M →
        |Φ ε - (r (List.ofFn (fun i : Fin (L M) => ε i)) M : ℝ)| < (2 : ℝ)⁻¹ ^ M) ∧
      (∀ ε,
        IsRealTNumber (Φ ε) ∧
        (∀ d ≥ 2, ((τ d - 1 : ℕ) : EReal) ≤ koksmaWStar (Φ ε : ℂ) d ∧
                  koksmaWStar (Φ ε : ℂ) d ≤ mahlerW (Φ ε : ℂ) d) ∧
        (∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
          (c n : ℝ) * (polyHeight P : ℝ) ^ (-(C n : ℝ)) ≤ |Polynomial.aeval (Φ ε) P|)) ∧
      (∀ ε,
        let ζ : ℂ := (Φ ε : ℂ) + Complex.I
        ζ.im ≠ 0 ∧
        IsComplexTNumber ζ ∧
        (∀ d ≥ 2, (((τ d - 2 : ℕ) : ℝ) / 2 : EReal) ≤ mahlerW ζ (2 * d)) ∧
        (∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
          ((c (2 * n) : ℝ) / ((3 : ℝ) ^ (n + 1) * (4 : ℝ) ^ ((2 * n + 2 : ℝ) * (C (2 * n) : ℝ)))) *
            (polyHeight P : ℝ) ^ (-(2 * (C (2 * n) : ℝ) + 1)) ≤ ‖Polynomial.aeval ζ P‖))) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      ∃ (Φp : (ℕ → Bool) → ℤ_[p]) (cp Cp : ℕ → ℚ) (Lp : ℕ → ℕ) (b : List Bool → ℕ → ℤ),
        Continuous Φp ∧ Function.Injective Φp ∧
        (∀ n ≥ 1, (0 : ℚ) < cp n ∧ (0 : ℚ) < Cp n) ∧
        (Computable τ → ComputableRat cp ∧ ComputableRat Cp ∧ Computable Lp ∧ Computable₂ b) ∧
        (∀ ε M, 1 ≤ M →
          ‖((Φp ε : ℤ_[p]) : ℚ_[p]) -
            (b (List.ofFn (fun i : Fin (Lp M) => ε i)) M : ℚ_[p])‖ < (p : ℝ)⁻¹ ^ M) ∧
        (∀ ε,
          IsPadicTNumber p ((Φp ε : ℤ_[p]) : ℚ_[p]) ∧
          (∀ d ≥ 2, ((τ d - 1 : ℕ) : EReal) ≤ padicKoksmaWStar p ((Φp ε : ℤ_[p]) : ℚ_[p]) d ∧
                    padicKoksmaWStar p ((Φp ε : ℤ_[p]) : ℚ_[p]) d ≤ padicMahlerW p ((Φp ε : ℤ_[p]) : ℚ_[p]) d) ∧
          (∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
            (cp n : ℝ) * (polyHeight P : ℝ) ^ (-(Cp n : ℝ)) ≤
              ‖Polynomial.aeval ((Φp ε : ℤ_[p]) : ℚ_[p]) P‖))) :=
  ⟨theorem_1_1_and_cor_1_2_computable τ hτ, fun p _ => theorem_1_3_computable τ hτ p⟩

/-- **Corollary 1.2(i) (Bugeaud's Problem 10, canonical instance `τ_d = 4 d^2`, `ε = (0, 0, ...)`)**:
There exists a real Mahler T-number `ξ ∈ (5/4, 7/4)` with formally Turing-computable rational
approximants `r₀ : ℕ → ℚ` (`|ξ - r₀ M| < 2^{-M}` for all `M ≥ 1`), formally Turing-computable
positive rational transcendence-measure bounds `c, C : ℕ → ℚ`, lower bounds
`w_d(ξ) ≥ w_d^*(ξ) ≥ 4 d^2 - 1` for all `d ≥ 2`, and whose complex translate `ζ = ξ + i ∈ ℂ \ ℝ`
is a non-real complex Mahler T-number with `w_{2d}(ζ) ≥ (4 d^2 - 2)/2` and explicit effective
transcendence measures. -/
theorem corollary_1_2_i :
    ∃ (ξ : ℝ) (r₀ c C : ℕ → ℚ),
      (5 : ℝ) / 4 < ξ ∧ ξ < (7 : ℝ) / 4 ∧
      (∀ n ≥ 1, (0 : ℚ) < c n ∧ (0 : ℚ) < C n) ∧
      ComputableRat r₀ ∧ ComputableRat c ∧ ComputableRat C ∧
      (∀ M ≥ 1, |ξ - (r₀ M : ℝ)| < (2 : ℝ)⁻¹ ^ M) ∧
      IsRealTNumber ξ ∧
      (∀ d ≥ 2, ((4 * d ^ 2 - 1 : ℕ) : EReal) ≤ koksmaWStar (ξ : ℂ) d ∧
                koksmaWStar (ξ : ℂ) d ≤ mahlerW (ξ : ℂ) d) ∧
      (∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
        (c n : ℝ) * (polyHeight P : ℝ) ^ (-(C n : ℝ)) ≤ |Polynomial.aeval ξ P|) ∧
      (let ζ : ℂ := (ξ : ℂ) + Complex.I;
        ζ.im ≠ 0 ∧
        IsComplexTNumber ζ ∧
        (∀ d ≥ 2, (((4 * d ^ 2 - 2 : ℕ) : ℝ) / 2 : EReal) ≤ mahlerW ζ (2 * d)) ∧
        (∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
          ((c (2 * n) : ℝ) / ((3 : ℝ) ^ (n + 1) * (4 : ℝ) ^ ((2 * n + 2 : ℝ) * (C (2 * n) : ℝ)))) *
            (polyHeight P : ℝ) ^ (-(2 * (C (2 * n) : ℝ) + 1)) ≤ ‖Polynomial.aeval ζ P‖)) := by
  let τ : ℕ → ℕ := fun d => 4 * d ^ 2
  have hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d := fun _ _ => le_rfl
  have hτc : Computable τ := by
    have hmul : Primrec (fun d : ℕ => 4 * (d * d)) :=
      Primrec.nat_mul.comp (Primrec.const 4) (Primrec.nat_mul.comp Primrec.id Primrec.id)
    have heq : τ = fun d : ℕ => 4 * (d * d) := by
      funext d; dsimp [τ]; ring
    rw [heq]
    exact hmul.to_comp
  rcases (theorem_main τ hτ).1 with
    ⟨Φ, c, C, L, r, _, _, hrange, hpos, hcomp, happrox, hreal, hcomplex⟩
  rcases hcomp hτc with ⟨hc_comp, hC_comp, hL_comp, hr_comp⟩
  let ε0 : ℕ → Bool := fun _ => false
  let r₀ : ℕ → ℚ := fun M => r (List.replicate (L M) false) M
  have hrep_eq : ∀ M, List.ofFn (fun _ : Fin (L M) => false) = List.replicate (L M) false := by
    intro M
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  have hrep_comp : Computable (fun M : ℕ => List.replicate (L M) false) := by
    have hrep_prim : Primrec (fun k : ℕ => List.replicate k false) := by
      have hrec : Primrec (fun k : ℕ => (fun acc : List Bool => false :: acc)^[k] ([] : List Bool)) :=
        Primrec.nat_iterate Primrec.id (Primrec.const ([] : List Bool))
          (Primrec.list_cons.comp (Primrec.const false) Primrec.snd)
      have heq : (fun k : ℕ => List.replicate k false) =
          (fun k : ℕ => (fun acc : List Bool => false :: acc)^[k] ([] : List Bool)) := by
        funext k
        induction k with
        | zero => rfl
        | succ n ih =>
          rw [List.replicate_succ, Function.iterate_succ_apply', ← ih]
      rw [heq]
      exact hrec
    exact hrep_prim.to_comp.comp hL_comp
  have hr₀_comp : ComputableRat r₀ := by
    refine ⟨?_, ?_⟩
    · exact hr_comp.1.comp hrep_comp Computable.id
    · exact hr_comp.2.comp hrep_comp Computable.id
  refine ⟨Φ ε0, r₀, c, C, (hrange ε0).1, (hrange ε0).2, hpos, hr₀_comp, hc_comp, hC_comp, ?_,
    (hreal ε0).1, (hreal ε0).2.1, (hreal ε0).2.2, hcomplex ε0⟩
  intro M hM
  have h := happrox ε0 M hM
  simpa [r₀, ε0, hrep_eq M] using h

end EffectiveMahlerTNumbers
