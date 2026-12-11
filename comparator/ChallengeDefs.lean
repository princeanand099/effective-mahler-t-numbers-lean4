import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Computability.Partrec
import Mathlib.Data.EReal.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.Polynomial.Content

/-!
# Definitions for Effective Constructions of Real, Complex, and p-Adic Mahler T-Numbers

This file contains the standard Mahler and Koksma approximation definitions from Section 1
of *Effective Constructions of Real, Complex, and p-Adic Mahler T-Numbers* (Prince Anand, 2026),
an explicit real-approximant variant `realKoksmaWStar` (`α ∈ ℝ`), and standard Mathlib
Turing-computability predicates for rational-valued functions, formulated purely on top of Mathlib.
-/

namespace EffectiveMahlerTNumbers

/-- Naive height `H(P) := max_{0 ≤ j ≤ deg P} |a_j|` of an integer polynomial `P ∈ ℤ[X]`. -/
def polyHeight (P : Polynomial ℤ) : ℕ :=
  P.support.sup (fun j => (P.coeff j).natAbs)

/-- `F ∈ ℤ[X]` is the primitive minimal polynomial (with positive leading coefficient)
of a real algebraic number `α ∈ ℝ`. -/
def IsPrimitiveMinimalPolyR (F : Polynomial ℤ) (α : ℝ) : Prop :=
  Irreducible F ∧ F.IsPrimitive ∧ 0 < F.leadingCoeff ∧ Polynomial.aeval α F = 0

/-- `F ∈ ℤ[X]` is the primitive minimal polynomial (with positive leading coefficient)
of an algebraic number `α ∈ ℂ`. -/
def IsPrimitiveMinimalPolyC (F : Polynomial ℤ) (α : ℂ) : Prop :=
  Irreducible F ∧ F.IsPrimitive ∧ 0 < F.leadingCoeff ∧ Polynomial.aeval α F = 0

/-- `F ∈ ℤ[X]` is the primitive minimal polynomial (with positive leading coefficient)
of an algebraic number `α ∈ ℚ_p`. -/
def IsPrimitiveMinimalPolyQp (p : ℕ) [Fact p.Prime] (F : Polynomial ℤ) (α : ℚ_[p]) : Prop :=
  Irreducible F ∧ F.IsPrimitive ∧ 0 < F.leadingCoeff ∧ Polynomial.aeval α F = 0

/-- Mahler's approximation exponent `w_n(ξ)` for `ξ ∈ ℂ` and `n ≥ 1`:
the supremum of real `w` such that `0 < |P(ξ)| < H(P)^{-w}` has infinitely many solutions
in nonzero integer polynomials `P ∈ ℤ[X]` of degree at most `n`. -/
noncomputable def mahlerW (ξ : ℂ) (n : ℕ) : EReal :=
  sSup { x : EReal | ∃ w : ℝ, x = (w : EReal) ∧
    { P : Polynomial ℤ |
      P ≠ 0 ∧ P.natDegree ≤ n ∧
      0 < ‖Polynomial.aeval ξ P‖ ∧
      ‖Polynomial.aeval ξ P‖ < (polyHeight P : ℝ) ^ (-w) }.Infinite }

/-- Real-approximant Koksma exponent `w_n^{*,ℝ}(ξ)` for `ξ ∈ ℝ` and `n ≥ 1`:
the supremum of real `w` such that `0 < |ξ - α| < H(α)^{-w - 1}` has infinitely many solutions
in real algebraic numbers `α ∈ ℝ` of degree at most `n`. -/
noncomputable def realKoksmaWStar (ξ : ℝ) (n : ℕ) : EReal :=
  sSup { x : EReal | ∃ w : ℝ, x = (w : EReal) ∧
    { α : ℝ | ∃ F : Polynomial ℤ,
      IsPrimitiveMinimalPolyR F α ∧ F.natDegree ≤ n ∧
      0 < |ξ - α| ∧
      |ξ - α| < (polyHeight F : ℝ) ^ (-w - 1) }.Infinite }

/-- Koksma's approximation exponent `w_n^*(ξ)` for `ξ ∈ ℂ` and `n ≥ 1`:
the supremum of real `w` such that `0 < |ξ - α| < H(α)^{-w - 1}` has infinitely many solutions
in algebraic numbers `α ∈ ℂ` of degree at most `n`. -/
noncomputable def koksmaWStar (ξ : ℂ) (n : ℕ) : EReal :=
  sSup { x : EReal | ∃ w : ℝ, x = (w : EReal) ∧
    { α : ℂ | ∃ F : Polynomial ℤ,
      IsPrimitiveMinimalPolyC F α ∧ F.natDegree ≤ n ∧
      0 < ‖ξ - α‖ ∧
      ‖ξ - α‖ < (polyHeight F : ℝ) ^ (-w - 1) }.Infinite }

/-- p-adic Mahler approximation exponent `w_n(ξ)` for `ξ ∈ ℚ_p` and `n ≥ 1`:
the supremum of real `w` such that `0 < |P(ξ)|_p < H(P)^{-w - 1}` has infinitely many solutions
in nonzero integer polynomials `P ∈ ℤ[X]` of degree at most `n`. -/
noncomputable def padicMahlerW (p : ℕ) [Fact p.Prime] (ξ : ℚ_[p]) (n : ℕ) : EReal :=
  sSup { x : EReal | ∃ w : ℝ, x = (w : EReal) ∧
    { P : Polynomial ℤ |
      P ≠ 0 ∧ P.natDegree ≤ n ∧
      0 < ‖Polynomial.aeval ξ P‖ ∧
      ‖Polynomial.aeval ξ P‖ < (polyHeight P : ℝ) ^ (-w - 1) }.Infinite }

/-- p-adic Koksma approximation exponent `w_n^*(ξ)` for `ξ ∈ ℚ_p` and `n ≥ 1`:
the supremum of real `w` such that `0 < |ξ - α|_p < H(α)^{-w - 1}` has infinitely many solutions
in algebraic numbers `α ∈ ℚ_p` of degree at most `n`. -/
noncomputable def padicKoksmaWStar (p : ℕ) [Fact p.Prime] (ξ : ℚ_[p]) (n : ℕ) : EReal :=
  sSup { x : EReal | ∃ w : ℝ, x = (w : EReal) ∧
    { α : ℚ_[p] | ∃ F : Polynomial ℤ,
      IsPrimitiveMinimalPolyQp p F α ∧ F.natDegree ≤ n ∧
      0 < ‖ξ - α‖ ∧
      ‖ξ - α‖ < (polyHeight F : ℝ) ^ (-w - 1) }.Infinite }

/-- `ζ ∈ ℂ` is a Mahler T-number: `w_n(ζ) < ∞` for all `n ≥ 1` and
`lim sup_{n → ∞} w_n(ζ) / n = ∞`. -/
def IsComplexTNumber (ζ : ℂ) : Prop :=
  (∀ n ≥ 1, mahlerW ζ n < ⊤) ∧
  (∀ M : ℝ, ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧ ((M * (n : ℝ) : ℝ) : EReal) ≤ mahlerW ζ n)

/-- `ξ ∈ ℝ` is a real Mahler T-number. -/
def IsRealTNumber (ξ : ℝ) : Prop :=
  IsComplexTNumber (ξ : ℂ)

/-- `ξ ∈ ℚ_p` is a p-adic Mahler T-number: `w_n(ξ) < ∞` for all `n ≥ 1` and
`lim sup_{n → ∞} w_n(ξ) / n = ∞`. -/
def IsPadicTNumber (p : ℕ) [Fact p.Prime] (ξ : ℚ_[p]) : Prop :=
  (∀ n ≥ 1, padicMahlerW p ξ n < ⊤) ∧
  (∀ M : ℝ, ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧ ((M * (n : ℝ) : ℝ) : EReal) ≤ padicMahlerW p ξ n)

/-- A rational-valued function `f : α → ℚ` is Turing-computable if both its reduced numerator
`α → ℤ` and its reduced denominator `α → ℕ` are Mathlib `Computable`. -/
def ComputableRat {α : Type*} [Primcodable α] (f : α → ℚ) : Prop :=
  Computable (fun a => (f a).num) ∧ Computable (fun a => (f a).den)

/-- A binary rational-valued function `f : α → β → ℚ` is Turing-computable if both its reduced
numerator and its reduced denominator are Mathlib `Computable₂`. -/
def ComputableRat₂ {α β : Type*} [Primcodable α] [Primcodable β] (f : α → β → ℚ) : Prop :=
  Computable₂ (fun a b => (f a b).num) ∧ Computable₂ (fun a b => (f a b).den)

end EffectiveMahlerTNumbers
