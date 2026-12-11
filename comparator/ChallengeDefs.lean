import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Computability.Partrec
import Mathlib.Data.EReal.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.Polynomial.Content

/-!
# Definitions for Effective Constructions of Real, Complex, and p-Adic Mahler T-Numbers

This file records the standard Mahler and Koksma approximation definitions from Section 1
of *Effective Constructions of Real, Complex, and p-Adic Mahler T-Numbers* (Prince Anand, 2026),
an explicit real-approximant variant `realKoksmaWStar` (`α ∈ ℝ`), standard Mathlib
Turing-computability predicates for rational-valued functions, and direct transcriptions of the
exact transcendence-measure parameters and constants from equations (1.1)–(1.4), (4.1), (4.3)–(4.4),
(4.6)–(4.7), (5.4)–(5.6), (6.1)–(6.2), (6.4)–(6.5), (6.7)–(6.8), and (6.19)–(6.20), formulated
solely on top of Mathlib.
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

/-! ### Exact Manuscript Parameters and Transcendence-Measure Constants -/

/-- Running monotone majorant `τtilde(d) := max_{2 ≤ j ≤ d} τ(j)` (Theorems 1.1 and 1.3). -/
def tauTilde (τ : ℕ → ℕ) (d : ℕ) : ℕ :=
  (Finset.Icc 2 d).sup τ

/-- Product exponent `E(n) := ∏_{2 ≤ d ≤ n} (d · τtilde(d))` (equation (5.4), `E(1) = 1`). -/
def exactExpE (τ : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∏ d ∈ Finset.Icc 2 n, (d * tauTilde τ d)

/-- Archimedean Hermite–Padé threshold `C(n, d) := 16 (64 d^3 · 256^d)^n` (equation (1.1)). -/
def exactPadeC (n d : ℕ) : ℕ :=
  16 * (64 * d ^ 3 * 256 ^ d) ^ n

/-- Archimedean Hermite–Padé constant `c_1(n, m) := (2 n! (2 n n! m)^{n + 1/2})^{-1}` (equation (1.2)). -/
noncomputable def exactC1Arch (n m : ℕ) : ℝ :=
  ((2 : ℝ) * (Nat.factorial n : ℝ) *
    (2 * (n : ℝ) * (Nat.factorial n : ℝ) * (m : ℝ)) ^ ((n : ℝ) + 1 / 2))⁻¹

/-- Archimedean generator parameter `m_d := 4 C(d - 1, d)^{2 d^2} + 2` (equation (4.1)). -/
def exactArchM (d : ℕ) : ℕ :=
  4 * (exactPadeC (d - 1) d) ^ (2 * d ^ 2) + 2

/-- Translated archimedean constant `c_2(n, d) := c_1(n, m_d) · 4^{-(n + 1)(n + 1/2)}` (equation (4.3)). -/
noncomputable def exactC2Arch (n d : ℕ) : ℝ :=
  exactC1Arch n (exactArchM d) * (4 : ℝ) ^ (-(((n : ℝ) + 1) * ((n : ℝ) + 1 / 2)))

/-- Archimedean epoch gating threshold
`T(D) := max_{1 ≤ n < D} ⌈(2 D^2 2^D / c_2(n, D))^{2(D + 2) / τ_2}⌉` (equation (4.4)). -/
noncomputable def exactArchT (τ : ℕ → ℕ) (D : ℕ) : ℕ :=
  (Finset.Ico 1 D).sup fun n =>
    Nat.ceil ((2 * (D : ℝ) ^ 2 * (2 : ℝ) ^ D / exactC2Arch n D) ^
      (2 * ((D : ℝ) + 2) / (τ 2 : ℝ)))

/-- Least integer `e_1 ≥ 2` such that `(m_2 (2^{e_1})^2)^4 ≥ 4 / c_2(1, 2)` (Section 4.1). -/
noncomputable def exactArchE1 : ℕ :=
  sInf { e : ℕ | 2 ≤ e ∧ 4 / exactC2Arch 1 2 ≤ ((exactArchM 2 * (2 ^ e) ^ 2 : ℕ) : ℝ) ^ 4 }

/-- State `(D_k, d_k, q_k^{low}, q_k^{high}, H_k^{low}, H_k^{high})` of the archimedean
envelope recursion (equations (4.6)–(4.7), 0-indexed so `k = 0` is stage 1). -/
structure ExactArchEnvState where
  epoch : ℕ
  deg : ℕ
  qLow : ℕ
  qHigh : ℕ
  hLow : ℕ
  hHigh : ℕ

/-- Single step of the archimedean height-envelope recursion (equations (4.6)–(4.7)). -/
noncomputable def exactArchEnvStep (τ : ℕ → ℕ) (s : ExactArchEnvState) : ExactArchEnvState :=
  let nextEpoch :=
    if s.deg < s.epoch then s.epoch
    else if exactArchT τ (s.epoch + 1) ≤ s.hLow then s.epoch + 1
    else s.epoch
  let nextDeg := if s.deg < s.epoch then s.deg + 1 else 2
  let nextQLow := 32 * s.hLow ^ (τ s.deg)
  let nextQHigh := 64 * s.hHigh ^ (τ s.deg)
  { epoch := nextEpoch
    deg := nextDeg
    qLow := nextQLow
    qHigh := nextQHigh
    hLow := exactArchM nextDeg * nextQLow ^ nextDeg
    hHigh := 2 * exactArchM nextDeg * (4 * nextQHigh) ^ nextDeg }

/-- Archimedean uniform height envelope at 0-indexed stage `k` (equations (4.6)–(4.7)). -/
noncomputable def exactArchEnv (τ : ℕ → ℕ) : ℕ → ExactArchEnvState
  | 0 =>
    { epoch := 2
      deg := 2
      qLow := 2 ^ exactArchE1
      qHigh := 2 ^ exactArchE1
      hLow := exactArchM 2 * (2 ^ exactArchE1) ^ 2
      hHigh := 2 * exactArchM 2 * (4 * 2 ^ exactArchE1) ^ 2 }
  | k + 1 => exactArchEnvStep τ (exactArchEnv τ k)

/-- Least 0-indexed stage `K_0(n)` with `d_k = n + 1` (Section 5.1). -/
noncomputable def exactArchK0 (τ : ℕ → ℕ) (n : ℕ) : ℕ :=
  sInf { k : ℕ | (exactArchEnv τ k).deg = n + 1 }

/-- Archimedean transcendence-measure exponent `C_n` in terms of `τtilde` (equation (5.5)). -/
def exactArchC (τ : ℕ → ℕ) (n : ℕ) : ℚ :=
  2 * (n : ℚ) * ((n : ℚ) + 3 / 2) ^ 2 * (exactExpE τ n : ℚ) + (n : ℚ) + 3 / 2

/-- Archimedean transcendence-measure constant `c_n` in terms of `τtilde` (equation (5.6)). -/
noncomputable def exactArchc (τ : ℕ → ℕ) (n : ℕ) : ℝ :=
  let τ' := tauTilde τ
  let E := exactExpE τ n
  let MStar := max 64 ((Finset.Icc 2 n).sup fun d => 64 * (2 * exactArchM d * 4 ^ d) ^ (τ' d))
  let K1 := 64 ^ E * MStar ^ (n * E)
  (1 / 2 : ℝ) * exactC2Arch n (n + 1) *
    min (((exactArchEnv τ' (exactArchK0 τ' n)).qHigh : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))))
        ((K1 : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))))

/-- Smallest prime `ℓ ∈ {2, 3}` distinct from `p`. -/
def exactAuxPrime (p : ℕ) : ℕ :=
  if p = 2 then 3 else 2

/-- p-adic Hermite–Padé threshold `B_p(n, d) := 72 (64 d^3 · 256^d)^n p^{2(1 + v_p(d))}` (equation (1.3)). -/
def exactPadeBp (p n d : ℕ) : ℕ :=
  72 * (64 * d ^ 3 * 256 ^ d) ^ n * p ^ (2 * (1 + padicValNat p d))

/-- p-adic Hermite–Padé constant
`c_1^{(p)}(n, v) := ((n + 1)! (2 (n + 1)! p^v)^{n + 1/2})^{-1}` (equation (1.4)). -/
noncomputable def exactC1Padic (p n v : ℕ) : ℝ :=
  ((Nat.factorial (n + 1) : ℝ) *
    ((2 : ℝ) * (Nat.factorial (n + 1) : ℝ) * (p : ℝ) ^ v) ^ ((n : ℝ) + 1 / 2))⁻¹

/-- Least integer `v_d ≥ 1` satisfying `p^{v_d} ≥ B_p(d - 1, d)^{2 d^2}` (equation (6.1)). -/
noncomputable def exactPadicV (p d : ℕ) : ℕ :=
  sInf { v : ℕ | 1 ≤ v ∧ exactPadeBp p (d - 1) d ^ (2 * d ^ 2) ≤ p ^ v }

/-- Unique integer `k_d ∈ {1, ..., ℓ^2 - 1}` with `1 + k_d p^{v_d} ≡ ℓ (mod ℓ^2)` (equation (6.2)). -/
noncomputable def exactPadicK (p d : ℕ) : ℕ :=
  sInf { k : ℕ | 1 ≤ k ∧ k ≤ (exactAuxPrime p) ^ 2 - 1 ∧
    (1 + k * p ^ exactPadicV p d) % (exactAuxPrime p) ^ 2 = exactAuxPrime p }

/-- p-adic generator integer `u_d := 1 + k_d p^{v_d}` (equation (6.2)). -/
noncomputable def exactPadicU (p d : ℕ) : ℕ :=
  1 + exactPadicK p d * p ^ exactPadicV p d

/-- Translated p-adic constant
`c_2^{(p)}(n, d) := c_1^{(p)}(n, v_d) · 2^{-(n + 1)(n + 3/2)}` (equation (6.4)). -/
noncomputable def exactC2Padic (p n d : ℕ) : ℝ :=
  exactC1Padic p n (exactPadicV p d) * (2 : ℝ) ^ (-(((n : ℝ) + 1) * ((n : ℝ) + 3 / 2)))

/-- p-adic epoch gating threshold
`T_p(D) := max_{1 ≤ n < D} ⌈(2 / c_2^{(p)}(n, D))^{2(D + 2) / τ_2}⌉` (equation (6.5)). -/
noncomputable def exactPadicT (τ : ℕ → ℕ) (p D : ℕ) : ℕ :=
  (Finset.Ico 1 D).sup fun n =>
    Nat.ceil ((2 / exactC2Padic p n D) ^ (2 * ((D : ℝ) + 2) / (τ 2 : ℝ)))

/-- Least integer `e_1^{(p)} ≥ 1` satisfying `(p^{2 e_1^{(p)}})^4 ≥ 2 / c_2^{(p)}(1, 2)` (Section 6.1). -/
noncomputable def exactPadicE1 (p : ℕ) : ℕ :=
  sInf { e : ℕ | 1 ≤ e ∧ 2 / exactC2Padic p 1 2 ≤ ((p : ℝ) ^ (2 * e)) ^ 4 }

/-- State `(D_k^{(p)}, d_k^{(p)}, q_k^{(p),low}, H_k^{(p),low}, q_k^{(p),high}, H_k^{(p),high})`
of the p-adic envelope recursion (equations (6.7)–(6.8), 0-indexed so `k = 0` is stage 1). -/
structure ExactPadicEpochState where
  epoch : ℕ
  deg : ℕ
  qLow : ℕ
  hLow : ℕ
  qHigh : ℕ
  hHigh : ℕ

/-- Single step of the p-adic height-envelope recursion (equations (6.7)–(6.8)). -/
noncomputable def exactPadicEpochStep (τ : ℕ → ℕ) (p : ℕ) (s : ExactPadicEpochState) :
    ExactPadicEpochState :=
  let nextEpoch :=
    if s.deg < s.epoch then s.epoch
    else if s.hLow < exactPadicT τ p (s.epoch + 1) then s.epoch
    else s.epoch + 1
  let nextDeg := if s.deg < s.epoch then s.deg + 1 else 2
  let nextQLow := p ^ 3 * s.hLow ^ (τ s.deg)
  let nextQHigh := p ^ 4 * s.hHigh ^ (τ s.deg)
  { epoch := nextEpoch
    deg := nextDeg
    qLow := nextQLow
    hLow := nextQLow ^ nextDeg
    qHigh := nextQHigh
    hHigh := 2 * exactPadicU p nextDeg * (2 * nextQHigh) ^ nextDeg }

/-- p-adic uniform height envelope at 0-indexed stage `k` (equations (6.7)–(6.8)). -/
noncomputable def exactPadicEpoch (τ : ℕ → ℕ) (p : ℕ) : ℕ → ExactPadicEpochState
  | 0 =>
    let q1 := p ^ exactPadicE1 p
    { epoch := 2
      deg := 2
      qLow := q1
      hLow := q1 ^ 2
      qHigh := q1
      hHigh := 2 * exactPadicU p 2 * (2 * q1) ^ 2 }
  | k + 1 => exactPadicEpochStep τ p (exactPadicEpoch τ p k)

/-- Least 0-indexed stage `K_0^{(p)}(n)` with `d_k^{(p)} = n + 1` (Section 6.3). -/
noncomputable def exactPadicK0 (τ : ℕ → ℕ) (p n : ℕ) : ℕ :=
  sInf { k : ℕ | (exactPadicEpoch τ p k).deg = n + 1 }

/-- p-adic transcendence-measure exponent `C_n^{(p)}` in terms of `τtilde` (equation (6.19)). -/
def exactPadicC (τ : ℕ → ℕ) (n : ℕ) : ℚ :=
  2 * (n : ℚ) * ((n : ℚ) + 3 / 2) ^ 2 * (exactExpE τ n : ℚ) + (n : ℚ) + 5 / 2

/-- p-adic transcendence-measure constant `c_n^{(p)}` in terms of `τtilde` (equation (6.20)). -/
noncomputable def exactPadicc (τ : ℕ → ℕ) (p n : ℕ) : ℝ :=
  let τ' := tauTilde τ
  let E := exactExpE τ n
  let MStar :=
    max (p ^ 4) ((Finset.Icc 2 n).sup fun d => p ^ 4 * (2 * exactPadicU p d * 2 ^ d) ^ (τ' d))
  let K1 := (p ^ 4) ^ E * MStar ^ (n * E)
  exactC2Padic p n (n + 1) *
    min (((exactPadicEpoch τ' p (exactPadicK0 τ' p n)).qHigh : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))))
        ((K1 : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))))

end EffectiveMahlerTNumbers
