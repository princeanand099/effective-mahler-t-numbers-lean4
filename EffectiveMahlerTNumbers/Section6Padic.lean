import ChallengeDefs
import EffectiveMahlerTNumbers.Section2Translates
import EffectiveMahlerTNumbers.Section3HermitePade
import Mathlib.Data.Nat.Log

/-!
# Section 6: The p-Adic Epoch-Gated Construction and Proof of Theorem 1.3

This file formalizes Section 6 of
*Effective Constructions of Real, Complex, and p-Adic Mahler T-Numbers* (Prince Anand, 2026):
1. Subsection 6.1: p-adic generators `(v_d, k_d, u_d, η_d)`, constants `c_2^{(p)}(n, d)`,
   epoch gating thresholds `T_p(D)`, and recursive envelopes.
2. Subsection 6.2: The p-adic Cantor tree `Φ_p : {0, 1}^ℕ → ℤ_p` and Lemmas 6.1–6.2
   (convergence, ultrametric Cantor separation, continuity, injectivity, epoch termination,
   bounded-gap property, and explicit integer approximants `b_M(ε)`).
3. Subsection 6.3: p-adic height cutoffs `B_k^{(p)}(n)` and bounded-gap transfer
   (Lemma 6.3 and Proposition 6.4).
4. Subsection 6.4: Uniform p-adic transcendence measures (Proposition 6.5) and
   the proof of Theorem 1.3 (`theorem_1_3`).
-/

namespace EffectiveMahlerTNumbers

open Polynomial
open scoped BigOperators Topology

/-! ## Part 1: Monotone Majorant and Subsection 6.1 (Generators, Constants, Thresholds) -/

/-- Monotone majorant `τ̃(d) := max_{2 ≤ j ≤ d} τ(j)` used in Theorem 1.3. -/
def padicTauTilde (τ : ℕ → ℕ) (d : ℕ) : ℕ :=
  (Finset.Icc 2 d).sup τ

lemma padicTauTilde_ge_self (τ : ℕ → ℕ) {d : ℕ} (hd : 2 ≤ d) :
    τ d ≤ padicTauTilde τ d :=
  Finset.le_sup (f := τ) (Finset.mem_Icc.mpr ⟨hd, le_rfl⟩)

lemma padicTauTilde_ge_four_sq (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    {d : ℕ} (hd : 2 ≤ d) : 4 * d ^ 2 ≤ padicTauTilde τ d :=
  le_trans (hτ d hd) (padicTauTilde_ge_self τ hd)

lemma padicTauTilde_mono (τ : ℕ → ℕ) {d₁ d₂ : ℕ} (h12 : d₁ ≤ d₂) :
    padicTauTilde τ d₁ ≤ padicTauTilde τ d₂ :=
  Finset.sup_mono (Finset.Icc_subset_Icc_right h12)

/-- Exact integer value of `B_p(n, d)` for computable p-adic parameter generation. -/
def padeBpNat (p n d : ℕ) : ℕ :=
  72 * (64 * d ^ 3 * 256 ^ d) ^ n * p ^ (2 * (1 + padicValNat p d))

lemma padeBpNat_cast (p n d : ℕ) : (padeBpNat p n d : ℝ) = padeBp p n d := by
  unfold padeBpNat padeBp
  push_cast
  ring

/-- The p-adic exponent `v_d ≥ 1` satisfying `p ^ v_d ≥ B_p(d - 1, d) ^ (2 d^2)` from (6.1). -/
def padicV (p d : ℕ) : ℕ :=
  max 1 (Nat.clog p (padeBpNat p (d - 1) d ^ (2 * d ^ 2)))

lemma padicV_pos (p d : ℕ) : 1 ≤ padicV p d :=
  le_max_left 1 _

lemma padeBp_mono_n (p : ℕ) [Fact p.Prime] {n₁ n₂ d : ℕ} (hd : 2 ≤ d) (h12 : n₁ ≤ n₂) :
    padeBp p n₁ d ≤ padeBp p n₂ d := by
  unfold padeBp
  have hbase : (1 : ℝ) ≤ 64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have h1 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
    have h2 : (1 : ℝ) ≤ (256 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    nlinarith
  have hpow : (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ n₁ ≤
      (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ n₂ := pow_le_pow_right₀ hbase h12
  have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ (2 * (1 + padicValNat p d)) := by positivity
  nlinarith

lemma padeBp_gt_two (p : ℕ) [Fact p.Prime] {n d : ℕ} (hd : 2 ≤ d) :
    2 < padeBp p n d := by
  unfold padeBp
  have hp : p.Prime := Fact.out
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hbase : (1 : ℝ) ≤ 64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
    have h2 : (1 : ℝ) ≤ (256 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    nlinarith
  have hpow1 : (1 : ℝ) ≤ (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ n := one_le_pow₀ hbase
  have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ (2 * (1 + padicValNat p d)) :=
    one_le_pow₀ (by exact_mod_cast hp.one_le)
  nlinarith

lemma padicV_pow_ge (p : ℕ) [Fact p.Prime] {d : ℕ} (_hd : 2 ≤ d) :
    padeBp p (d - 1) d ^ (2 * d ^ 2) ≤ (p : ℝ) ^ padicV p d := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  set N := padeBpNat p (d - 1) d ^ (2 * d ^ 2)
  have h1 : padeBp p (d - 1) d ^ (2 * d ^ 2) = (N : ℝ) := by
    dsimp [N]; rw [← padeBpNat_cast, Nat.cast_pow]
  have h2 : N ≤ p ^ Nat.clog p N := Nat.le_pow_clog hp.one_lt N
  have h2R : (N : ℝ) ≤ (p : ℝ) ^ Nat.clog p N := by exact_mod_cast h2
  have h3 : (p : ℝ) ^ Nat.clog p N ≤ (p : ℝ) ^ padicV p d :=
    pow_le_pow_right₀ hp1 (le_max_right 1 _)
  rw [h1]
  exact le_trans h2R h3

lemma padicV_pow_ge_n (p : ℕ) [Fact p.Prime] {n d : ℕ} (hd : 2 ≤ d) (_hn1 : 1 ≤ n) (hnd : n < d) :
    padeBp p n d ^ (2 * n ^ 2 + 3 * n) ≤ (p : ℝ) ^ padicV p d := by
  have hB1 : 1 ≤ padeBp p n d := le_of_lt (lt_trans one_lt_two (padeBp_gt_two p hd))
  have hBmono : padeBp p n d ≤ padeBp p (d - 1) d := padeBp_mono_n p hd (by omega)
  have hexp : 2 * n ^ 2 + 3 * n ≤ 2 * d ^ 2 := by
    have hnd1 : n + 1 ≤ d := hnd
    nlinarith
  calc padeBp p n d ^ (2 * n ^ 2 + 3 * n)
      ≤ padeBp p (d - 1) d ^ (2 * n ^ 2 + 3 * n) :=
        pow_le_pow_left₀ (by linarith) hBmono _
    _ ≤ padeBp p (d - 1) d ^ (2 * d ^ 2) :=
        pow_le_pow_right₀ (le_trans hB1 hBmono) hexp
    _ ≤ (p : ℝ) ^ padicV p d := padicV_pow_ge p hd

lemma padicValNat_add_two_le_padicV (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 2 ≤ d) :
    padicValNat p d + 2 ≤ padicV p d := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hB_gt : (p : ℝ) ^ (2 * (1 + padicValNat p d)) < padeBp p (d - 1) d := by
    unfold padeBp
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have hbase : (1 : ℝ) ≤ 64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d := by
      have h1 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
      have h2 : (1 : ℝ) ≤ (256 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      nlinarith
    have hpow1 : (1 : ℝ) ≤ (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (d - 1) := one_le_pow₀ hbase
    have hppos : (0 : ℝ) < (p : ℝ) ^ (2 * (1 + padicValNat p d)) := by positivity
    nlinarith
  have hpow_lt : (p : ℝ) ^ (padicValNat p d + 2) < (p : ℝ) ^ padicV p d := by
    have hexp : 8 ≤ 2 * d ^ 2 := by nlinarith
    calc (p : ℝ) ^ (padicValNat p d + 2)
        ≤ (p : ℝ) ^ (8 * (2 * (1 + padicValNat p d))) :=
          pow_le_pow_right₀ hp1.le (by omega)
      _ = ((p : ℝ) ^ (2 * (1 + padicValNat p d))) ^ 8 := by rw [← pow_mul, mul_comm]
      _ < padeBp p (d - 1) d ^ 8 := pow_lt_pow_left₀ hB_gt (by positivity) (by norm_num)
      _ ≤ padeBp p (d - 1) d ^ (2 * d ^ 2) :=
          pow_le_pow_right₀ (le_of_lt (lt_trans one_lt_two (padeBp_gt_two p hd))) hexp
      _ ≤ (p : ℝ) ^ padicV p d := padicV_pow_ge p hd
  by_contra hlt
  push Not at hlt
  have := pow_le_pow_right₀ hp1.le (le_of_lt hlt)
  linarith

/-- The unique integer `k_d ∈ {1, ..., ℓ^2 - 1}` with `1 + k_d p^{v_d} ≡ ℓ (mod ℓ^2)` from (6.2),
computed by finite search over `{1, ..., ℓ^2 - 1}`. -/
def padicK (p d : ℕ) : ℕ :=
  ((List.range ((auxPrime p) ^ 2)).tail.find?
    (fun k => (1 + k * p ^ padicV p d) % (auxPrime p) ^ 2 == auxPrime p)).getD 1

lemma padicK_spec (p : ℕ) [Fact p.Prime] (d : ℕ) :
    1 ≤ padicK p d ∧ padicK p d ≤ (auxPrime p) ^ 2 - 1 ∧
      (1 + padicK p d * p ^ padicV p d) % (auxPrime p) ^ 2 = auxPrime p := by
  have hl_ge2 : 2 ≤ auxPrime p := (auxPrime_prime p).two_le
  have hl2_ge4 : 4 ≤ (auxPrime p) ^ 2 := by nlinarith
  rcases (exists_unique_padic_k p (padicV p d)).exists with ⟨k₀, hk₀1, hk₀2, hk₀mod⟩
  set L := (List.range ((auxPrime p) ^ 2)).tail
  set pred : ℕ → Bool := fun k => (1 + k * p ^ padicV p d) % (auxPrime p) ^ 2 == auxPrime p
  have hL_eq : L = (List.range ((auxPrime p) ^ 2 - 1)).map (· + 1) := by
    have hpos : (auxPrime p) ^ 2 = ((auxPrime p) ^ 2 - 1) + 1 := by omega
    rw [show L = (List.range ((auxPrime p) ^ 2)).tail from rfl, hpos, List.range_succ_eq_map]
    rfl
  have hk₀_mem : k₀ ∈ L := by
    rw [hL_eq, List.mem_map]
    refine ⟨k₀ - 1, ?_, by omega⟩
    rw [List.mem_range]
    omega
  have hk₀_pred : pred k₀ = true := by
    simp [pred, hk₀mod]
  have hfind_ne : L.find? pred ≠ none := by
    intro hnone
    have := List.find?_eq_none.mp hnone k₀ hk₀_mem
    simp [hk₀_pred] at this
  rcases Option.ne_none_iff_exists'.mp hfind_ne with ⟨k, hk_find⟩
  have hk_eq : padicK p d = k := by
    change (L.find? pred).getD 1 = k
    rw [hk_find]
    rfl
  rw [hk_eq]
  have hk_mem : k ∈ L := List.mem_of_find?_eq_some hk_find
  have hk_pred : pred k = true := List.find?_some hk_find
  rw [hL_eq, List.mem_map] at hk_mem
  rcases hk_mem with ⟨m, hm, rfl⟩
  rw [List.mem_range] at hm
  simp only [pred, beq_iff_eq] at hk_pred
  exact ⟨by omega, by omega, hk_pred⟩

/-- The integer `u_d := 1 + k_d p^{v_d}` from (6.2). -/
def padicU (p d : ℕ) : ℕ :=
  1 + padicK p d * p ^ padicV p d

lemma padicU_pos (p d : ℕ) : 1 ≤ padicU p d := by
  unfold padicU; omega

/-- The p-adic binomial generator `η_d^{(p)} := (1 + k_d p^{v_d})^{1/d} ∈ ℤ_p` from (6.2). -/
noncomputable def padicEta (p : ℕ) [Fact p.Prime] (d : ℕ) : ℤ_[p] :=
  padicBinomRoot p d (padicK p d) (padicV p d)

lemma padicEta_pow (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 2 ≤ d) :
    (padicEta p d) ^ d = 1 + (padicK p d : ℤ_[p]) * (p : ℤ_[p]) ^ padicV p d :=
  padicBinomRoot_pow p (by omega) (padicValNat_add_two_le_padicV p hd)

lemma padicEta_sub_one_norm_le (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 2 ≤ d) :
    ‖((padicEta p d : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ (p : ℝ)⁻¹ :=
  padicBinomRoot_sub_one_norm_le_inv p (by omega) (padicValNat_add_two_le_padicV p hd)

lemma padicEta_norm_eq_one (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 2 ≤ d) :
    ‖((padicEta p d : ℤ_[p]) : ℚ_[p])‖ = 1 := by
  have hp : p.Prime := Fact.out
  have h1 : ‖((padicEta p d : ℤ_[p]) : ℚ_[p]) - 1‖ < ‖(1 : ℚ_[p])‖ := by
    rw [norm_one]
    exact lt_of_le_of_lt (padicEta_sub_one_norm_le p hd)
      (inv_lt_one_iff₀.mpr (Or.inr (by exact_mod_cast hp.one_lt)))
  have heq : ((padicEta p d : ℤ_[p]) : ℚ_[p]) = 1 + (((padicEta p d : ℤ_[p]) : ℚ_[p]) - 1) := by
    ring
  rw [heq, padic_norm_add_eq_of_lt h1, norm_one]

/-- Equation (6.3): Linear independence measure for `η_d^{(p)}` from Theorem 1.4(ii). -/
theorem padicEta_measure (p : ℕ) [Fact p.Prime] {d n : ℕ}
    (hd : 2 ≤ d) (hn1 : 1 ≤ n) (hnd : n < d)
    (Q : Polynomial ℤ) (hQ0 : Q ≠ 0) (hQdeg : Q.natDegree ≤ n) :
    c1Padic p n (padicV p d) * (polyHeight Q : ℝ) ^ (-((n : ℝ) + 3 / 2)) ≤
      ‖Polynomial.aeval ((padicEta p d : ℤ_[p]) : ℚ_[p]) Q‖ := by
  have hk := padicK_spec p d
  exact theorem_1_4_padic p d n (padicV p d) (padicK p d)
    hd hn1 hnd (padicV_pos p d) (padicV_pow_ge_n p hd hn1 hnd)
    hk.1 (by simpa [auxPrime] using hk.2.1)
    (padicEta p d) (padicEta_pow p hd) (padicEta_sub_one_norm_le p hd)
    Q hQ0 hQdeg

/-- The constant `c_2^{(p)}(n, d) := c_1^{(p)}(n, v_d) * 2^{-(n+1)(n+3/2)}` from (6.4). -/
noncomputable def c2Padic (p n d : ℕ) : ℝ :=
  c1Padic p n (padicV p d) * (2 : ℝ) ^ (-((n + 1 : ℝ) * ((n : ℝ) + 3 / 2)))

lemma c1Padic_pos (p : ℕ) [Fact p.Prime] (n v : ℕ) : 0 < c1Padic p n v := by
  unfold c1Padic
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hf : (0 : ℝ) < (Nat.factorial (n + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
  have hbase : (0 : ℝ) < (2 : ℝ) * (Nat.factorial (n + 1) : ℝ) * (p : ℝ) ^ v := by positivity
  have hrpow : (0 : ℝ) < ((2 : ℝ) * (Nat.factorial (n + 1) : ℝ) * (p : ℝ) ^ v) ^ ((n : ℝ) + 1 / 2) :=
    Real.rpow_pos_of_pos hbase _
  positivity

lemma c1Padic_le_one (p : ℕ) [Fact p.Prime] (n v : ℕ) : c1Padic p n v ≤ 1 := by
  unfold c1Padic
  have hp : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hf : (1 : ℝ) ≤ (Nat.factorial (n + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
  have hpv : (1 : ℝ) ≤ (p : ℝ) ^ v := one_le_pow₀ hp
  have hbase : (1 : ℝ) ≤ (2 : ℝ) * (Nat.factorial (n + 1) : ℝ) * (p : ℝ) ^ v := by nlinarith
  have hrpow : (1 : ℝ) ≤ ((2 : ℝ) * (Nat.factorial (n + 1) : ℝ) * (p : ℝ) ^ v) ^ ((n : ℝ) + 1 / 2) :=
    Real.one_le_rpow hbase (by positivity)
  have hprod : (1 : ℝ) ≤ (Nat.factorial (n + 1) : ℝ) *
      ((2 : ℝ) * (Nat.factorial (n + 1) : ℝ) * (p : ℝ) ^ v) ^ ((n : ℝ) + 1 / 2) := by
    nlinarith
  exact inv_le_one_of_one_le₀ hprod

lemma c2Padic_pos (p : ℕ) [Fact p.Prime] (n d : ℕ) : 0 < c2Padic p n d := by
  unfold c2Padic
  have h1 := c1Padic_pos p n (padicV p d)
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-((n + 1 : ℝ) * ((n : ℝ) + 3 / 2))) :=
    Real.rpow_pos_of_pos (by norm_num) _
  positivity

lemma c2Padic_lt_one (p : ℕ) [Fact p.Prime] (n d : ℕ) : c2Padic p n d < 1 := by
  unfold c2Padic
  have h1 : c1Padic p n (padicV p d) ≤ 1 := c1Padic_le_one p n (padicV p d)
  have h1p : 0 < c1Padic p n (padicV p d) := c1Padic_pos p n (padicV p d)
  have hexp : -((n + 1 : ℝ) * ((n : ℝ) + 3 / 2)) < 0 := neg_lt_zero.mpr (by positivity)
  have h2 : (2 : ℝ) ^ (-((n + 1 : ℝ) * ((n : ℝ) + 3 / 2))) < 1 := by
    calc (2 : ℝ) ^ (-((n + 1 : ℝ) * ((n : ℝ) + 3 / 2)))
        < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
      _ = 1 := Real.rpow_zero 2
  nlinarith

/-- Computable integer upper bound on `(c_2^{(p)}(n, d))⁻¹`. -/
def c2PadicInvNat (p n d : ℕ) : ℕ :=
  (n + 1).factorial * (2 * (n + 1).factorial * p ^ padicV p d) ^ (n + 1) * 2 ^ ((n + 1) * (n + 2))

lemma c2PadicInvNat_pos (p : ℕ) [Fact p.Prime] (n d : ℕ) : 1 ≤ c2PadicInvNat p n d := by
  unfold c2PadicInvNat
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have h1 : 1 ≤ (n + 1).factorial := Nat.factorial_pos (n + 1)
  have h2 : 1 ≤ (2 * (n + 1).factorial * p ^ padicV p d) ^ (n + 1) :=
    Nat.one_le_pow _ _ (by nlinarith [Nat.one_le_pow (padicV p d) p hp])
  have h3 : 1 ≤ 2 ^ ((n + 1) * (n + 2)) := Nat.one_le_pow _ _ (by norm_num)
  exact Nat.mul_pos (Nat.mul_pos h1 h2) h3

lemma c2Padic_inv_le_nat (p : ℕ) [Fact p.Prime] (n d : ℕ) :
    (c2Padic p n d)⁻¹ ≤ (c2PadicInvNat p n d : ℝ) := by
  unfold c2Padic c1Padic c2PadicInvNat
  have hp : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hf : (1 : ℝ) ≤ (Nat.factorial (n + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
  have hpv : (1 : ℝ) ≤ (p : ℝ) ^ padicV p d := one_le_pow₀ hp
  have hbase : (1 : ℝ) ≤ (2 : ℝ) * (Nat.factorial (n + 1) : ℝ) * (p : ℝ) ^ padicV p d := by nlinarith
  rw [mul_inv, inv_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
  have hpow1 : ((2 : ℝ) * (Nat.factorial (n + 1) : ℝ) * (p : ℝ) ^ padicV p d) ^ ((n : ℝ) + 1 / 2) ≤
      ((2 : ℝ) * (Nat.factorial (n + 1) : ℝ) * (p : ℝ) ^ padicV p d) ^ (n + 1 : ℕ) := by
    conv_rhs => rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hbase ?_
    push_cast; linarith
  have hpow2 : (2 : ℝ) ^ ((n + 1 : ℝ) * ((n : ℝ) + 3 / 2)) ≤ (2 : ℝ) ^ ((n + 1) * (n + 2) : ℕ) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast; nlinarith
  have hmul : (Nat.factorial (n + 1) : ℝ) *
      ((2 : ℝ) * (Nat.factorial (n + 1) : ℝ) * (p : ℝ) ^ padicV p d) ^ ((n : ℝ) + 1 / 2) *
      (2 : ℝ) ^ ((n + 1 : ℝ) * ((n : ℝ) + 3 / 2)) ≤
      (Nat.factorial (n + 1) : ℝ) *
      ((2 : ℝ) * (Nat.factorial (n + 1) : ℝ) * (p : ℝ) ^ padicV p d) ^ (n + 1 : ℕ) *
      (2 : ℝ) ^ ((n + 1) * (n + 2) : ℕ) := by
    have hnonneg1 : 0 ≤ (Nat.factorial (n + 1) : ℝ) *
        ((2 : ℝ) * (Nat.factorial (n + 1) : ℝ) * (p : ℝ) ^ padicV p d) ^ ((n : ℝ) + 1 / 2) := by
      positivity
    have hnonneg2 : 0 ≤ (2 : ℝ) ^ ((n + 1) * (n + 2) : ℕ) := by positivity
    calc (Nat.factorial (n + 1) : ℝ) *
          ((2 : ℝ) * (Nat.factorial (n + 1) : ℝ) * (p : ℝ) ^ padicV p d) ^ ((n : ℝ) + 1 / 2) *
          (2 : ℝ) ^ ((n + 1 : ℝ) * ((n : ℝ) + 3 / 2))
        ≤ (Nat.factorial (n + 1) : ℝ) *
          ((2 : ℝ) * (Nat.factorial (n + 1) : ℝ) * (p : ℝ) ^ padicV p d) ^ ((n : ℝ) + 1 / 2) *
          (2 : ℝ) ^ ((n + 1) * (n + 2) : ℕ) :=
          mul_le_mul_of_nonneg_left hpow2 hnonneg1
      _ ≤ (Nat.factorial (n + 1) : ℝ) *
          ((2 : ℝ) * (Nat.factorial (n + 1) : ℝ) * (p : ℝ) ^ padicV p d) ^ (n + 1 : ℕ) *
          (2 : ℝ) ^ ((n + 1) * (n + 2) : ℕ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 (by positivity)) hnonneg2
  exact le_trans hmul (by push_cast; rfl)

/-- Exact integer inverse square `(c_1^{(p)}(n, v))^{-2}` from (1.4). -/
def c1PadicInvSq (p n v : ℕ) : ℕ :=
  ((n + 1).factorial) ^ 2 * (2 * (n + 1).factorial * p ^ v) ^ (2 * n + 1)

/-- Exact integer inverse square `(c_2^{(p)}(n, d))^{-2}` from (6.4). -/
def c2PadicInvSq (p n d : ℕ) : ℕ :=
  c1PadicInvSq p n (padicV p d) * 2 ^ ((n + 1) * (2 * n + 3))

lemma c1PadicInvSq_pos (p : ℕ) [Fact p.Prime] (n v : ℕ) : 1 ≤ c1PadicInvSq p n v := by
  unfold c1PadicInvSq
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hf : 0 < (n + 1).factorial := Nat.factorial_pos (n + 1)
  exact Nat.succ_le_of_lt (by positivity)

lemma c2PadicInvSq_pos (p : ℕ) [Fact p.Prime] (n d : ℕ) : 1 ≤ c2PadicInvSq p n d := by
  unfold c2PadicInvSq
  have h1 : 0 < c1PadicInvSq p n (padicV p d) := c1PadicInvSq_pos p n (padicV p d)
  exact Nat.succ_le_of_lt (by positivity)

lemma c1Padic_inv_sq_eq (p : ℕ) [Fact p.Prime] (n v : ℕ) :
    ((c1Padic p n v)⁻¹) ^ 2 = (c1PadicInvSq p n v : ℝ) := by
  unfold c1Padic c1PadicInvSq
  rw [inv_inv, mul_pow]
  have hbase : (0 : ℝ) ≤ 2 * (Nat.factorial (n + 1) : ℝ) * (p : ℝ) ^ v := by positivity
  rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hbase]
  have hexp : ((n : ℝ) + 1 / 2) * (2 : ℕ) = ((2 * n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast]
  push_cast
  ring

lemma c2Padic_inv_sq_eq (p : ℕ) [Fact p.Prime] (n d : ℕ) :
    ((c2Padic p n d)⁻¹) ^ 2 = (c2PadicInvSq p n d : ℝ) := by
  unfold c2Padic c2PadicInvSq
  rw [mul_inv, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv, mul_pow,
    c1Padic_inv_sq_eq p n (padicV p d)]
  rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : ((n + 1 : ℝ) * ((n : ℝ) + 3 / 2)) * (2 : ℕ) = (((n + 1) * (2 * n + 3) : ℕ) : ℝ) := by
    push_cast; ring
  rw [hexp, Real.rpow_natCast]
  push_cast
  ring

lemma padicTTerm_exists {t2 : ℕ} (ht2 : 1 ≤ t2) (p D n : ℕ) :
    ∃ K : ℕ, (4 * c2PadicInvSq p n D) ^ (D + 2) ≤ K ^ t2 :=
  ⟨(4 * c2PadicInvSq p n D) ^ (D + 2), Nat.le_self_pow (by omega) _⟩

/-- Exact ceiling `⌈(2 / c_2^{(p)}(n, D))^{2(D + 2) / t_2}⌉` via exact integer powering. -/
def padicTTerm (t2 p D n : ℕ) : ℕ :=
  if ht2 : 1 ≤ t2 then Nat.find (padicTTerm_exists ht2 p D n) else 2

lemma padicTTerm_eq_ceil {t2 : ℕ} (ht2 : 1 ≤ t2) (p : ℕ) [Fact p.Prime] (D n : ℕ) :
    padicTTerm t2 p D n =
      Nat.ceil ((2 / c2Padic p n D) ^ (2 * ((D : ℝ) + 2) / (t2 : ℝ))) := by
  have hc2_pos : 0 < c2Padic p n D := c2Padic_pos p n D
  have ht2_pos : (0 : ℝ) < (t2 : ℝ) := by exact_mod_cast (by omega : 0 < t2)
  set X : ℝ := 2 / c2Padic p n D
  have hX_nonneg : 0 ≤ X := by positivity
  have hX_sq : X ^ 2 = ((4 * c2PadicInvSq p n D : ℕ) : ℝ) := by
    change (2 / c2Padic p n D) ^ 2 = _
    rw [div_eq_mul_inv, mul_pow, c2Padic_inv_sq_eq p n D]
    push_cast
    ring
  have hiff : ∀ K : ℕ,
      (4 * c2PadicInvSq p n D) ^ (D + 2) ≤ K ^ t2 ↔
        X ^ (2 * ((D : ℝ) + 2) / (t2 : ℝ)) ≤ (K : ℝ) := by
    intro K
    rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hX_nonneg _) (Nat.cast_nonneg K) ht2_pos,
      ← Real.rpow_mul hX_nonneg, div_mul_cancel₀ _ ht2_pos.ne',
      show (2 * ((D : ℝ) + 2)) = ((2 * (D + 2) : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, Real.rpow_natCast, pow_mul, hX_sq]
    exact_mod_cast Iff.rfl
  unfold padicTTerm
  rw [dif_pos ht2]
  apply le_antisymm
  · exact Nat.find_min' _ ((hiff _).mpr (Nat.le_ceil _))
  · exact Nat.ceil_le.mpr ((hiff _).mp (Nat.find_spec (padicTTerm_exists ht2 p D n)))

/-- Exact p-adic epoch gating threshold `T_p(D)` from (6.5) (without extra monotonization). -/
def padicT (τ : ℕ → ℕ) (p D : ℕ) : ℕ :=
  max 2 ((Finset.Ico 1 D).sup (padicTTerm (τ 2) p D))

lemma padicT_ge_two (τ : ℕ → ℕ) (p D : ℕ) : 2 ≤ padicT τ p D :=
  le_max_left 2 _

lemma padicV_eq_exactPadicV (p : ℕ) [Fact p.Prime] (d : ℕ) :
    padicV p d = exactPadicV p d := by
  have hp : p.Prime := Fact.out
  have hne : { v : ℕ | 1 ≤ v ∧ exactPadeBp p (d - 1) d ^ (2 * d ^ 2) ≤ p ^ v }.Nonempty :=
    ⟨padicV p d, padicV_pos p d, le_trans (Nat.le_pow_clog hp.one_lt _)
      (Nat.pow_le_pow_right hp.pos (le_max_right 1 _))⟩
  unfold exactPadicV
  apply le_antisymm
  · apply le_csInf hne
    rintro v ⟨hv1, hv2⟩
    exact max_le hv1 ((Nat.clog_le_iff_le_pow hp.one_lt).mpr hv2)
  · exact Nat.sInf_le ⟨padicV_pos p d, le_trans (Nat.le_pow_clog hp.one_lt _)
      (Nat.pow_le_pow_right hp.pos (le_max_right 1 _))⟩

lemma padicK_eq_exactPadicK (p : ℕ) [Fact p.Prime] (d : ℕ) :
    padicK p d = exactPadicK p d := by
  have hk := padicK_spec p d
  rcases exists_unique_padic_k p (padicV p d) with ⟨k₀, _, hk₀⟩
  have huniq : ∀ {a b},
      (1 ≤ a ∧ a ≤ (auxPrime p) ^ 2 - 1 ∧ (1 + a * p ^ padicV p d) % (auxPrime p) ^ 2 = auxPrime p) →
      (1 ≤ b ∧ b ≤ (auxPrime p) ^ 2 - 1 ∧ (1 + b * p ^ padicV p d) % (auxPrime p) ^ 2 = auxPrime p) →
      a = b := fun ha hb => (hk₀ _ ha).trans (hk₀ _ hb).symm
  have hset : { k : ℕ | 1 ≤ k ∧ k ≤ (exactAuxPrime p) ^ 2 - 1 ∧
      (1 + k * p ^ exactPadicV p d) % (exactAuxPrime p) ^ 2 = exactAuxPrime p } = {padicK p d} := by
    ext k
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    rw [← padicV_eq_exactPadicV p d]
    exact ⟨fun h => huniq h hk, fun h => h ▸ hk⟩
  unfold exactPadicK
  rw [hset, csInf_singleton]

lemma padicU_eq_exactPadicU (p : ℕ) [Fact p.Prime] (d : ℕ) :
    padicU p d = exactPadicU p d := by
  unfold padicU exactPadicU
  rw [padicK_eq_exactPadicK p d, padicV_eq_exactPadicV p d]

lemma c2Padic_eq_exactC2Padic (p : ℕ) [Fact p.Prime] (n d : ℕ) :
    c2Padic p n d = exactC2Padic p n d := by
  unfold c2Padic exactC2Padic
  rw [padicV_eq_exactPadicV p d]
  rfl

lemma padicT_eq_exactPadicT {τ : ℕ → ℕ} (hτ2 : 1 ≤ τ 2) (p : ℕ) [Fact p.Prime]
    {D : ℕ} (hD : 3 ≤ D) : padicT τ p D = exactPadicT τ p D := by
  have hsup : (Finset.Ico 1 D).sup (padicTTerm (τ 2) p D) = exactPadicT τ p D := by
    unfold exactPadicT
    refine Finset.sup_congr rfl fun n _ => ?_
    rw [padicTTerm_eq_ceil hτ2 p D n, c2Padic_eq_exactC2Padic p n D]
  have hge2 : 2 ≤ exactPadicT τ p D := by
    have hmem : 1 ∈ Finset.Ico 1 D := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hc2_pos : 0 < exactC2Padic p 1 D := c2Padic_eq_exactC2Padic p 1 D ▸ c2Padic_pos p 1 D
    have hc2_lt1 : exactC2Padic p 1 D < 1 := c2Padic_eq_exactC2Padic p 1 D ▸ c2Padic_lt_one p 1 D
    have hbase : (1 : ℝ) < 2 / exactC2Padic p 1 D := by
      rw [one_lt_div hc2_pos]
      linarith
    have hexp : (0 : ℝ) < 2 * ((D : ℝ) + 2) / (τ 2 : ℝ) := by
      have : (0 : ℝ) < (τ 2 : ℝ) := by exact_mod_cast (by omega : 0 < τ 2)
      positivity
    have hrpow : (1 : ℝ) < (2 / exactC2Padic p 1 D) ^ (2 * ((D : ℝ) + 2) / (τ 2 : ℝ)) :=
      Real.one_lt_rpow hbase hexp
    have hceil : 1 < Nat.ceil ((2 / exactC2Padic p 1 D) ^ (2 * ((D : ℝ) + 2) / (τ 2 : ℝ))) :=
      Nat.lt_ceil.mpr (by simpa using hrpow)
    exact le_trans (by omega) (Finset.le_sup (f := fun n =>
      Nat.ceil ((2 / exactC2Padic p n D) ^ (2 * ((D : ℝ) + 2) / (τ 2 : ℝ)))) hmem)
  unfold padicT
  rw [hsup, Nat.max_eq_right hge2]

/-- Equation (6.6): Lower bound on `T_p(D)^{τ_2 / (2(n + 3/2))}`. -/
lemma padicT_rpow_ge (τ : ℕ → ℕ) (hτ2 : 16 ≤ τ 2) (p : ℕ) [Fact p.Prime]
    {D n : ℕ} (hD : 3 ≤ D) (hn1 : 1 ≤ n) (hnD : n < D) :
    2 / c2Padic p n D ≤ (padicT τ p D : ℝ) ^ ((τ 2 : ℝ) / (2 * ((D : ℝ) + 2))) ∧
    (padicT τ p D : ℝ) ^ ((τ 2 : ℝ) / (2 * ((D : ℝ) + 2))) ≤
      (padicT τ p D : ℝ) ^ ((τ 2 : ℝ) / (2 * ((n : ℝ) + 3 / 2))) := by
  have hc2_pos : 0 < c2Padic p n D := c2Padic_pos p n D
  have hτ2_pos : (0 : ℝ) < (τ 2 : ℝ) := by exact_mod_cast (by omega : 0 < τ 2)
  have hD2_pos : (0 : ℝ) < 2 * ((D : ℝ) + 2) := by positivity
  have hn32_pos : (0 : ℝ) < 2 * ((n : ℝ) + 3 / 2) := by positivity
  have hT_ge1 : (1 : ℝ) ≤ (padicT τ p D : ℝ) := by
    exact_mod_cast le_trans (by norm_num : 1 ≤ 2) (padicT_ge_two τ p D)
  have hterm_le : padicTTerm (τ 2) p D n ≤ padicT τ p D :=
    le_trans (Finset.le_sup (f := padicTTerm (τ 2) p D) (Finset.mem_Ico.mpr ⟨hn1, hnD⟩)) (le_max_right _ _)
  have hbase_le : (2 / c2Padic p n D) ^ ((2 * ((D : ℝ) + 2)) / (τ 2 : ℝ)) ≤ (padicT τ p D : ℝ) := by
    rw [padicTTerm_eq_ceil (by omega) p D n] at hterm_le
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hterm_le)
  have hpart1 : 2 / c2Padic p n D ≤ (padicT τ p D : ℝ) ^ ((τ 2 : ℝ) / (2 * ((D : ℝ) + 2))) := by
    have hpow := Real.rpow_le_rpow (by positivity) hbase_le (div_nonneg hτ2_pos.le hD2_pos.le)
    rw [← Real.rpow_mul (by positivity)] at hpow
    have hmul : 2 * ((D : ℝ) + 2) / (τ 2 : ℝ) * ((τ 2 : ℝ) / (2 * ((D : ℝ) + 2))) = 1 := by field_simp
    rwa [hmul, Real.rpow_one] at hpow
  have hpart2 : (padicT τ p D : ℝ) ^ ((τ 2 : ℝ) / (2 * ((D : ℝ) + 2))) ≤
      (padicT τ p D : ℝ) ^ ((τ 2 : ℝ) / (2 * ((n : ℝ) + 3 / 2))) := by
    apply Real.rpow_le_rpow_of_exponent_le hT_ge1
    apply div_le_div_of_nonneg_left hτ2_pos.le hn32_pos
    have : (n : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast hnD
    linarith
  exact ⟨hpart1, hpart2⟩

lemma padicE1_exists {p : ℕ} (hp : 2 ≤ p) :
    ∃ e : ℕ, 1 ≤ e ∧ 4 * c2PadicInvSq p 1 2 ≤ p ^ (16 * e) := by
  refine ⟨4 * c2PadicInvSq p 1 2 + 1, by omega, ?_⟩
  set N := 4 * c2PadicInvSq p 1 2
  have h1 : N < 2 ^ (N + 1) := lt_trans (by omega) Nat.lt_two_pow_self
  have h2 : 2 ^ (N + 1) ≤ p ^ (N + 1) := Nat.pow_le_pow_left hp _
  have h3 : p ^ (N + 1) ≤ p ^ (16 * (N + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Exact least initial exponent `e_1^{(p)} ≥ 1` satisfying `(p^{2 e_1})^4 ≥ 2 / c_2^{(p)}(1, 2)`. -/
def padicE1 (p : ℕ) : ℕ :=
  if hp : 2 ≤ p then Nat.find (padicE1_exists hp) else 1

lemma padicE1_pred_iff (p : ℕ) [Fact p.Prime] (e : ℕ) :
    4 * c2PadicInvSq p 1 2 ≤ p ^ (16 * e) ↔
      2 / c2Padic p 1 2 ≤ ((p : ℝ) ^ (2 * e)) ^ 4 := by
  have hc2_pos : 0 < c2Padic p 1 2 := c2Padic_pos p 1 2
  symm
  rw [← sq_le_sq₀ (by positivity) (by positivity), div_eq_mul_inv, mul_pow,
    c2Padic_inv_sq_eq p 1 2, ← pow_mul, ← pow_mul]
  norm_num
  rw [show 2 * e * 8 = 16 * e by ring]
  exact_mod_cast Iff.rfl

lemma padicE1_pos (p : ℕ) : 1 ≤ padicE1 p := by
  unfold padicE1
  split_ifs with hp
  · exact (Nat.find_spec (padicE1_exists hp)).1
  · exact le_rfl

lemma padicE1_spec (p : ℕ) [Fact p.Prime] :
    2 / c2Padic p 1 2 ≤ ((p : ℝ) ^ (2 * padicE1 p)) ^ 4 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h := (Nat.find_spec (padicE1_exists hp)).2
  rw [padicE1, dif_pos hp]
  exact (padicE1_pred_iff p _).mp h

lemma padicE1_eq_exactPadicE1 (p : ℕ) [Fact p.Prime] :
    padicE1 p = exactPadicE1 p := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hne : { e : ℕ | 1 ≤ e ∧ 2 / exactC2Padic p 1 2 ≤ ((p : ℝ) ^ (2 * e)) ^ 4 }.Nonempty :=
    ⟨padicE1 p, padicE1_pos p, c2Padic_eq_exactC2Padic p 1 2 ▸ padicE1_spec p⟩
  unfold exactPadicE1
  apply le_antisymm
  · have hmem := Nat.sInf_mem hne
    rw [padicE1, dif_pos hp]
    refine Nat.find_min' (padicE1_exists hp) ⟨hmem.1, (padicE1_pred_iff p _).mpr ?_⟩
    simpa only [c2Padic_eq_exactC2Padic p 1 2] using hmem.2
  · exact Nat.sInf_le ⟨padicE1_pos p, c2Padic_eq_exactC2Padic p 1 2 ▸ padicE1_spec p⟩

/-! ## Part 2: Epoch-Gated Degree Sequence and Recursive Envelopes (Subsections 6.1–6.2) -/

/-- State of the deterministic p-adic epoch-gated envelope recursion at step `k` (0-indexed). -/
structure PadicEpochState where
  D : ℕ
  d : ℕ
  qLow : ℕ
  HLow : ℕ
  qHigh : ℕ
  HHigh : ℕ

/-- Initial state at `k = 0` (paper's `k = 1`). -/
def padicEpochInit (p : ℕ) [Fact p.Prime] : PadicEpochState :=
  let q1 := p ^ padicE1 p
  { D := 2
    d := 2
    qLow := q1
    HLow := q1 ^ 2
    qHigh := q1
    HHigh := 2 * padicU p 2 * (2 * q1) ^ 2 }

/-- One step of the p-adic epoch-gated envelope recursion `(6.7)–(6.8)`. -/
def padicEpochStep (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
    (s : PadicEpochState) : PadicEpochState :=
  let nextPair : ℕ × ℕ :=
    if s.d < s.D then (s.D, s.d + 1)
    else if s.HLow < padicT τ p (s.D + 1) then (s.D, 2)
    else (s.D + 1, 2)
  let D' := nextPair.1
  let d' := nextPair.2
  let qL' := p ^ 3 * s.HLow ^ (τ s.d)
  let qH' := p ^ 4 * s.HHigh ^ (τ s.d)
  { D := D'
    d := d'
    qLow := qL'
    HLow := qL' ^ d'
    qHigh := qH'
    HHigh := 2 * padicU p d' * (2 * qH') ^ d' }

/-- The `k`-th p-adic epoch state (0-indexed: `k = 0` corresponds to paper's `k = 1`). -/
def padicEpoch (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] : ℕ → PadicEpochState
  | 0 => padicEpochInit p
  | k + 1 => padicEpochStep τ p (padicEpoch τ p k)

def padicD (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (k : ℕ) : ℕ := (padicEpoch τ p k).D
def padicDeg (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (k : ℕ) : ℕ := (padicEpoch τ p k).d
def padicQLow (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (k : ℕ) : ℕ := (padicEpoch τ p k).qLow
def padicHLow (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (k : ℕ) : ℕ := (padicEpoch τ p k).HLow
def padicQHigh (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (k : ℕ) : ℕ := (padicEpoch τ p k).qHigh
def padicHHigh (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (k : ℕ) : ℕ := (padicEpoch τ p k).HHigh

lemma padicEpoch_deg_bounds (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    2 ≤ padicDeg τ p k ∧ padicDeg τ p k ≤ padicD τ p k := by
  induction k with
  | zero => simp [padicDeg, padicD, padicEpoch, padicEpochInit]
  | succ k ih =>
    simp only [padicDeg, padicD, padicEpoch, padicEpochStep] at ih ⊢
    split_ifs <;> omega

lemma padicD_ge_two (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (k : ℕ) : 2 ≤ padicD τ p k :=
  le_trans (padicEpoch_deg_bounds τ p k).1 (padicEpoch_deg_bounds τ p k).2

lemma padicD_mono_step (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    padicD τ p k ≤ padicD τ p (k + 1) ∧ padicD τ p (k + 1) ≤ padicD τ p k + 1 := by
  simp only [padicD, padicEpoch, padicEpochStep]
  split_ifs <;> omega

lemma padicD_mono (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) :
    padicD τ p k₁ ≤ padicD τ p k₂ := by
  induction h12 with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (padicD_mono_step τ p _).1

lemma padicHLow_zero_ge_four (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] :
    4 ≤ padicHLow τ p 0 := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hpe : 2 ≤ p ^ padicE1 p := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ padicE1 p := Nat.pow_le_pow_right hp.pos (padicE1_pos p)
  simp only [padicHLow, padicEpoch, padicEpochInit]
  nlinarith

lemma padicHLow_sq_lt_succ (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] (k : ℕ) :
    padicHLow τ p k ^ 2 < padicHLow τ p (k + 1) := by
  have h4 : 4 ≤ padicHLow τ p k := by
    induction k with
    | zero => exact padicHLow_zero_ge_four τ p
    | succ m ih =>
      have hp : p.Prime := Fact.out
      have hdm : 2 ≤ padicDeg τ p m := (padicEpoch_deg_bounds τ p m).1
      have hdm1 : 2 ≤ padicDeg τ p (m + 1) := (padicEpoch_deg_bounds τ p (m + 1)).1
      have hτm : 16 ≤ τ (padicDeg τ p m) := by
        have := hτ (padicDeg τ p m) hdm
        nlinarith
      have hq : padicHLow τ p m ≤ padicQLow τ p (m + 1) := by
        simp only [padicQLow, padicEpoch, padicEpochStep]
        have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
        have hpow : padicHLow τ p m ≤ padicHLow τ p m ^ τ (padicDeg τ p m) :=
          Nat.le_self_pow (by omega) _
        exact le_trans hpow (Nat.le_mul_of_pos_left _ hp3)
      have hH : padicQLow τ p (m + 1) ^ 2 ≤ padicHLow τ p (m + 1) := by
        change padicQLow τ p (m + 1) ^ 2 ≤ padicQLow τ p (m + 1) ^ padicDeg τ p (m + 1)
        exact Nat.pow_le_pow_right (by omega) hdm1
      have hsq : padicHLow τ p m ≤ padicQLow τ p (m + 1) ^ 2 := by nlinarith
      omega
  have hp : p.Prime := Fact.out
  have hdk : 2 ≤ padicDeg τ p k := (padicEpoch_deg_bounds τ p k).1
  have hdk1 : 2 ≤ padicDeg τ p (k + 1) := (padicEpoch_deg_bounds τ p (k + 1)).1
  have hτk : 16 ≤ τ (padicDeg τ p k) := by
    have := hτ (padicDeg τ p k) hdk
    nlinarith
  have hq : p ^ 3 * padicHLow τ p k ^ 16 ≤ padicQLow τ p (k + 1) := by
    change p ^ 3 * padicHLow τ p k ^ 16 ≤ p ^ 3 * padicHLow τ p k ^ τ (padicDeg τ p k)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hτk)
  have hH : padicQLow τ p (k + 1) ^ 2 ≤ padicHLow τ p (k + 1) := by
    change padicQLow τ p (k + 1) ^ 2 ≤ padicQLow τ p (k + 1) ^ padicDeg τ p (k + 1)
    have hqpos : 1 ≤ padicQLow τ p (k + 1) := by
      have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
      have : 1 ≤ padicHLow τ p k ^ 16 := Nat.one_le_pow 16 _ (by omega)
      nlinarith
    exact Nat.pow_le_pow_right hqpos hdk1
  have hp3_ge : 8 ≤ p ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ p ^ 3 := Nat.pow_le_pow_left hp.two_le 3
  have h1 : padicHLow τ p k ^ 2 < padicHLow τ p k ^ 16 :=
    Nat.pow_lt_pow_right (by omega : 1 < padicHLow τ p k) (by omega)
  have h2 : padicHLow τ p k ^ 16 ≤ padicQLow τ p (k + 1) := by nlinarith
  have h3 : padicQLow τ p (k + 1) ≤ padicQLow τ p (k + 1) ^ 2 := by nlinarith
  omega

lemma padicHLow_strictMono (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] : StrictMono (padicHLow τ p) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have h1 := padicHLow_sq_lt_succ τ hτ p k
  have h2 : padicHLow τ p k ≤ padicHLow τ p k ^ 2 := by nlinarith
  omega

lemma padicHLow_ge_add_four (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] (k : ℕ) : k + 4 ≤ padicHLow τ p k := by
  induction k with
  | zero => simpa using padicHLow_zero_ge_four τ p
  | succ k ih =>
    have hlt := padicHLow_strictMono τ hτ p (Nat.lt_succ_self k)
    rw [Nat.succ_eq_add_one] at hlt
    omega

/-- Epoch gating invariant: whenever `3 ≤ D ≤ D_k`, we already have `T_p(D) ≤ H_low_k`. -/
lemma padicT_le_padicHLow_of_three_le_D (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∀ D, 3 ≤ D → D ≤ padicD τ p k → padicT τ p D ≤ padicHLow τ p k := by
  induction k with
  | zero =>
    intro D _ hle
    simp [padicD, padicEpoch, padicEpochInit] at hle
    omega
  | succ k ih =>
    intro D hD hle
    have hHle : padicHLow τ p k ≤ padicHLow τ p (k + 1) :=
      le_of_lt (padicHLow_strictMono τ hτ p (Nat.lt_succ_self k))
    change D ≤ (padicEpochStep τ p (padicEpoch τ p k)).D at hle
    simp only [padicEpochStep] at hle
    split_ifs at hle with h1 h2
    · exact le_trans (ih D hD hle) hHle
    · exact le_trans (ih D hD hle) hHle
    · push Not at h2
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact le_trans (ih D hD (Nat.le_of_lt_succ hlt)) hHle
      · exact le_trans h2 hHle

/-- Lemma 6.2(iii) (envelope form): if `d_{k+1} ≥ 3`, then `T_p(d_{k+1}) ≤ H_low_k`. -/
lemma padicT_le_padicHLow_prev (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] (k : ℕ) (hd : 3 ≤ padicDeg τ p (k + 1)) :
    padicT τ p (padicDeg τ p (k + 1)) ≤ padicHLow τ p k := by
  have hstep : padicD τ p (k + 1) = padicD τ p k ∧ padicDeg τ p (k + 1) ≤ padicD τ p k := by
    simp only [padicD, padicDeg, padicEpoch, padicEpochStep] at hd ⊢
    split_ifs at hd ⊢ with h1 h2
    · exact ⟨rfl, by omega⟩
    · omega
    · omega
  exact padicT_le_padicHLow_of_three_le_D τ hτ p k (padicDeg τ p (k + 1)) hd hstep.2

/-- Lemma 6.2 (Epoch termination): every epoch `E ≥ 2` is reached. -/
lemma padicD_surj_ge_two (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] (E : ℕ) (hE : 2 ≤ E) : ∃ k : ℕ, padicD τ p k = E := by
  induction E, hE using Nat.le_induction with
  | base => exact ⟨0, rfl⟩
  | succ E hE ih =>
    rcases ih with ⟨k₀, hk₀⟩
    set k₁ := max k₀ (padicT τ p (E + 1))
    have hD1_ge : E ≤ padicD τ p k₁ := hk₀ ▸ padicD_mono τ p (le_max_left _ _)
    have hH1_ge : padicT τ p (E + 1) ≤ padicHLow τ p k₁ :=
      le_trans (le_max_right k₀ _) (le_trans (Nat.le_add_right k₁ 4) (padicHLow_ge_add_four τ hτ p k₁))
    by_cases hD1_gt : E + 1 ≤ padicD τ p k₁
    · -- Discrete IVT from k₀ (where D = E) to k₁ (where D ≥ E + 1)
      have hex : ∃ m, E + 1 ≤ padicD τ p m := ⟨k₁, hD1_gt⟩
      let m := Nat.find hex
      have hm_ge : E + 1 ≤ padicD τ p m := Nat.find_spec hex
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm0' : m = 0 := by omega
        rw [hm0'] at hm_ge
        simp [padicD, padicEpoch, padicEpochInit] at hm_ge
        omega
      have hprev : padicD τ p (m - 1) < E + 1 :=
        lt_of_not_ge (Nat.find_min hex (by omega : m - 1 < m))
      have hstep := padicD_mono_step τ p (m - 1)
      have hm_eq : m - 1 + 1 = m := by omega
      rw [hm_eq] at hstep
      exact ⟨m, by omega⟩
    · have hD1_eq : padicD τ p k₁ = E := by omega
      -- Advance `E - padicDeg τ p k₁` steps to the end of the current cycle
      set r := E - padicDeg τ p k₁
      have hcycle : ∀ j ≤ r, padicD τ p (k₁ + j) = E ∧ padicDeg τ p (k₁ + j) = padicDeg τ p k₁ + j := by
        intro j hj
        induction j with
        | zero => exact ⟨hD1_eq, rfl⟩
        | succ j ihj =>
          rcases ihj (by omega) with ⟨hDj, hdj⟩
          have hlt : padicDeg τ p (k₁ + j) < padicD τ p (k₁ + j) := by
            have := (padicEpoch_deg_bounds τ p k₁).2
            omega
          have hstep : padicD τ p (k₁ + j + 1) = padicD τ p (k₁ + j) ∧
              padicDeg τ p (k₁ + j + 1) = padicDeg τ p (k₁ + j) + 1 := by
            simp only [padicD, padicDeg, padicEpoch, padicEpochStep] at hlt ⊢
            simp [hlt]
          rw [← add_assoc]; exact ⟨hstep.1.trans hDj, by omega⟩
      rcases hcycle r le_rfl with ⟨hDr, hdr⟩
      have hdeg_eq : padicDeg τ p (k₁ + r) = E := by
        have := (padicEpoch_deg_bounds τ p k₁).2
        omega
      have hHr : padicT τ p (E + 1) ≤ padicHLow τ p (k₁ + r) :=
        le_trans hH1_ge ((padicHLow_strictMono τ hτ p).monotone (Nat.le_add_right k₁ r))
      refine ⟨k₁ + r + 1, ?_⟩
      change (padicEpochStep τ p (padicEpoch τ p (k₁ + r))).D = E + 1
      have h1 : ¬ padicDeg τ p (k₁ + r) < padicD τ p (k₁ + r) := by omega
      have h2 : ¬ padicHLow τ p (k₁ + r) < padicT τ p (padicD τ p (k₁ + r) + 1) := by
        rw [hDr]; omega
      simp only [padicEpochStep]
      change (if padicDeg τ p (k₁ + r) < padicD τ p (k₁ + r) then (padicD τ p (k₁ + r), padicDeg τ p (k₁ + r) + 1)
        else if padicHLow τ p (k₁ + r) < padicT τ p (padicD τ p (k₁ + r) + 1) then (padicD τ p (k₁ + r), 2)
        else (padicD τ p (k₁ + r) + 1, 2)).1 = E + 1
      have h2' : ¬ padicHLow τ p (k₁ + r) < padicT τ p (E + 1) := by omega
      simp [hDr, hdeg_eq, h2']

/-- Lemma 6.2(i): Every integer `d ≥ 2` occurs infinitely often in `(d_k^{(p)})`. -/
lemma padicDeg_frequently_eq (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 2 ≤ d) :
    ∀ K : ℕ, ∃ k ≥ K, padicDeg τ p k = d := by
  intro K
  set E := max d (padicD τ p K) + 1
  have hE : 3 ≤ E := by omega
  have hex : ∃ m, padicD τ p m = E := padicD_surj_ge_two τ hτ p E (by omega)
  let m := Nat.find hex
  have hm_eq : padicD τ p m = E := Nat.find_spec hex
  have hm_gt_K : K < m := by
    by_contra hle
    push Not at hle
    have := padicD_mono τ p hle
    omega
  have hm_pos : 0 < m := by omega
  have hprev : padicD τ p (m - 1) ≠ E := Nat.find_min hex (by omega : m - 1 < m)
  have hm_deg : padicDeg τ p m = 2 := by
    have hstep : m = (m - 1) + 1 := by omega
    rw [hstep] at hm_eq ⊢
    change (padicEpochStep τ p (padicEpoch τ p (m - 1))).d = 2
    change (padicEpochStep τ p (padicEpoch τ p (m - 1))).D = E at hm_eq
    simp only [padicEpochStep] at hm_eq ⊢
    split_ifs at hm_eq ⊢ with h1 h2
    · exact absurd hm_eq hprev
    · exact absurd hm_eq hprev
    · rfl
  -- Now advance `d - 2` steps from `m`
  have hwalk : ∀ j ≤ d - 2, padicD τ p (m + j) = E ∧ padicDeg τ p (m + j) = 2 + j := by
    intro j hj
    induction j with
    | zero => exact ⟨hm_eq, hm_deg⟩
    | succ j ihj =>
      rcases ihj (by omega) with ⟨hDj, hdj⟩
      have hlt : padicDeg τ p (m + j) < padicD τ p (m + j) := by omega
      have hstep : padicD τ p (m + j + 1) = padicD τ p (m + j) ∧
          padicDeg τ p (m + j + 1) = padicDeg τ p (m + j) + 1 := by
        simp only [padicD, padicDeg, padicEpoch, padicEpochStep] at hlt ⊢
        simp [hlt]
      rw [← add_assoc]; exact ⟨hstep.1.trans hDj, by omega⟩
  exact ⟨m + (d - 2), by omega, by have := (hwalk (d - 2) le_rfl).2; omega⟩

/-- The least index `K_0^{(p)}(n)` with `d_k^{(p)} = n + 1`. -/
def padicK0 (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) : ℕ :=
  Nat.find (padicDeg_frequently_eq τ hτ p (by omega : 2 ≤ n + 1) 0)

lemma padicK0_deg (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    padicDeg τ p (padicK0 τ hτ p n hn) = n + 1 :=
  (Nat.find_spec (padicDeg_frequently_eq τ hτ p (by omega : 2 ≤ n + 1) 0)).2

lemma padicD_ge_of_ge_padicK0 (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] {n k : ℕ} (hn : 1 ≤ n) (hk : padicK0 τ hτ p n hn ≤ k) :
    n + 1 ≤ padicD τ p k := by
  have h1 : n + 1 ≤ padicD τ p (padicK0 τ hτ p n hn) := by
    rw [← padicK0_deg τ hτ p hn]
    exact (padicEpoch_deg_bounds τ p _).2
  exact le_trans h1 (padicD_mono τ p hk)

/-- Lemma 6.2(ii) (Bounded-gap property): consecutive indices `k₁ < k₂` with `k₁ ≥ K_0^{(p)}(n)`
and `d_{k₁}, d_{k₂} > n` satisfy either `k₂ = k₁ + 1`, or `k₂ = k₁ + n` with
`d_{k₁ + r} = r + 1` for `1 ≤ r ≤ n - 1` and `d_{k₂} = n + 1`. -/
theorem lemma_6_2_ii (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] {n k₁ k₂ : ℕ} (hn : 1 ≤ n)
    (hk₁ : padicK0 τ hτ p n hn ≤ k₁) (hk12 : k₁ < k₂)
    (hd1 : n < padicDeg τ p k₁) (hd2 : n < padicDeg τ p k₂)
    (hconsec : ∀ j, k₁ < j → j < k₂ → padicDeg τ p j ≤ n) :
    k₂ = k₁ + 1 ∨
      (k₂ = k₁ + n ∧ padicDeg τ p k₂ = n + 1 ∧
        ∀ r, 1 ≤ r → r < n → padicDeg τ p (k₁ + r) = r + 1) := by
  by_cases hlt : padicDeg τ p k₁ < padicD τ p k₁
  · left
    have hnext : padicDeg τ p (k₁ + 1) = padicDeg τ p k₁ + 1 := by
      simp only [padicDeg, padicD, padicEpoch, padicEpochStep] at hlt ⊢
      simp [hlt]
    by_contra hne
    have hlt2 : k₁ + 1 < k₂ := by omega
    have := hconsec (k₁ + 1) (by omega) hlt2
    omega
  · right
    have hdeg_next : padicDeg τ p (k₁ + 1) = 2 := by
      simp only [padicDeg, padicD, padicEpoch, padicEpochStep] at hlt ⊢
      split_ifs <;> first | exact absurd ‹_› hlt | rfl
    have hD_next : n + 1 ≤ padicD τ p (k₁ + 1) :=
      padicD_ge_of_ge_padicK0 τ hτ p hn (by omega)
    have hwalk : ∀ r, 1 ≤ r → r ≤ n →
        n + 1 ≤ padicD τ p (k₁ + r) ∧ padicDeg τ p (k₁ + r) = r + 1 := by
      intro r hr1 hrn
      induction r, hr1 using Nat.le_induction with
      | base => exact ⟨hD_next, hdeg_next⟩
      | succ r hr1 ihr =>
        rcases ihr (by omega) with ⟨hDr, hdr⟩
        have hlt_r : padicDeg τ p (k₁ + r) < padicD τ p (k₁ + r) := by omega
        have hstep : padicD τ p (k₁ + r + 1) = padicD τ p (k₁ + r) ∧
            padicDeg τ p (k₁ + r + 1) = padicDeg τ p (k₁ + r) + 1 := by
          simp only [padicD, padicDeg, padicEpoch, padicEpochStep] at hlt_r ⊢
          simp [hlt_r]
        have heq : k₁ + (r + 1) = k₁ + r + 1 := by omega
        rw [heq]
        exact ⟨hstep.1 ▸ hDr, by omega⟩
    have hk2_eq : k₂ = k₁ + n := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt2 | hgt2
      · have hr : 1 ≤ k₂ - k₁ ∧ k₂ - k₁ < n := by omega
        have hdeg_k2 := (hwalk (k₂ - k₁) hr.1 (le_of_lt hr.2)).2
        have heq : k₁ + (k₂ - k₁) = k₂ := by omega
        rw [heq] at hdeg_k2
        omega
      · have hdeg_n := (hwalk n hn le_rfl).2
        have := hconsec (k₁ + n) (by omega) hgt2
        omega
    refine ⟨hk2_eq, ?_, ?_⟩
    · rw [hk2_eq]; exact (hwalk n hn le_rfl).2
    · intro r hr1 hrn
      exact (hwalk r hr1 (le_of_lt hrn)).2

/-! ## Part 3: The p-Adic Cantor Tree and Lemma 6.1 (Subsection 6.2) -/

/-- Computable `j`-th coefficient of `(X - a)^d - q^d u ∈ ℤ[X]`. -/
def padicTranslateCoeff (d u q : ℕ) (a : ℤ) (j : ℕ) : ℤ :=
  if j ≤ d then
    (Nat.choose d j : ℤ) * (-a) ^ (d - j) - if j = 0 then (q : ℤ) ^ d * (u : ℤ) else 0
  else 0

/-- Computable construction of `padicTranslatePoly d u q a = (X - a)^d - q^d u ∈ ℤ[X]`. -/
def padicTranslatePolyComp (d u q : ℕ) (a : ℤ) : Polynomial ℤ :=
  Polynomial.ofFinsupp ⟨
    { support := (Finset.range (d + 1)).filter (fun j => padicTranslateCoeff d u q a j ≠ 0)
      toFun := padicTranslateCoeff d u q a
      mem_support_toFun := by
        intro j
        constructor
        · intro hj
          exact (Finset.mem_filter.mp hj).2
        · intro hne
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hne⟩
          by_contra h
          have : ¬ j ≤ d := by omega
          simp [padicTranslateCoeff, this] at hne }⟩

lemma padicTranslatePolyComp_eq (d u q : ℕ) (a : ℤ) :
    padicTranslatePolyComp d u q a = padicTranslatePoly d u q a := by
  ext j
  change padicTranslateCoeff d u q a j = (padicTranslatePoly d u q a).coeff j
  unfold padicTranslateCoeff padicTranslatePoly
  rw [Polynomial.coeff_sub, Polynomial.coeff_C, sub_eq_add_neg (X : Polynomial ℤ), add_pow,
    Polynomial.finsetSum_coeff]
  have hterm : ∀ m ∈ Finset.range (d + 1),
      (X ^ m * (-C a) ^ (d - m) * (d.choose m : Polynomial ℤ)).coeff j =
        if m = j then (d.choose j : ℤ) * (-a) ^ (d - j) else 0 := by
    intro m _
    rw [← Polynomial.C_neg, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
      mul_assoc, ← Polynomial.C_mul, mul_comm (X ^ m), Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    by_cases hmj : m = j
    · subst hmj; simp [mul_comm]
    · have hjm : j ≠ m := Ne.symm hmj
      simp [hmj, hjm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hjd : j ≤ d
  · have hmem : j ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    simp [hjd, hmem]
  · have hnot : j ∉ Finset.range (d + 1) := by
      rw [Finset.mem_range]; omega
    have hj0 : j ≠ 0 := by omega
    simp [hjd, hnot, hj0]

/-- Computable discrete state of the p-adic Cantor tree along a branch `ε : ℕ → Bool` at step `k`. -/
structure PadicTreeData where
  e : ℕ
  a : ℤ
  F : Polynomial ℤ
  H : ℕ

/-- Initial tree data at `k = 0` (paper's `k = 1`). -/
def padicTreeInit (p : ℕ) [Fact p.Prime] : PadicTreeData :=
  let e0 := padicE1 p
  let q0 := p ^ e0
  let F0 := padicTranslatePolyComp 2 (padicU p 2) q0 0
  { e := e0
    a := 0
    F := F0
    H := polyHeight F0 }

/-- One step of the p-adic Cantor tree recursion `(6.9)–(6.12)` from step `k` to `k + 1`,
consuming the bit `ε k : Bool`. -/
def padicTreeStep (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
    (k : ℕ) (bit : Bool) (s : PadicTreeData) : PadicTreeData :=
  let dk := padicDeg τ p k
  let dk1 := padicDeg τ p (k + 1)
  let e1 := Nat.clog p (p ^ 3 * s.H ^ (τ dk))
  let q1 := p ^ e1
  let b : ℤ := if bit then 1 else 0
  let approx := padicBinomApprox p dk (padicK p dk) (padicV p dk) e1
  let raw : ℤ := s.a + ((p ^ s.e : ℕ) : ℤ) * approx + (1 + b) * ((p ^ (e1 - 2) : ℕ) : ℤ)
  let a1 : ℤ := raw % (q1 : ℤ)
  let F1 := padicTranslatePolyComp dk1 (padicU p dk1) q1 a1
  { e := e1
    a := a1
    F := F1
    H := polyHeight F1 }

/-- The `k`-th computable tree data along `ε : ℕ → Bool`. -/
def padicTree (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
    (ε : ℕ → Bool) : ℕ → PadicTreeData
  | 0 => padicTreeInit p
  | k + 1 => padicTreeStep τ p k (ε k) (padicTree τ p ε k)

def padicE (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) (k : ℕ) : ℕ :=
  (padicTree τ p ε k).e
def padicQ (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) (k : ℕ) : ℕ :=
  p ^ (padicTree τ p ε k).e
def padicA (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) (k : ℕ) : ℤ :=
  (padicTree τ p ε k).a
def padicF (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) (k : ℕ) : Polynomial ℤ :=
  (padicTree τ p ε k).F
def padicH (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) (k : ℕ) : ℕ :=
  (padicTree τ p ε k).H

/-- The `k`-th p-adic algebraic approximant `α_k^{(p)}(ε) = a_k + p^{e_k} η_{d_k}^{(p)} ∈ ℤ_p`. -/
noncomputable def padicAlpha (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) (k : ℕ) : ℤ_[p] :=
  (padicA τ p ε k : ℤ_[p]) + (p : ℤ_[p]) ^ padicE τ p ε k * padicEta p (padicDeg τ p k)

lemma padicF_eq_padicTranslatePoly (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) (k : ℕ) :
    padicF τ p ε k = padicTranslatePoly (padicDeg τ p k) (padicU p (padicDeg τ p k))
      (padicQ τ p ε k) (padicA τ p ε k) := by
  cases k with
  | zero =>
    exact padicTranslatePolyComp_eq 2 (padicU p 2) (p ^ padicE1 p) 0
  | succ m =>
    exact padicTranslatePolyComp_eq (padicDeg τ p (m + 1)) (padicU p (padicDeg τ p (m + 1)))
      (padicQ τ p ε (m + 1)) (padicA τ p ε (m + 1))

lemma padicH_eq_polyHeight_padicTranslatePoly (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
    (ε : ℕ → Bool) (k : ℕ) :
    padicH τ p ε k = polyHeight (padicTranslatePoly (padicDeg τ p k) (padicU p (padicDeg τ p k))
      (padicQ τ p ε k) (padicA τ p ε k)) := by
  rw [← padicF_eq_padicTranslatePoly]
  cases k <;> rfl

lemma padicTree_congr (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] {ε ε' : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, ε j = ε' j) : padicTree τ p ε k = padicTree τ p ε' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [padicTree]
    rw [ih (fun j hj => h j (by omega)), h k (Nat.lt_succ_self k)]

lemma padicE_succ_bounds (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) (k : ℕ)
    (hHpos : 1 ≤ padicH τ p ε k) :
    3 ≤ padicE τ p ε (k + 1) ∧
    p ^ 3 * padicH τ p ε k ^ (τ (padicDeg τ p k)) ≤ padicQ τ p ε (k + 1) ∧
    padicQ τ p ε (k + 1) < p ^ 4 * padicH τ p ε k ^ (τ (padicDeg τ p k)) := by
  have hp : p.Prime := Fact.out
  set N := p ^ 3 * padicH τ p ε k ^ (τ (padicDeg τ p k))
  have hN_ge_p3 : p ^ 3 ≤ N :=
    Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  have hN_gt1 : 1 < N := by
    have : 8 ≤ p ^ 3 := by calc 8 = 2 ^ 3 := by norm_num
      _ ≤ p ^ 3 := Nat.pow_le_pow_left hp.two_le 3
    omega
  have hge : N ≤ p ^ Nat.clog p N := Nat.le_pow_clog hp.one_lt N
  have he3 : 3 ≤ Nat.clog p N := by
    by_contra hlt
    push Not at hlt
    have hpow : p ^ Nat.clog p N < p ^ 3 := Nat.pow_lt_pow_right hp.one_lt hlt
    omega
  have hlt_pred : p ^ (Nat.clog p N).pred < N := Nat.pow_pred_clog_lt_self hp.one_lt hN_gt1
  have hlt : p ^ Nat.clog p N < p * N := by
    have hsucc : Nat.clog p N = (Nat.clog p N).pred + 1 := (Nat.succ_pred_eq_of_pos (by omega)).symm
    conv_lhs => rw [hsucc, pow_succ']
    exact Nat.mul_lt_mul_of_pos_left hlt_pred hp.pos
  have hpN : p * N = p ^ 4 * padicH τ p ε k ^ (τ (padicDeg τ p k)) := by
    dsimp [N]; ring
  exact ⟨he3, hge, hpN ▸ hlt⟩

/-- Lemma 6.1(i): Minimal polynomial, degree, and uniform envelope bounds for `α_k^{(p)}(ε)`. -/
theorem lemma_6_1_i (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) (k : ℕ) :
    1 ≤ padicE τ p ε k ∧
    0 ≤ padicA τ p ε k ∧ padicA τ p ε k < (padicQ τ p ε k : ℤ) ∧
    (padicF τ p ε k).natDegree = padicDeg τ p k ∧
    IsPrimitiveMinimalPolyQp p (padicF τ p ε k) ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p]) ∧
    padicQLow τ p k ≤ padicQ τ p ε k ∧ padicQ τ p ε k ≤ padicQHigh τ p k ∧
    padicHLow τ p k ≤ padicQ τ p ε k ^ padicDeg τ p k ∧
    padicQ τ p ε k ^ padicDeg τ p k ≤ padicH τ p ε k ∧
    padicH τ p ε k ≤ 2 * padicU p (padicDeg τ p k) * (2 * padicQ τ p ε k) ^ padicDeg τ p k ∧
    2 * padicU p (padicDeg τ p k) * (2 * padicQ τ p ε k) ^ padicDeg τ p k ≤ padicHHigh τ p k := by
  have hp : p.Prime := Fact.out
  induction k with
  | zero =>
    have he1 : 1 ≤ padicE1 p := padicE1_pos p
    have hq_pos : (0 : ℤ) < (p ^ padicE1 p : ℤ) := by exact_mod_cast pow_pos hp.pos (padicE1 p)
    have h24 := lemma_2_4 p (d := 2) (k := padicK p 2) (v := padicV p 2) (e := padicE1 p) (a := 0)
      le_rfl (padicValNat_add_two_le_padicV p le_rfl) (padicK_spec p 2).2.2 he1 le_rfl hq_pos
    have hF0 : padicF τ p ε 0 = padicTranslatePoly 2 (padicU p 2) (p ^ padicE1 p) 0 :=
      padicF_eq_padicTranslatePoly τ p ε 0
    have hH0 : padicH τ p ε 0 = polyHeight (padicTranslatePoly 2 (padicU p 2) (p ^ padicE1 p) 0) :=
      padicH_eq_polyHeight_padicTranslatePoly τ p ε 0
    rw [hF0, hH0]
    refine ⟨he1, le_rfl, hq_pos, h24.2.1, ?_, le_rfl, le_rfl, le_rfl, h24.2.2.2.2.2.1,
      h24.2.2.2.2.2.2, le_rfl⟩
    have hα_coe : ((padicAlpha τ p ε 0 : ℤ_[p]) : ℚ_[p]) =
        ((0 : ℤ) : ℚ_[p]) + (p : ℚ_[p]) ^ padicE1 p * ((padicBinomRoot p 2 (padicK p 2) (padicV p 2) : ℤ_[p]) : ℚ_[p]) := by
      simp [padicAlpha, padicA, padicE, padicDeg, padicTree, padicTreeInit, padicEpoch, padicEpochInit, padicEta]
    rw [hα_coe]
    exact h24.2.2.2.2.1
  | succ k ih =>
    rcases ih with ⟨_, _, _, _, _, _, _, _, hQH, _, hHH⟩
    have hHpos : 1 ≤ padicH τ p ε k := by
      have hqpos : 1 ≤ padicQ τ p ε k := pow_pos hp.pos _
      exact le_trans (Nat.one_le_pow _ _ hqpos) hQH
    have he_bds := padicE_succ_bounds τ p ε k hHpos
    have he1 : 1 ≤ padicE τ p ε (k + 1) := by omega
    have hq_pos : (0 : ℤ) < (padicQ τ p ε (k + 1) : ℤ) := by
      exact_mod_cast pow_pos hp.pos (padicE τ p ε (k + 1))
    have ha0 : 0 ≤ padicA τ p ε (k + 1) :=
      Int.emod_nonneg _ (ne_of_gt hq_pos)
    have ha1 : padicA τ p ε (k + 1) < (padicQ τ p ε (k + 1) : ℤ) :=
      Int.emod_lt_of_pos _ hq_pos
    have hdk1 : 2 ≤ padicDeg τ p (k + 1) := (padicEpoch_deg_bounds τ p (k + 1)).1
    have h24 := lemma_2_4 p (d := padicDeg τ p (k + 1))
      (k := padicK p (padicDeg τ p (k + 1))) (v := padicV p (padicDeg τ p (k + 1)))
      (e := padicE τ p ε (k + 1)) (a := padicA τ p ε (k + 1))
      hdk1 (padicValNat_add_two_le_padicV p hdk1) (padicK_spec p _).2.2 he1 ha0 ha1
    have hqL : padicQLow τ p (k + 1) ≤ padicQ τ p ε (k + 1) := by
      have hHL : padicHLow τ p k ≤ padicH τ p ε k := le_trans ‹padicHLow τ p k ≤ _› hQH
      change p ^ 3 * padicHLow τ p k ^ τ (padicDeg τ p k) ≤ padicQ τ p ε (k + 1)
      exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hHL _)) he_bds.2.1
    have hqH : padicQ τ p ε (k + 1) ≤ padicQHigh τ p (k + 1) := by
      have hHH' : padicH τ p ε k ≤ padicHHigh τ p k := le_trans ‹padicH τ p ε k ≤ _› hHH
      change padicQ τ p ε (k + 1) ≤ p ^ 4 * padicHHigh τ p k ^ τ (padicDeg τ p k)
      exact le_trans (le_of_lt he_bds.2.2) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hHH' _))
    have hHL' : padicHLow τ p (k + 1) ≤ padicQ τ p ε (k + 1) ^ padicDeg τ p (k + 1) := by
      change padicQLow τ p (k + 1) ^ padicDeg τ p (k + 1) ≤ padicQ τ p ε (k + 1) ^ padicDeg τ p (k + 1)
      exact Nat.pow_le_pow_left hqL _
    have hHH' : 2 * padicU p (padicDeg τ p (k + 1)) * (2 * padicQ τ p ε (k + 1)) ^ padicDeg τ p (k + 1) ≤
        padicHHigh τ p (k + 1) := by
      change 2 * padicU p (padicDeg τ p (k + 1)) * (2 * padicQ τ p ε (k + 1)) ^ padicDeg τ p (k + 1) ≤
        2 * padicU p (padicDeg τ p (k + 1)) * (2 * padicQHigh τ p (k + 1)) ^ padicDeg τ p (k + 1)
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hqH) _)
    rw [padicF_eq_padicTranslatePoly, padicH_eq_polyHeight_padicTranslatePoly]
    refine ⟨he1, ha0, ha1, h24.2.1, ?_, hqL, hqH, hHL', h24.2.2.2.2.2.1, h24.2.2.2.2.2.2, hHH'⟩
    have hα_coe : ((padicAlpha τ p ε (k + 1) : ℤ_[p]) : ℚ_[p]) =
        (padicA τ p ε (k + 1) : ℚ_[p]) + (p : ℚ_[p]) ^ padicE τ p ε (k + 1) *
          ((padicBinomRoot p (padicDeg τ p (k + 1)) (padicK p (padicDeg τ p (k + 1)))
            (padicV p (padicDeg τ p (k + 1))) : ℤ_[p]) : ℚ_[p]) := by
      simp [padicAlpha, padicEta]
    rw [hα_coe]
    exact h24.2.2.2.2.1

/-- Lemma 6.1(ii): Growth of `e_k(ε)` and exact ultrametric step size `‖α_{k+1} - α_k‖`. -/
theorem lemma_6_1_ii (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) (k : ℕ) :
    padicE τ p ε k + 3 ≤ padicE τ p ε (k + 1) ∧
    ((p : ℝ)⁻¹) ^ (padicE τ p ε (k + 1) - 1) ≤
      ‖((padicAlpha τ p ε (k + 1) : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p])‖ ∧
    ‖((padicAlpha τ p ε (k + 1) : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p])‖ ≤
      ((p : ℝ)⁻¹) ^ (padicE τ p ε (k + 1) - 2) ∧
    ((p : ℝ)⁻¹) ^ (padicE τ p ε (k + 1) - 2) ≤
      (p : ℝ)⁻¹ * (padicH τ p ε k : ℝ) ^ (-(τ (padicDeg τ p k) : ℝ)) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr hp1)
  have h61 := lemma_6_1_i τ hτ p ε k
  have hHpos : 1 ≤ padicH τ p ε k := by
    have hqpos : 1 ≤ padicQ τ p ε k := pow_pos hp.pos _
    exact le_trans (Nat.one_le_pow _ _ hqpos) h61.2.2.2.2.2.2.2.2.1
  have he_bds := padicE_succ_bounds τ p ε k hHpos
  have hdk : 2 ≤ padicDeg τ p k := (padicEpoch_deg_bounds τ p k).1
  have hτk : 16 ≤ τ (padicDeg τ p k) := by
    have := hτ (padicDeg τ p k) hdk
    nlinarith
  -- Step 1: e_{k+1} ≥ e_k + 3
  have he_step : padicE τ p ε k + 3 ≤ padicE τ p ε (k + 1) := by
    have hpow_le : p ^ (padicE τ p ε k + 3) ≤ p ^ padicE τ p ε (k + 1) := by
      have h1 : p ^ padicE τ p ε k ≤ padicH τ p ε k := by
        calc p ^ padicE τ p ε k
            = padicQ τ p ε k ^ 1 := (pow_one _).symm
          _ ≤ padicQ τ p ε k ^ padicDeg τ p k := Nat.pow_le_pow_right (pow_pos hp.pos _) (by omega)
          _ ≤ padicH τ p ε k := h61.2.2.2.2.2.2.2.2.1
      have h2 : padicH τ p ε k ≤ padicH τ p ε k ^ τ (padicDeg τ p k) :=
        Nat.le_self_pow (by omega) _
      calc p ^ (padicE τ p ε k + 3)
          = p ^ 3 * p ^ padicE τ p ε k := by rw [pow_add, mul_comm]
        _ ≤ p ^ 3 * padicH τ p ε k ^ τ (padicDeg τ p k) := Nat.mul_le_mul_left _ (le_trans h1 h2)
        _ ≤ p ^ padicE τ p ε (k + 1) := he_bds.2.1
    by_contra hlt
    push Not at hlt
    have := Nat.pow_lt_pow_right hp.one_lt hlt
    omega
  -- Step 2: Ultrametric norm of α_{k+1} - α_k
  set e1 := padicE τ p ε (k + 1)
  have he1_ge3 : 3 ≤ e1 := he_bds.1
  set b : ℤ := if ε k then 1 else 0
  set mainTerm : ℚ_[p] := ((1 + b : ℤ) : ℚ_[p]) * (p : ℚ_[p]) ^ (e1 - 2)
  set approx := padicBinomApprox p (padicDeg τ p k) (padicK p (padicDeg τ p k))
    (padicV p (padicDeg τ p k)) e1
  set raw : ℤ := padicA τ p ε k + ((p ^ padicE τ p ε k : ℕ) : ℤ) * approx +
    (1 + b) * ((p ^ (e1 - 2) : ℕ) : ℤ)
  have hα_k : ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p]) =
      (padicA τ p ε k : ℚ_[p]) + (p : ℚ_[p]) ^ padicE τ p ε k *
        ((padicEta p (padicDeg τ p k) : ℤ_[p]) : ℚ_[p]) := by
    cases k with
    | zero => simp [padicAlpha, padicA, padicE, padicDeg, padicTree, padicTreeInit, padicEpoch, padicEpochInit]
    | succ m => simp [padicAlpha, padicA, padicE, padicTree, padicTreeStep]
  have hα_k1 : ((padicAlpha τ p ε (k + 1) : ℤ_[p]) : ℚ_[p]) =
      (padicA τ p ε (k + 1) : ℚ_[p]) + (p : ℚ_[p]) ^ e1 *
        ((padicEta p (padicDeg τ p (k + 1)) : ℤ_[p]) : ℚ_[p]) := by
    simp [padicAlpha, padicA, padicTree, padicTreeStep, e1, padicE]
  have ha1_eq : padicA τ p ε (k + 1) = raw % ((p ^ e1 : ℕ) : ℤ) := rfl
  have hmod_err : ‖(padicA τ p ε (k + 1) : ℚ_[p]) - (raw : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ e1 := by
    have hdvd : ((p ^ e1 : ℕ) : ℤ) ∣ padicA τ p ε (k + 1) - raw := by
      rw [ha1_eq]
      exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod])
    rcases hdvd with ⟨c, hc⟩
    have hcast : (padicA τ p ε (k + 1) : ℚ_[p]) - (raw : ℚ_[p]) =
        (p : ℚ_[p]) ^ e1 * (c : ℚ_[p]) := by
      have := congrArg (fun z : ℤ => (z : ℚ_[p])) hc
      simpa using this
    rw [hcast, norm_mul, norm_pow, Padic.norm_p]
    calc ((p : ℝ)⁻¹) ^ e1 * ‖(c : ℚ_[p])‖
        ≤ ((p : ℝ)⁻¹) ^ e1 * 1 := by gcongr; exact Padic.norm_int_le_one c
      _ = ((p : ℝ)⁻¹) ^ e1 := mul_one _
  have happrox_err : ‖((p : ℚ_[p]) ^ padicE τ p ε k) * ((approx : ℚ_[p]) -
      ((padicEta p (padicDeg τ p k) : ℤ_[p]) : ℚ_[p]))‖ ≤ ((p : ℝ)⁻¹) ^ e1 := by
    rw [norm_mul, norm_pow, Padic.norm_p, norm_sub_rev]
    have hspec := padicBinomApprox_spec p (d := padicDeg τ p k) (k := padicK p (padicDeg τ p k))
      (v := padicV p (padicDeg τ p k)) (by omega) (padicValNat_add_two_le_padicV p hdk) e1
    have hpow_le1 : ((p : ℝ)⁻¹) ^ padicE τ p ε k ≤ 1 := pow_le_one₀ (by positivity) hinv_lt1.le
    exact le_trans (mul_le_mul_of_nonneg_left (le_of_lt hspec) (by positivity))
      (by nlinarith [pow_nonneg (inv_nonneg.mpr hp_pos.le) e1])
  have htail_err : ‖(p : ℚ_[p]) ^ e1 * ((padicEta p (padicDeg τ p (k + 1)) : ℤ_[p]) : ℚ_[p])‖ ≤
      ((p : ℝ)⁻¹) ^ e1 := by
    rw [norm_mul, norm_pow, Padic.norm_p]
    calc ((p : ℝ)⁻¹) ^ e1 * ‖((padicEta p (padicDeg τ p (k + 1)) : ℤ_[p]) : ℚ_[p])‖
        ≤ ((p : ℝ)⁻¹) ^ e1 * 1 := by gcongr; exact PadicInt.norm_le_one _
      _ = ((p : ℝ)⁻¹) ^ e1 := mul_one _
  set err : ℚ_[p] := ((padicA τ p ε (k + 1) : ℚ_[p]) - (raw : ℚ_[p])) +
    ((p : ℚ_[p]) ^ padicE τ p ε k * ((approx : ℚ_[p]) - ((padicEta p (padicDeg τ p k) : ℤ_[p]) : ℚ_[p]))) +
    ((p : ℚ_[p]) ^ e1 * ((padicEta p (padicDeg τ p (k + 1)) : ℤ_[p]) : ℚ_[p]))
  have hdiff_eq : ((padicAlpha τ p ε (k + 1) : ℤ_[p]) : ℚ_[p]) -
      ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p]) = mainTerm + err := by
    rw [hα_k1, hα_k]
    dsimp only [mainTerm, err, raw]
    push_cast
    ring
  have herr_le : ‖err‖ ≤ ((p : ℝ)⁻¹) ^ e1 := by
    dsimp only [err]
    exact le_trans (Padic.nonarchimedean _ _)
      (max_le (le_trans (Padic.nonarchimedean _ _) (max_le hmod_err happrox_err)) htail_err)
  have hmain_ge : ((p : ℝ)⁻¹) ^ (e1 - 1) ≤ ‖mainTerm‖ := by
    dsimp only [mainTerm, b]
    rw [norm_mul, norm_pow, Padic.norm_p]
    cases ε k
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Int.cast_one, norm_one, one_mul]
      exact pow_le_pow_of_le_one (by positivity) hinv_lt1.le (by omega)
    · simp only [↓reduceIte]
      have h2ge : (p : ℝ)⁻¹ ≤ ‖((1 + 1 : ℤ) : ℚ_[p])‖ := by
        have h2eq : ((1 + 1 : ℤ) : ℚ_[p]) = (2 : ℚ_[p]) := by norm_num
        rw [h2eq]
        by_cases hp2 : p = 2
        · subst hp2; simpa using (Padic.norm_p (p := 2)).ge
        · have hndvd : ¬ p ∣ 2 := by
            intro h
            have hle := Nat.le_of_dvd (by norm_num) h
            have := hp.two_le
            omega
          have hnorm2 : ‖(2 : ℚ_[p])‖ = 1 := by
            have h2ne : ((2 : ℕ) : ℚ_[p]) ≠ 0 := by norm_num
            have h := Padic.norm_eq_zpow_neg_valuation h2ne
            simp only [Padic.valuation_natCast, padicValNat.eq_zero_of_not_dvd hndvd] at h
            simpa using h
          rw [hnorm2]
          exact hinv_lt1.le
      have hpow_eq : ((p : ℝ)⁻¹) ^ (e1 - 1) = (p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ (e1 - 2) := by
        rw [← pow_succ']
        congr 1; omega
      rw [hpow_eq]
      exact mul_le_mul_of_nonneg_right h2ge (by positivity)
  have hmain_le : ‖mainTerm‖ ≤ ((p : ℝ)⁻¹) ^ (e1 - 2) := by
    dsimp only [mainTerm]
    rw [norm_mul, norm_pow, Padic.norm_p]
    calc ‖((1 + b : ℤ) : ℚ_[p])‖ * ((p : ℝ)⁻¹) ^ (e1 - 2)
        ≤ 1 * ((p : ℝ)⁻¹) ^ (e1 - 2) := by gcongr; exact Padic.norm_int_le_one _
      _ = ((p : ℝ)⁻¹) ^ (e1 - 2) := one_mul _
  have herr_lt_main : ‖err‖ < ‖mainTerm‖ := by
    have hlt : ((p : ℝ)⁻¹) ^ e1 < ((p : ℝ)⁻¹) ^ (e1 - 1) := by
      have heq : e1 = (e1 - 1) + 1 := by omega
      conv_lhs => rw [heq, pow_succ]
      have hpos : 0 < ((p : ℝ)⁻¹) ^ (e1 - 1) := by positivity
      nlinarith
    exact lt_of_le_of_lt herr_le (lt_of_lt_of_le hlt hmain_ge)
  have hnorm_eq : ‖((padicAlpha τ p ε (k + 1) : ℤ_[p]) : ℚ_[p]) -
      ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p])‖ = ‖mainTerm‖ := by
    rw [hdiff_eq, padic_norm_add_eq_of_lt herr_lt_main]
  -- Step 3: Upper bound p^{-(e1 - 2)} ≤ p^{-1} * H_k^{-τ(d_k)}
  have hupper : ((p : ℝ)⁻¹) ^ (e1 - 2) ≤ (p : ℝ)⁻¹ * (padicH τ p ε k : ℝ) ^ (-(τ (padicDeg τ p k) : ℝ)) := by
    have hHposR : (0 : ℝ) < (padicH τ p ε k : ℝ) := by exact_mod_cast hHpos
    have hmul_ge : (p : ℝ) * (padicH τ p ε k : ℝ) ^ (τ (padicDeg τ p k)) ≤ (p : ℝ) ^ (e1 - 2) := by
      have hnat : p ^ 3 * padicH τ p ε k ^ (τ (padicDeg τ p k)) ≤ p ^ e1 := he_bds.2.1
      have hR : (p : ℝ) ^ 3 * (padicH τ p ε k : ℝ) ^ (τ (padicDeg τ p k)) ≤ (p : ℝ) ^ e1 := by
        exact_mod_cast hnat
      have heq : (p : ℝ) ^ e1 = (p : ℝ) ^ 2 * (p : ℝ) ^ (e1 - 2) := by
        rw [← pow_add]; congr 1; omega
      rw [heq] at hR
      have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
      have h3eq : (p : ℝ) ^ 3 = (p : ℝ) ^ 2 * (p : ℝ) := by ring
      rw [h3eq, mul_assoc] at hR
      exact le_of_mul_le_mul_left hR hp2_pos
    rw [inv_pow, Real.rpow_neg hHposR.le, Real.rpow_natCast, ← mul_inv]
    exact inv_anti₀ (by positivity) hmul_ge
  exact ⟨he_step, hnorm_eq ▸ hmain_ge, hnorm_eq ▸ hmain_le, hupper⟩

lemma padicE_ge_three_mul (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) (k : ℕ) :
    3 * k + 1 ≤ padicE τ p ε k := by
  induction k with
  | zero => exact padicE1_pos p
  | succ k ih =>
    have := (lemma_6_1_ii τ hτ p ε k).1
    omega

lemma padicAlpha_cauchy (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) :
    CauchySeq (padicAlpha τ p ε) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr hp1)
  refine cauchySeq_of_le_geometric ((p : ℝ)⁻¹) 1 hinv_lt1 fun k => ?_
  rw [dist_eq_norm, norm_sub_rev, PadicInt.norm_def, PadicInt.coe_sub, one_mul]
  have h1 := (lemma_6_1_ii τ hτ p ε k).2.2.1
  have he := padicE_ge_three_mul τ hτ p ε (k + 1)
  exact le_trans h1 (pow_le_pow_of_le_one (by positivity) hinv_lt1.le (by omega))

/-- The p-adic Cantor map `Φ_p : {0, 1}^ℕ → ℤ_p` from Lemma 6.1(iii). -/
noncomputable def padicPhi (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) : ℤ_[p] :=
  (cauchySeq_tendsto_of_complete (padicAlpha_cauchy τ hτ p ε)).choose

lemma padicPhi_tendsto (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) :
    Filter.Tendsto (padicAlpha τ p ε) Filter.atTop (nhds (padicPhi τ hτ p ε)) :=
  (cauchySeq_tendsto_of_complete (padicAlpha_cauchy τ hτ p ε)).choose_spec

/-- Helper: ultrametric norm of a telescoping difference `α_m - α_k` equals `‖α_{k+1} - α_k‖` for `m > k`. -/
lemma padicAlpha_sub_norm_eq (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) {k m : ℕ} (hkm : k < m) :
    ‖((padicAlpha τ p ε m : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p])‖ =
      ‖((padicAlpha τ p ε (k + 1) : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p])‖ := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr hp1)
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    have he_lt : padicE τ p ε (k + 1) - 1 < padicE τ p ε (m + 1) - 2 := by
      have hm_ge : padicE τ p ε (k + 1) ≤ padicE τ p ε m := by
        clear ih
        induction m, hkm using Nat.le_induction with
        | base => exact le_rfl
        | succ r _ ihr => exact le_trans ihr (by have := (lemma_6_1_ii τ hτ p ε r).1; omega)
      have hstep := (lemma_6_1_ii τ hτ p ε m).1
      omega
    have hlt_step : ‖((padicAlpha τ p ε (m + 1) : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε m : ℤ_[p]) : ℚ_[p])‖ <
        ‖((padicAlpha τ p ε m : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p])‖ := by
      rw [ih]
      have hhi := (lemma_6_1_ii τ hτ p ε m).2.2.1
      have hlo := (lemma_6_1_ii τ hτ p ε k).2.1
      have hpow : ((p : ℝ)⁻¹) ^ (padicE τ p ε (m + 1) - 2) < ((p : ℝ)⁻¹) ^ (padicE τ p ε (k + 1) - 1) :=
        pow_lt_pow_right_of_lt_one₀ (by positivity) hinv_lt1 he_lt
      exact lt_of_le_of_lt hhi (lt_of_lt_of_le hpow hlo)
    have hsplit : ((padicAlpha τ p ε (m + 1) : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p]) =
        (((padicAlpha τ p ε m : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p])) +
        (((padicAlpha τ p ε (m + 1) : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε m : ℤ_[p]) : ℚ_[p])) := by
      ring
    rw [hsplit, padic_norm_add_eq_of_lt hlt_step, ih]

/-- Lemma 6.1(iii): Exact ultrametric distance from `Φ_p(ε)` to `α_k^{(p)}(ε)`. -/
theorem lemma_6_1_iii (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) (k : ℕ) :
    0 < ‖((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p])‖ ∧
    ‖((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p])‖ =
      ‖((padicAlpha τ p ε (k + 1) : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p])‖ ∧
    ‖((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p])‖ ≤
      (p : ℝ)⁻¹ * (padicH τ p ε k : ℝ) ^ (-(τ (padicDeg τ p k) : ℝ)) := by
  have hp : p.Prime := Fact.out
  have hlim_coe : Filter.Tendsto (fun m => ((padicAlpha τ p ε m : ℤ_[p]) : ℚ_[p])) Filter.atTop
      (nhds ((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p])) :=
    (continuous_subtype_val.tendsto _).comp (padicPhi_tendsto τ hτ p ε)
  have hlim_norm : Filter.Tendsto
      (fun m => ‖((padicAlpha τ p ε m : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p])‖)
      Filter.atTop
      (nhds ‖((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p])‖) :=
    (hlim_coe.sub tendsto_const_nhds).norm
  have hev : ∀ᶠ m in Filter.atTop,
      ‖((padicAlpha τ p ε m : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p])‖ =
        ‖((padicAlpha τ p ε (k + 1) : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p])‖ := by
    filter_upwards [Filter.eventually_gt_atTop k] with m hm
    exact padicAlpha_sub_norm_eq τ hτ p ε hm
  have heq : ‖((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p])‖ =
      ‖((padicAlpha τ p ε (k + 1) : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p])‖ :=
    tendsto_nhds_unique hlim_norm (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  have hstep := lemma_6_1_ii τ hτ p ε k
  have hpos : 0 < ‖((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p])‖ := by
    rw [heq]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    exact lt_of_lt_of_le (by positivity) hstep.2.1
  exact ⟨hpos, heq, heq ▸ le_trans hstep.2.2.1 hstep.2.2.2⟩

/-- Lemma 6.1(iv) (Cantor separation): if `ε, ε'` agree on `0, ..., k - 1` and `ε k = false`,
`ε' k = true`, then `‖Φ_p(ε') - Φ_p(ε)‖ = p^{-(e_{k+1}(ε) - 2)}`. -/
theorem lemma_6_1_iv_sep (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] {ε ε' : ℕ → Bool} {k : ℕ}
    (hagree : ∀ j < k, ε j = ε' j) (h0 : ε k = false) (h1 : ε' k = true) :
    ‖((padicPhi τ hτ p ε' : ℤ_[p]) : ℚ_[p]) - ((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p])‖ =
      ((p : ℝ)⁻¹) ^ (padicE τ p ε (k + 1) - 2) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr hp1)
  have htree : padicTree τ p ε k = padicTree τ p ε' k := padicTree_congr τ p hagree
  have he_eq : padicE τ p ε' (k + 1) = padicE τ p ε (k + 1) := by
    simp only [padicE, padicTree, padicTreeStep, htree]
  set E := padicE τ p ε (k + 1)
  have hHpos : 1 ≤ padicH τ p ε k := by
    have h61 := lemma_6_1_i τ hτ p ε k
    exact le_trans (Nat.one_le_pow _ _ (pow_pos hp.pos _)) h61.2.2.2.2.2.2.2.2.1
  have hE3 : 3 ≤ E := (padicE_succ_bounds τ p ε k hHpos).1
  -- Show ‖α_{k+1}(ε') - α_{k+1}(ε)‖ = p^{-(E - 2)}
  have hα_sep : ‖((padicAlpha τ p ε' (k + 1) : ℤ_[p]) : ℚ_[p]) -
      ((padicAlpha τ p ε (k + 1) : ℤ_[p]) : ℚ_[p])‖ = ((p : ℝ)⁻¹) ^ (E - 2) := by
    have hα1 : ((padicAlpha τ p ε (k + 1) : ℤ_[p]) : ℚ_[p]) =
        (padicA τ p ε (k + 1) : ℚ_[p]) + (p : ℚ_[p]) ^ E *
          ((padicEta p (padicDeg τ p (k + 1)) : ℤ_[p]) : ℚ_[p]) := by
      simp [padicAlpha, padicA, padicTree, padicTreeStep, E, padicE]
    have hα2 : ((padicAlpha τ p ε' (k + 1) : ℤ_[p]) : ℚ_[p]) =
        (padicA τ p ε' (k + 1) : ℚ_[p]) + (p : ℚ_[p]) ^ E *
          ((padicEta p (padicDeg τ p (k + 1)) : ℤ_[p]) : ℚ_[p]) := by
      rw [← he_eq]
      simp [padicAlpha, padicA, padicTree, padicTreeStep, padicE]
    rw [hα2, hα1, add_sub_add_right_eq_sub]
    -- a_{k+1}(ε') - a_{k+1}(ε) ≡ p^{E - 2} (mod p^E)
    set approx := padicBinomApprox p (padicDeg τ p k) (padicK p (padicDeg τ p k))
      (padicV p (padicDeg τ p k)) E
    set raw0 : ℤ := padicA τ p ε k + ((p ^ padicE τ p ε k : ℕ) : ℤ) * approx +
      (1 + (0 : ℤ)) * ((p ^ (E - 2) : ℕ) : ℤ)
    set raw1 : ℤ := padicA τ p ε k + ((p ^ padicE τ p ε k : ℕ) : ℤ) * approx +
      (1 + (1 : ℤ)) * ((p ^ (E - 2) : ℕ) : ℤ)
    have ha0_eq : padicA τ p ε (k + 1) = raw0 % ((p ^ E : ℕ) : ℤ) := by
      simp [padicA, padicTree, padicTreeStep, h0, raw0, approx, E, padicE]
    have ha1_eq : padicA τ p ε' (k + 1) = raw1 % ((p ^ E : ℕ) : ℤ) := by
      simp only [padicA, padicTree, padicTreeStep, h1, ↓reduceIte, ← htree]
      rfl
    have hdvd : ((p ^ E : ℕ) : ℤ) ∣
        (padicA τ p ε' (k + 1) - padicA τ p ε (k + 1)) - ((p ^ (E - 2) : ℕ) : ℤ) := by
      rw [ha1_eq, ha0_eq]
      have hraw_diff : raw1 - raw0 = ((p ^ (E - 2) : ℕ) : ℤ) := by dsimp [raw0, raw1]; ring
      rw [← hraw_diff]
      have h1 : ((p ^ E : ℕ) : ℤ) ∣ raw1 % ((p ^ E : ℕ) : ℤ) - raw1 :=
        Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod])
      have h2 : ((p ^ E : ℕ) : ℤ) ∣ raw0 % ((p ^ E : ℕ) : ℤ) - raw0 :=
        Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod])
      have hsub := dvd_sub h1 h2
      convert hsub using 1; ring
    rcases hdvd with ⟨c, hc⟩
    have hsplit : (padicA τ p ε' (k + 1) : ℚ_[p]) - (padicA τ p ε (k + 1) : ℚ_[p]) =
        (p : ℚ_[p]) ^ (E - 2) + (p : ℚ_[p]) ^ E * (c : ℚ_[p]) := by
      have hcast := congrArg (fun z : ℤ => (z : ℚ_[p])) hc
      push_cast at hcast
      linear_combination hcast
    rw [hsplit]
    have hmain : ‖(p : ℚ_[p]) ^ (E - 2)‖ = ((p : ℝ)⁻¹) ^ (E - 2) := by
      rw [norm_pow, Padic.norm_p]
    have herr : ‖(p : ℚ_[p]) ^ E * (c : ℚ_[p])‖ < ‖(p : ℚ_[p]) ^ (E - 2)‖ := by
      rw [hmain, norm_mul, norm_pow, Padic.norm_p]
      calc ((p : ℝ)⁻¹) ^ E * ‖(c : ℚ_[p])‖
          ≤ ((p : ℝ)⁻¹) ^ E * 1 := by gcongr; exact Padic.norm_int_le_one c
        _ = ((p : ℝ)⁻¹) ^ E := mul_one _
        _ < ((p : ℝ)⁻¹) ^ (E - 2) :=
          pow_lt_pow_right_of_lt_one₀ (by positivity) hinv_lt1 (by omega)
    rw [padic_norm_add_eq_of_lt herr, hmain]
  -- Now compare Φ_p(ε') - Φ_p(ε) with α_{k+1}(ε') - α_{k+1}(ε)
  have htail1 : ‖((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) -
      ((padicAlpha τ p ε (k + 1) : ℤ_[p]) : ℚ_[p])‖ < ((p : ℝ)⁻¹) ^ (E - 2) := by
    rw [(lemma_6_1_iii τ hτ p ε (k + 1)).2.1]
    have hhi := (lemma_6_1_ii τ hτ p ε (k + 1)).2.2.1
    have hstep := (lemma_6_1_ii τ hτ p ε (k + 1)).1
    exact lt_of_le_of_lt hhi (pow_lt_pow_right_of_lt_one₀ (by positivity) hinv_lt1 (by omega))
  have htail2 : ‖((padicPhi τ hτ p ε' : ℤ_[p]) : ℚ_[p]) -
      ((padicAlpha τ p ε' (k + 1) : ℤ_[p]) : ℚ_[p])‖ < ((p : ℝ)⁻¹) ^ (E - 2) := by
    rw [(lemma_6_1_iii τ hτ p ε' (k + 1)).2.1]
    have hhi := (lemma_6_1_ii τ hτ p ε' (k + 1)).2.2.1
    have hstep := (lemma_6_1_ii τ hτ p ε' (k + 1)).1
    rw [he_eq] at hstep
    exact lt_of_le_of_lt hhi (pow_lt_pow_right_of_lt_one₀ (by positivity) hinv_lt1 (by omega))
  have hsplit : ((padicPhi τ hτ p ε' : ℤ_[p]) : ℚ_[p]) - ((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) =
      (((padicAlpha τ p ε' (k + 1) : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε (k + 1) : ℤ_[p]) : ℚ_[p])) +
      ((((padicPhi τ hτ p ε' : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε' (k + 1) : ℤ_[p]) : ℚ_[p])) -
       (((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε (k + 1) : ℤ_[p]) : ℚ_[p]))) := by
    ring
  have herr_lt : ‖(((padicPhi τ hτ p ε' : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε' (k + 1) : ℤ_[p]) : ℚ_[p])) -
       (((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε (k + 1) : ℤ_[p]) : ℚ_[p]))‖ <
      ‖((padicAlpha τ p ε' (k + 1) : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε (k + 1) : ℤ_[p]) : ℚ_[p])‖ := by
    rw [hα_sep, sub_eq_add_neg]
    exact lt_of_le_of_lt (Padic.nonarchimedean _ _) (by rw [norm_neg]; exact max_lt htail2 htail1)
  rw [hsplit, padic_norm_add_eq_of_lt herr_lt, hα_sep]

/-- Lemma 6.1(iv): `Φ_p : {0, 1}^ℕ → ℤ_p` is injective. -/
theorem padicPhi_injective (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] : Function.Injective (padicPhi τ hτ p) := by
  intro ε ε' hΦ
  by_contra hne
  have hex : ∃ k, ε k ≠ ε' k := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  let k := Nat.find hex
  have hk_ne : ε k ≠ ε' k := Nat.find_spec hex
  have hagree : ∀ j < k, ε j = ε' j := by
    intro j hj
    by_contra hjne
    exact Nat.find_min hex hj hjne
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  cases hε : ε k <;> cases hε' : ε' k
  · exact hk_ne (hε.trans hε'.symm)
  · have hsep := lemma_6_1_iv_sep τ hτ p hagree hε hε'
    rw [hΦ, sub_self, norm_zero] at hsep
    have : (0 : ℝ) < ((p : ℝ)⁻¹) ^ (padicE τ p ε (k + 1) - 2) := by positivity
    linarith
  · have hsep := lemma_6_1_iv_sep τ hτ p (fun j hj => (hagree j hj).symm) hε' hε
    rw [hΦ, sub_self, norm_zero] at hsep
    have : (0 : ℝ) < ((p : ℝ)⁻¹) ^ (padicE τ p ε' (k + 1) - 2) := by positivity
    linarith
  · exact hk_ne (hε.trans hε'.symm)

/-- Lemma 6.1(iv): `Φ_p : {0, 1}^ℕ → ℤ_p` is continuous. -/
theorem padicPhi_continuous (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] : Continuous (padicPhi τ hτ p) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr hp1)
  rw [continuous_iff_continuousAt]
  intro ε
  rw [Metric.continuousAt_iff']
  intro δ hδ
  have htend : Filter.Tendsto (fun K : ℕ => ((p : ℝ)⁻¹) ^ K) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt1
  rcases (Metric.tendsto_atTop.mp htend δ hδ) with ⟨K, hK⟩
  have hKlt : ((p : ℝ)⁻¹) ^ K < δ := by
    have := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  let U : Set (ℕ → Bool) := Set.pi (Finset.range K : Set ℕ) (fun j => {ε j})
  have hU_open : IsOpen U := isOpen_set_pi (Finset.finite_toSet _) fun j _ => isOpen_discrete _
  have hεU : ε ∈ U := fun j _ => rfl
  refine Filter.mem_of_superset (hU_open.mem_nhds hεU) ?_
  intro ε' hε'
  have hagree : ∀ j < K, ε' j = ε j := fun j hj => hε' j (Finset.mem_coe.mpr (Finset.mem_range.mpr hj))
  have htree_eq : padicTree τ p ε' K = padicTree τ p ε K := padicTree_congr τ p hagree
  have hα_eq : padicAlpha τ p ε' K = padicAlpha τ p ε K := by
    simp only [padicAlpha, padicA, padicE, htree_eq]
  change dist (padicPhi τ hτ p ε') (padicPhi τ hτ p ε) < δ
  rw [dist_eq_norm, PadicInt.norm_def, PadicInt.coe_sub]
  have hsplit : ((padicPhi τ hτ p ε' : ℤ_[p]) : ℚ_[p]) - ((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) =
      (((padicPhi τ hτ p ε' : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε' K : ℤ_[p]) : ℚ_[p])) -
      (((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε K : ℤ_[p]) : ℚ_[p])) := by
    rw [hα_eq]; ring
  rw [hsplit, sub_eq_add_neg]
  have hbd1 : ‖((padicPhi τ hτ p ε' : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε' K : ℤ_[p]) : ℚ_[p])‖ ≤
      ((p : ℝ)⁻¹) ^ K := by
    rw [(lemma_6_1_iii τ hτ p ε' K).2.1]
    have hhi := (lemma_6_1_ii τ hτ p ε' K).2.2.1
    have he := padicE_ge_three_mul τ hτ p ε' (K + 1)
    exact le_trans hhi (pow_le_pow_of_le_one (by positivity) hinv_lt1.le (by omega))
  have hbd2 : ‖((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε K : ℤ_[p]) : ℚ_[p])‖ ≤
      ((p : ℝ)⁻¹) ^ K := by
    rw [(lemma_6_1_iii τ hτ p ε K).2.1]
    have hhi := (lemma_6_1_ii τ hτ p ε K).2.2.1
    have he := padicE_ge_three_mul τ hτ p ε (K + 1)
    exact le_trans hhi (pow_le_pow_of_le_one (by positivity) hinv_lt1.le (by omega))
  exact lt_of_le_of_lt (Padic.nonarchimedean _ _) (by rw [norm_neg]; exact max_lt (lt_of_le_of_lt hbd1 hKlt) (lt_of_le_of_lt hbd2 hKlt))

/-- Lemma 6.2(iv) (explicit integer approximants): `b_M(ε) := a_M(ε)` satisfies
`‖Φ_p(ε) - b_M(ε)‖ < p^{-M}` for every `M ≥ 1`. -/
theorem lemma_6_2_iv_approx (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) (M : ℕ) (_hM : 1 ≤ M) :
    ‖((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) - (padicA τ p ε M : ℚ_[p])‖ < ((p : ℝ)⁻¹) ^ M := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr hp1)
  have heM : 3 * M + 1 ≤ padicE τ p ε M := padicE_ge_three_mul τ hτ p ε M
  have hαM : ((padicAlpha τ p ε M : ℤ_[p]) : ℚ_[p]) - (padicA τ p ε M : ℚ_[p]) =
      (p : ℚ_[p]) ^ padicE τ p ε M * ((padicEta p (padicDeg τ p M) : ℤ_[p]) : ℚ_[p]) := by
    cases M with
    | zero => omega
    | succ m => simp [padicAlpha, padicA, padicE, padicTree, padicTreeStep]
  have hsplit : ((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) - (padicA τ p ε M : ℚ_[p]) =
      (((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε M : ℤ_[p]) : ℚ_[p])) +
      (((padicAlpha τ p ε M : ℤ_[p]) : ℚ_[p]) - (padicA τ p ε M : ℚ_[p])) := by
    ring
  rw [hsplit]
  have h1 : ‖((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε M : ℤ_[p]) : ℚ_[p])‖ <
      ((p : ℝ)⁻¹) ^ M := by
    rw [(lemma_6_1_iii τ hτ p ε M).2.1]
    have hhi := (lemma_6_1_ii τ hτ p ε M).2.2.1
    have he := padicE_ge_three_mul τ hτ p ε (M + 1)
    exact lt_of_le_of_lt hhi (pow_lt_pow_right_of_lt_one₀ (by positivity) hinv_lt1 (by omega))
  have h2 : ‖((padicAlpha τ p ε M : ℤ_[p]) : ℚ_[p]) - (padicA τ p ε M : ℚ_[p])‖ <
      ((p : ℝ)⁻¹) ^ M := by
    rw [hαM, norm_mul, norm_pow, Padic.norm_p]
    calc ((p : ℝ)⁻¹) ^ padicE τ p ε M * ‖((padicEta p (padicDeg τ p M) : ℤ_[p]) : ℚ_[p])‖
        ≤ ((p : ℝ)⁻¹) ^ padicE τ p ε M * 1 := by gcongr; exact PadicInt.norm_le_one _
      _ = ((p : ℝ)⁻¹) ^ padicE τ p ε M := mul_one _
      _ < ((p : ℝ)⁻¹) ^ M := pow_lt_pow_right_of_lt_one₀ (by positivity) hinv_lt1 (by omega)
  exact lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt h1 h2)

/-! ## Part 4: Height Cutoffs and Bounded-Gap Transfer (Subsection 6.3: Lemma 6.3 & Prop. 6.4) -/

/-- The p-adic height cutoff `B_k^{(p)}(n)` from (6.16). -/
noncomputable def padicB (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
    (ε : ℕ → Bool) (k n : ℕ) : ℝ :=
  ((1 / 2 : ℝ) * c2Padic p n (padicDeg τ p k) *
    (padicQ τ p ε k : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
    (padicH τ p ε k : ℝ) ^ (τ (padicDeg τ p k) : ℝ)) ^ (1 / ((n : ℝ) + 3 / 2))

private lemma linear_add_pow_coeff {R : Type*} [CommRing R] (a q : R) (j m : ℕ) :
    ((Polynomial.C a + Polynomial.C q * Polynomial.X) ^ j).coeff m =
      if m ≤ j then (j.choose m : R) * a ^ (j - m) * q ^ m else 0 := by
  have hexp : (Polynomial.C a + Polynomial.C q * Polynomial.X) ^ j =
      ∑ i ∈ Finset.range (j + 1),
        Polynomial.C ((j.choose i : R) * a ^ (j - i) * q ^ i) * Polynomial.X ^ i := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← map_pow, ← map_pow]
    simp only [map_mul, map_natCast]
    ring
  rw [hexp, Polynomial.finsetSum_coeff]
  by_cases hm : m ≤ j
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_single m]
    · rw [Polynomial.coeff_C_mul_X_pow]; simp
    · intro i _ him
      rw [Polynomial.coeff_C_mul_X_pow]
      simp [Ne.symm him]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot
  · simp only [hm, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    have him : m ≠ i := by
      intro heq; subst heq
      exact hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    rw [Polynomial.coeff_C_mul_X_pow]
    simp [him]

private lemma comp_affine_ne_zero {P : Polynomial ℤ} (hP : P ≠ 0) (a : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    P.comp (Polynomial.C a + Polynomial.C (q : ℤ) * Polynomial.X) ≠ 0 := by
  intro h0
  apply hP
  have hmap : (P.comp (Polynomial.C a + Polynomial.C (q : ℤ) * Polynomial.X)).map (Int.castRingHom ℚ) = 0 := by
    rw [h0, Polynomial.map_zero]
  rw [Polynomial.map_comp] at hmap
  have hlin : (Polynomial.C a + Polynomial.C (q : ℤ) * Polynomial.X).map (Int.castRingHom ℚ) =
      Polynomial.C (a : ℚ) + Polynomial.C (q : ℚ) * Polynomial.X := by
    simp
  rw [hlin] at hmap
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcomp := congrArg (fun R : Polynomial ℚ => R.comp (Polynomial.C (q : ℚ)⁻¹ * (Polynomial.X - Polynomial.C (a : ℚ)))) hmap
  rw [Polynomial.zero_comp, Polynomial.comp_assoc] at hcomp
  have hid : (Polynomial.C (a : ℚ) + Polynomial.C (q : ℚ) * Polynomial.X).comp
      (Polynomial.C (q : ℚ)⁻¹ * (Polynomial.X - Polynomial.C (a : ℚ))) = Polynomial.X := by
    rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.C_comp, Polynomial.X_comp,
      ← mul_assoc, ← map_mul, mul_inv_cancel₀ hq0, map_one, one_mul, add_sub_cancel]
  rw [hid, Polynomial.comp_X] at hcomp
  ext j
  have hc := congrArg (fun R : Polynomial ℚ => R.coeff j) hcomp
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at hc
  exact Int.cast_eq_zero.mp hc

private lemma polyHeight_comp_affine_le (P : Polynomial ℤ) {n q : ℕ} {a : ℤ}
    (hdeg : P.natDegree ≤ n) (hq : 1 ≤ q) (ha0 : 0 ≤ a) (ha1 : a < (q : ℤ)) :
    polyHeight (P.comp (Polynomial.C a + Polynomial.C (q : ℤ) * Polynomial.X)) ≤
      2 ^ (n + 1) * polyHeight P * q ^ n := by
  rw [polyHeight_le_iff]
  intro m
  set L : Polynomial ℤ := Polynomial.C a + Polynomial.C (q : ℤ) * Polynomial.X
  have hcomp_eq : P.comp L = ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff j) * L ^ j := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    have hsum_comp : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℤ),
        (∑ j ∈ s, f j).comp L = ∑ j ∈ s, (f j).comp L := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x t hxt ih => rw [Finset.sum_insert hxt, Polynomial.add_comp, ih, Finset.sum_insert hxt]
    rw [hsum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp]
  rw [hcomp_eq, Polynomial.finsetSum_coeff]
  have ha_le : a.natAbs ≤ q := by omega
  have htri : (∑ j ∈ Finset.range (P.natDegree + 1), (Polynomial.C (P.coeff j) * L ^ j).coeff m).natAbs ≤
      ∑ j ∈ Finset.range (P.natDegree + 1), ((Polynomial.C (P.coeff j) * L ^ j).coeff m).natAbs := by
    induction Finset.range (P.natDegree + 1) using Finset.induction_on with
    | empty => simp
    | @insert x s hxs ih =>
      rw [Finset.sum_insert hxs, Finset.sum_insert hxs]
      exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
  refine le_trans htri ?_
  have hterm : ∀ j ∈ Finset.range (P.natDegree + 1),
      ((Polynomial.C (P.coeff j) * L ^ j).coeff m).natAbs ≤
        polyHeight P * q ^ n * 2 ^ j := by
    intro j hj
    have hjn : j ≤ n := by
      have := Finset.mem_range.mp hj
      omega
    rw [Polynomial.coeff_C_mul, Int.natAbs_mul, linear_add_pow_coeff]
    split_ifs with hmj
    · have hchoose : j.choose m ≤ 2 ^ j := by
        rw [← Nat.sum_range_choose j]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      have hpow_le : (j.choose m : ℤ).natAbs * (a ^ (j - m)).natAbs * ((q : ℤ) ^ m).natAbs ≤
          2 ^ j * q ^ n := by
        rw [Int.natAbs_natCast, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast]
        calc j.choose m * a.natAbs ^ (j - m) * q ^ m
            ≤ 2 ^ j * q ^ (j - m) * q ^ m :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hchoose (Nat.pow_le_pow_left ha_le _))
          _ = 2 ^ j * (q ^ (j - m) * q ^ m) := by ring
          _ = 2 ^ j * q ^ j := by rw [← pow_add, Nat.sub_add_cancel hmj]
          _ ≤ 2 ^ j * q ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq hjn)
      have habs_prod : ((j.choose m : ℤ) * a ^ (j - m) * (q : ℤ) ^ m).natAbs ≤ 2 ^ j * q ^ n := by
        simpa [Int.natAbs_mul] using hpow_le
      calc (P.coeff j).natAbs * ((j.choose m : ℤ) * a ^ (j - m) * (q : ℤ) ^ m).natAbs
          ≤ polyHeight P * (2 ^ j * q ^ n) :=
            Nat.mul_le_mul (EffectiveMahlerTNumbers.coeff_natAbs_le_polyHeight P j) habs_prod
        _ = polyHeight P * q ^ n * 2 ^ j := by ring
    · simp
  have hsum_le : ∑ j ∈ Finset.range (P.natDegree + 1), ((Polynomial.C (P.coeff j) * L ^ j).coeff m).natAbs ≤
      ∑ j ∈ Finset.range (n + 1), polyHeight P * q ^ n * 2 ^ j := by
    refine le_trans (Finset.sum_le_sum hterm) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)
  refine le_trans hsum_le ?_
  rw [← Finset.mul_sum]
  have hgeom : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), 2 ^ j < 2 ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have hgeom_n := hgeom n
  calc polyHeight P * q ^ n * ∑ j ∈ Finset.range (n + 1), 2 ^ j
      ≤ polyHeight P * q ^ n * 2 ^ (n + 1) := Nat.mul_le_mul_left _ (le_of_lt hgeom_n)
    _ = 2 ^ (n + 1) * polyHeight P * q ^ n := by ring

/-- Lemma 6.3(i): Lower bound on `‖P(α_k)‖` for `d_k > n`. -/
theorem lemma_6_3_i (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) {n k : ℕ} (hn : 1 ≤ n)
    (hdk : n < padicDeg τ p k) (P : Polynomial ℤ) (hP0 : P ≠ 0) (hPdeg : P.natDegree ≤ n) :
    c2Padic p n (padicDeg τ p k) *
      (padicQ τ p ε k : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
      (polyHeight P : ℝ) ^ (-((n : ℝ) + 3 / 2)) ≤
      ‖Polynomial.aeval ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p]) P‖ := by
  have hp : p.Prime := Fact.out
  have h61 := lemma_6_1_i τ hτ p ε k
  have hq_pos : 1 ≤ padicQ τ p ε k := pow_pos hp.pos _
  set L : Polynomial ℤ := Polynomial.C (padicA τ p ε k) + Polynomial.C (padicQ τ p ε k : ℤ) * Polynomial.X
  set Q : Polynomial ℤ := P.comp L
  have hQ0 : Q ≠ 0 := comp_affine_ne_zero hP0 (padicA τ p ε k) hq_pos
  have hQdeg : Q.natDegree ≤ n := by
    refine le_trans Polynomial.natDegree_comp_le ?_
    have hLdeg : L.natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · rw [Polynomial.natDegree_C]; omega
      · exact le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
    exact le_trans (Nat.mul_le_mul hPdeg hLdeg) (by omega)
  have hQ_eval : Polynomial.aeval ((padicEta p (padicDeg τ p k) : ℤ_[p]) : ℚ_[p]) Q =
      Polynomial.aeval ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p]) P := by
    rw [Polynomial.aeval_comp]
    congr 1
    simp only [L, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast]
    simp [padicAlpha, padicQ, padicE]
  rw [← hQ_eval]
  have hmeas := padicEta_measure p (by omega : 2 ≤ padicDeg τ p k) hn hdk Q hQ0 hQdeg
  have hQH : (polyHeight Q : ℝ) ≤ (2 : ℝ) ^ (n + 1) * (polyHeight P : ℝ) * (padicQ τ p ε k : ℝ) ^ n := by
    exact_mod_cast polyHeight_comp_affine_le P hPdeg hq_pos h61.2.1 h61.2.2.1
  have hHQ_pos : (0 : ℝ) < (polyHeight Q : ℝ) := by
    exact_mod_cast EffectiveMahlerTNumbers.polyHeight_pos_of_ne_zero hQ0
  have hHP_pos : (0 : ℝ) < (polyHeight P : ℝ) := by
    exact_mod_cast EffectiveMahlerTNumbers.polyHeight_pos_of_ne_zero hP0
  have hqR_pos : (0 : ℝ) < (padicQ τ p ε k : ℝ) := by exact_mod_cast hq_pos
  have hrpow_le : ((2 : ℝ) ^ (n + 1) * (polyHeight P : ℝ) * (padicQ τ p ε k : ℝ) ^ n) ^ (-((n : ℝ) + 3 / 2)) ≤
      (polyHeight Q : ℝ) ^ (-((n : ℝ) + 3 / 2)) :=
    Real.rpow_le_rpow_of_nonpos hHQ_pos hQH (by linarith)
  have hsplit : ((2 : ℝ) ^ (n + 1) * (polyHeight P : ℝ) * (padicQ τ p ε k : ℝ) ^ n) ^ (-((n : ℝ) + 3 / 2)) =
      (2 : ℝ) ^ (-((n + 1 : ℝ) * ((n : ℝ) + 3 / 2))) *
      (padicQ τ p ε k : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
      (polyHeight P : ℝ) ^ (-((n : ℝ) + 3 / 2)) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (2 : ℝ) (n + 1), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (padicQ τ p ε k : ℝ) n, ← Real.rpow_mul hqR_pos.le]
    push_cast
    ring_nf
  refine le_trans ?_ hmeas
  unfold c2Padic
  have hc1_pos := c1Padic_pos p n (padicV p (padicDeg τ p k))
  calc c1Padic p n (padicV p (padicDeg τ p k)) *
        (2 : ℝ) ^ (-((n + 1 : ℝ) * ((n : ℝ) + 3 / 2))) *
        (padicQ τ p ε k : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
        (polyHeight P : ℝ) ^ (-((n : ℝ) + 3 / 2))
      = c1Padic p n (padicV p (padicDeg τ p k)) *
        ((2 : ℝ) ^ (n + 1) * (polyHeight P : ℝ) * (padicQ τ p ε k : ℝ) ^ n) ^ (-((n : ℝ) + 3 / 2)) := by
          rw [hsplit]; ring
    _ ≤ c1Padic p n (padicV p (padicDeg τ p k)) * (polyHeight Q : ℝ) ^ (-((n : ℝ) + 3 / 2)) :=
          mul_le_mul_of_nonneg_left hrpow_le hc1_pos.le

/-- Lemma 6.3(ii): If `H(P) ≤ B_k^{(p)}(n)`, then `‖P(Φ_p(ε))‖ = ‖P(α_k(ε))‖`. -/
theorem lemma_6_3_ii (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) {n k : ℕ} (hn : 1 ≤ n)
    (hdk : n < padicDeg τ p k) (P : Polynomial ℤ) (hP0 : P ≠ 0) (hPdeg : P.natDegree ≤ n)
    (hHB : (polyHeight P : ℝ) ≤ padicB τ p ε k n) :
    ‖Polynomial.aeval ((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) P‖ =
      ‖Polynomial.aeval ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p]) P‖ := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have h61 := lemma_6_1_i τ hτ p ε k
  have hHk_pos : (0 : ℝ) < (padicH τ p ε k : ℝ) := by
    have hqpos : 1 ≤ padicQ τ p ε k := pow_pos hp.pos _
    exact_mod_cast le_trans (Nat.one_le_pow _ _ hqpos) h61.2.2.2.2.2.2.2.2.1
  have hHP_pos : (0 : ℝ) < (polyHeight P : ℝ) := by
    exact_mod_cast EffectiveMahlerTNumbers.polyHeight_pos_of_ne_zero hP0
  have hcoe_eval : ∀ z : ℤ_[p], ((Polynomial.aeval z P : ℤ_[p]) : ℚ_[p]) =
      Polynomial.aeval (z : ℚ_[p]) P := by
    intro z
    rw [Polynomial.aeval_def, Polynomial.aeval_def]
    exact Polynomial.hom_eval₂ P (Int.castRingHom ℤ_[p]) (PadicInt.subring p).subtype z
  have hdist_poly : ‖Polynomial.aeval ((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) P -
      Polynomial.aeval ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p]) P‖ ≤
      ‖((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) - ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p])‖ := by
    have h := padic_polynomial_dist P (padicPhi τ hτ p ε) (padicAlpha τ p ε k)
    rw [PadicInt.norm_def, PadicInt.coe_sub, hcoe_eval, hcoe_eval,
      PadicInt.norm_def, PadicInt.coe_sub] at h
    exact h
  have hdiff_lt_H : ‖Polynomial.aeval ((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) P -
      Polynomial.aeval ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p]) P‖ <
      (padicH τ p ε k : ℝ) ^ (-(τ (padicDeg τ p k) : ℝ)) := by
    have h1 := le_trans hdist_poly (lemma_6_1_iii τ hτ p ε k).2.2
    have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr hp1)
    have hpow_pos : (0 : ℝ) < (padicH τ p ε k : ℝ) ^ (-(τ (padicDeg τ p k) : ℝ)) :=
      Real.rpow_pos_of_pos hHk_pos _
    exact lt_of_le_of_lt h1 (by nlinarith)
  have hbase_pos : 0 < (1 / 2 : ℝ) * c2Padic p n (padicDeg τ p k) *
      (padicQ τ p ε k : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
      (padicH τ p ε k : ℝ) ^ (τ (padicDeg τ p k) : ℝ) := by
    have hc2 := c2Padic_pos p n (padicDeg τ p k)
    have hq_pos : (0 : ℝ) < (padicQ τ p ε k : ℝ) := by exact_mod_cast pow_pos hp.pos _
    have h1 := Real.rpow_pos_of_pos hq_pos (-((n : ℝ) * ((n : ℝ) + 3 / 2)))
    have h2 := Real.rpow_pos_of_pos hHk_pos (τ (padicDeg τ p k) : ℝ)
    positivity
  have hHB_pow : (polyHeight P : ℝ) ^ ((n : ℝ) + 3 / 2) ≤
      (1 / 2 : ℝ) * c2Padic p n (padicDeg τ p k) *
      (padicQ τ p ε k : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
      (padicH τ p ε k : ℝ) ^ (τ (padicDeg τ p k) : ℝ) := by
    have hr := Real.rpow_le_rpow hHP_pos.le hHB (by positivity : (0 : ℝ) ≤ (n : ℝ) + 3 / 2)
    unfold padicB at hr
    rw [← Real.rpow_mul hbase_pos.le] at hr
    have hcancel : (1 / ((n : ℝ) + 3 / 2)) * ((n : ℝ) + 3 / 2) = 1 := by
      field_simp [show (n : ℝ) + 3 / 2 ≠ 0 by positivity]
    rw [hcancel, Real.rpow_one] at hr
    exact hr
  have hH_le_half : (padicH τ p ε k : ℝ) ^ (-(τ (padicDeg τ p k) : ℝ)) ≤
      (1 / 2 : ℝ) * (c2Padic p n (padicDeg τ p k) *
        (padicQ τ p ε k : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
        (polyHeight P : ℝ) ^ (-((n : ℝ) + 3 / 2))) := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hHB_pow (Real.rpow_pos_of_pos hHk_pos (-(τ (padicDeg τ p k) : ℝ))).le)
      (Real.rpow_pos_of_pos hHP_pos (-((n : ℝ) + 3 / 2))).le
    have hL : (padicH τ p ε k : ℝ) ^ (-(τ (padicDeg τ p k) : ℝ)) *
        (polyHeight P : ℝ) ^ ((n : ℝ) + 3 / 2) * (polyHeight P : ℝ) ^ (-((n : ℝ) + 3 / 2)) =
        (padicH τ p ε k : ℝ) ^ (-(τ (padicDeg τ p k) : ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add hHP_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    have hR : (padicH τ p ε k : ℝ) ^ (-(τ (padicDeg τ p k) : ℝ)) *
        ((1 / 2 : ℝ) * c2Padic p n (padicDeg τ p k) *
          (padicQ τ p ε k : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
          (padicH τ p ε k : ℝ) ^ (τ (padicDeg τ p k) : ℝ)) *
        (polyHeight P : ℝ) ^ (-((n : ℝ) + 3 / 2)) =
        (1 / 2 : ℝ) * (c2Padic p n (padicDeg τ p k) *
          (padicQ τ p ε k : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
          (polyHeight P : ℝ) ^ (-((n : ℝ) + 3 / 2))) := by
      have hcancel : (padicH τ p ε k : ℝ) ^ (-(τ (padicDeg τ p k) : ℝ)) *
          (padicH τ p ε k : ℝ) ^ (τ (padicDeg τ p k) : ℝ) = 1 := by
        rw [← Real.rpow_add hHk_pos, neg_add_cancel, Real.rpow_zero]
      linear_combination ((1 / 2 : ℝ) * c2Padic p n (padicDeg τ p k) *
        (padicQ τ p ε k : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
        (polyHeight P : ℝ) ^ (-((n : ℝ) + 3 / 2))) * hcancel
    rw [hL, hR] at hmul
    exact hmul
  have hmeas := lemma_6_3_i τ hτ p ε hn hdk P hP0 hPdeg
  have hmeas_pos : 0 < c2Padic p n (padicDeg τ p k) *
      (padicQ τ p ε k : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
      (polyHeight P : ℝ) ^ (-((n : ℝ) + 3 / 2)) := by
    have hc2 := c2Padic_pos p n (padicDeg τ p k)
    have hq_pos : (0 : ℝ) < (padicQ τ p ε k : ℝ) := by exact_mod_cast pow_pos hp.pos _
    have h1 := Real.rpow_pos_of_pos hq_pos (-((n : ℝ) * ((n : ℝ) + 3 / 2)))
    have h2 := Real.rpow_pos_of_pos hHP_pos (-((n : ℝ) + 3 / 2))
    positivity
  have hlt_eval : ‖Polynomial.aeval ((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) P -
      Polynomial.aeval ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p]) P‖ <
      ‖Polynomial.aeval ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p]) P‖ := by
    linarith
  have hsplit : Polynomial.aeval ((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) P =
      Polynomial.aeval ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p]) P +
      (Polynomial.aeval ((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) P -
        Polynomial.aeval ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p]) P) := by
    ring
  rw [hsplit, padic_norm_add_eq_of_lt hlt_eval]

/-- Lemma 6.3(iii): Two-sided power bounds on `B_k^{(p)}(n)` from (6.18). -/
theorem lemma_6_3_iii (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (hτ_mono : ∀ d₁ d₂, 2 ≤ d₁ → d₁ ≤ d₂ → τ d₁ ≤ τ d₂)
    (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) {n k : ℕ} (hn : 1 ≤ n)
    (hdk : n < padicDeg τ p k) :
    (padicH τ p ε k : ℝ) ^ ((τ (padicDeg τ p k) : ℝ) / (2 * ((n : ℝ) + 3 / 2))) ≤
      padicB τ p ε k n ∧
    padicB τ p ε k n ≤
      (padicH τ p ε k : ℝ) ^ ((τ (padicDeg τ p k) : ℝ) / ((n : ℝ) + 3 / 2)) := by
  have hp : p.Prime := Fact.out
  have h61 := lemma_6_1_i τ hτ p ε k
  have hdk2 : 2 ≤ padicDeg τ p k := (padicEpoch_deg_bounds τ p k).1
  have hq_ge1 : (1 : ℝ) ≤ (padicQ τ p ε k : ℝ) := by exact_mod_cast pow_pos hp.pos _
  have hHk_ge1 : (1 : ℝ) ≤ (padicH τ p ε k : ℝ) := by
    exact_mod_cast le_trans (Nat.one_le_pow _ _ (pow_pos hp.pos _)) h61.2.2.2.2.2.2.2.2.1
  have hHk_pos : (0 : ℝ) < (padicH τ p ε k : ℝ) := lt_of_lt_of_le zero_lt_one hHk_ge1
  have hc2_pos : 0 < c2Padic p n (padicDeg τ p k) := c2Padic_pos p n (padicDeg τ p k)
  have hc2_lt1 : c2Padic p n (padicDeg τ p k) < 1 := c2Padic_lt_one p n (padicDeg τ p k)
  have hn32_pos : (0 : ℝ) < (n : ℝ) + 3 / 2 := by positivity
  -- Upper bound
  have hupper : padicB τ p ε k n ≤
      (padicH τ p ε k : ℝ) ^ ((τ (padicDeg τ p k) : ℝ) / ((n : ℝ) + 3 / 2)) := by
    unfold padicB
    have hq_neg : (padicQ τ p ε k : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) ≤ 1 := by
      calc (padicQ τ p ε k : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2)))
          ≤ (padicQ τ p ε k : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hq_ge1 (neg_nonpos.mpr (by positivity))
        _ = 1 := Real.rpow_zero _
    have hcoef_le1 : (1 / 2 : ℝ) * c2Padic p n (padicDeg τ p k) *
        (padicQ τ p ε k : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) ≤ 1 := by
      have h1 : (1 / 2 : ℝ) * c2Padic p n (padicDeg τ p k) ≤ 1 := by linarith
      have h2 : 0 ≤ (padicQ τ p ε k : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) :=
        Real.rpow_nonneg (by linarith) _
      nlinarith
    have hbase_le : (1 / 2 : ℝ) * c2Padic p n (padicDeg τ p k) *
        (padicQ τ p ε k : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
        (padicH τ p ε k : ℝ) ^ (τ (padicDeg τ p k) : ℝ) ≤
        (padicH τ p ε k : ℝ) ^ (τ (padicDeg τ p k) : ℝ) := by
      have hHpow : 0 ≤ (padicH τ p ε k : ℝ) ^ (τ (padicDeg τ p k) : ℝ) :=
        Real.rpow_nonneg hHk_pos.le _
      nlinarith
    have hr := Real.rpow_le_rpow (by positivity) hbase_le (by positivity : 0 ≤ 1 / ((n : ℝ) + 3 / 2))
    rw [← Real.rpow_mul hHk_pos.le] at hr
    have hexp : (τ (padicDeg τ p k) : ℝ) * (1 / ((n : ℝ) + 3 / 2)) =
        (τ (padicDeg τ p k) : ℝ) / ((n : ℝ) + 3 / 2) := by ring
    rwa [hexp] at hr
  -- Lower bound
  have hlower : (padicH τ p ε k : ℝ) ^ ((τ (padicDeg τ p k) : ℝ) / (2 * ((n : ℝ) + 3 / 2))) ≤
      padicB τ p ε k n := by
    -- Suffices to show H_k^(τ(d_k)/2) ≤ (1/2) c2 q_k^(-n(n+3/2)) H_k^(τ(d_k))
    have hq_part : (padicQ τ p ε k : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 3 / 2)) ≤
        (padicH τ p ε k : ℝ) ^ ((τ (padicDeg τ p k) : ℝ) / 4) := by
      have hqH : (padicQ τ p ε k : ℝ) ^ (padicDeg τ p k : ℝ) ≤ (padicH τ p ε k : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast h61.2.2.2.2.2.2.2.2.1
      have hdk_pos : (0 : ℝ) < (padicDeg τ p k : ℝ) := by exact_mod_cast (by omega : 0 < padicDeg τ p k)
      have hq_le_H : (padicQ τ p ε k : ℝ) ≤ (padicH τ p ε k : ℝ) ^ (1 / (padicDeg τ p k : ℝ)) := by
        have hr := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hqH (by positivity : 0 ≤ 1 / (padicDeg τ p k : ℝ))
        rw [← Real.rpow_mul (by linarith), mul_one_div_cancel (ne_of_gt hdk_pos), Real.rpow_one] at hr
        exact hr
      have h1 : (padicQ τ p ε k : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 3 / 2)) ≤
          ((padicH τ p ε k : ℝ) ^ (1 / (padicDeg τ p k : ℝ))) ^ ((n : ℝ) * ((n : ℝ) + 3 / 2)) :=
        Real.rpow_le_rpow (by linarith) hq_le_H (by positivity)
      rw [← Real.rpow_mul hHk_pos.le] at h1
      refine le_trans h1 (Real.rpow_le_rpow_of_exponent_le hHk_ge1 ?_)
      have hτ_ge : 4 * (padicDeg τ p k : ℝ) ^ 2 ≤ (τ (padicDeg τ p k) : ℝ) := by
        exact_mod_cast hτ (padicDeg τ p k) hdk2
      have hnd_R : (n : ℝ) + 1 ≤ (padicDeg τ p k : ℝ) := by exact_mod_cast hdk
      rw [one_div_mul_eq_div, div_le_div_iff₀ hdk_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    have hc2_part : 2 / c2Padic p n (padicDeg τ p k) ≤
        (padicH τ p ε k : ℝ) ^ ((τ (padicDeg τ p k) : ℝ) / 4) := by
      by_cases hd2 : padicDeg τ p k = 2
      · have hn1 : n = 1 := by omega
        subst hn1
        rw [hd2]
        have hτ2 : 16 ≤ τ 2 := by have := hτ 2 le_rfl; nlinarith
        have hH_ge_p : ((p : ℝ) ^ (2 * padicE1 p)) ≤ (padicH τ p ε k : ℝ) := by
          have hH0 : (p ^ padicE1 p) ^ 2 = padicHLow τ p 0 := rfl
          have h0k : padicHLow τ p 0 ≤ padicHLow τ p k :=
            (padicHLow_strictMono τ hτ p).monotone (Nat.zero_le k)
          have hLk : padicHLow τ p k ≤ padicH τ p ε k := le_trans h61.2.2.2.2.2.2.2.1 h61.2.2.2.2.2.2.2.2.1
          have hnat : p ^ (2 * padicE1 p) ≤ padicH τ p ε k := by
            have : p ^ (2 * padicE1 p) = (p ^ padicE1 p) ^ 2 := by rw [mul_comm, pow_mul]
            omega
          exact_mod_cast hnat
        have hexp4 : (4 : ℝ) ≤ (τ 2 : ℝ) / 4 := by
          have hτ2R : (16 : ℝ) ≤ (τ 2 : ℝ) := by exact_mod_cast hτ2
          linarith
        calc 2 / c2Padic p 1 2
            ≤ ((p : ℝ) ^ (2 * padicE1 p)) ^ 4 := padicE1_spec p
          _ = ((p : ℝ) ^ (2 * padicE1 p)) ^ (4 : ℝ) := (Real.rpow_natCast _ 4).symm
          _ ≤ (padicH τ p ε k : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow (by positivity) hH_ge_p (by norm_num)
          _ ≤ (padicH τ p ε k : ℝ) ^ ((τ 2 : ℝ) / 4) :=
              Real.rpow_le_rpow_of_exponent_le hHk_ge1 hexp4
      · have hd3 : 3 ≤ padicDeg τ p k := by omega
        have hk_pos : 0 < k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          rw [hk0'] at hd3
          simp [padicDeg, padicEpoch, padicEpochInit] at hd3
        have hk_eq : k = (k - 1) + 1 := by omega
        have hT_le_HL : padicT τ p (padicDeg τ p k) ≤ padicHLow τ p (k - 1) := by
          have := padicT_le_padicHLow_prev τ hτ p (k - 1) (hk_eq ▸ hd3)
          rwa [← hk_eq] at this
        have hHL_le_Hk : padicHLow τ p (k - 1) ≤ padicH τ p ε k := by
          have h1 : padicHLow τ p (k - 1) ≤ padicHLow τ p k :=
            (padicHLow_strictMono τ hτ p).monotone (by omega)
          exact le_trans h1 (le_trans h61.2.2.2.2.2.2.2.1 h61.2.2.2.2.2.2.2.2.1)
        have hT_le_Hk : (padicT τ p (padicDeg τ p k) : ℝ) ≤ (padicH τ p ε k : ℝ) := by
          exact_mod_cast le_trans hT_le_HL hHL_le_Hk
        have hτ2 : 16 ≤ τ 2 := by have := hτ 2 le_rfl; nlinarith
        have hT_ge := (padicT_rpow_ge τ hτ2 p hd3 hn hdk).1
        have hτ_le : (τ 2 : ℝ) ≤ (τ (padicDeg τ p k) : ℝ) := by
          exact_mod_cast hτ_mono 2 (padicDeg τ p k) le_rfl hdk2
        have hexp_le : (τ 2 : ℝ) / (2 * ((padicDeg τ p k : ℝ) + 2)) ≤
            (τ (padicDeg τ p k) : ℝ) / 4 := by
          have hd3R : (3 : ℝ) ≤ (padicDeg τ p k : ℝ) := by exact_mod_cast hd3
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          nlinarith
        calc 2 / c2Padic p n (padicDeg τ p k)
            ≤ (padicT τ p (padicDeg τ p k) : ℝ) ^ ((τ 2 : ℝ) / (2 * ((padicDeg τ p k : ℝ) + 2))) := hT_ge
          _ ≤ (padicH τ p ε k : ℝ) ^ ((τ 2 : ℝ) / (2 * ((padicDeg τ p k : ℝ) + 2))) :=
              Real.rpow_le_rpow (by positivity) hT_le_Hk (by positivity)
          _ ≤ (padicH τ p ε k : ℝ) ^ ((τ (padicDeg τ p k) : ℝ) / 4) :=
              Real.rpow_le_rpow_of_exponent_le hHk_ge1 hexp_le
    have hprod_le : (2 / c2Padic p n (padicDeg τ p k)) *
        (padicQ τ p ε k : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 3 / 2)) ≤
        (padicH τ p ε k : ℝ) ^ ((τ (padicDeg τ p k) : ℝ) / 2) := by
      have hmul := mul_le_mul hc2_part hq_part (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hHk_pos.le _)
      rw [← Real.rpow_add hHk_pos] at hmul
      have hhalf : (τ (padicDeg τ p k) : ℝ) / 4 + (τ (padicDeg τ p k) : ℝ) / 4 =
          (τ (padicDeg τ p k) : ℝ) / 2 := by ring
      rwa [hhalf] at hmul
    have hbase_ge : (padicH τ p ε k : ℝ) ^ ((τ (padicDeg τ p k) : ℝ) / 2) ≤
        (1 / 2 : ℝ) * c2Padic p n (padicDeg τ p k) *
        (padicQ τ p ε k : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
        (padicH τ p ε k : ℝ) ^ (τ (padicDeg τ p k) : ℝ) := by
      have hq_pos : (0 : ℝ) < (padicQ τ p ε k : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hprod_le (show 0 ≤ (1 / 2 : ℝ) * c2Padic p n (padicDeg τ p k) *
          (padicQ τ p ε k : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) by positivity))
        (Real.rpow_nonneg hHk_pos.le ((τ (padicDeg τ p k) : ℝ) / 2))
      have hL : (1 / 2 : ℝ) * c2Padic p n (padicDeg τ p k) *
          (padicQ τ p ε k : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
          (2 / c2Padic p n (padicDeg τ p k) * (padicQ τ p ε k : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 3 / 2))) *
          (padicH τ p ε k : ℝ) ^ ((τ (padicDeg τ p k) : ℝ) / 2) =
          (padicH τ p ε k : ℝ) ^ ((τ (padicDeg τ p k) : ℝ) / 2) := by
        have hqcancel : (padicQ τ p ε k : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
            (padicQ τ p ε k : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 3 / 2)) = 1 := by
          rw [← Real.rpow_add hq_pos, neg_add_cancel, Real.rpow_zero]
        have hccancel : (1 / 2 : ℝ) * c2Padic p n (padicDeg τ p k) * (2 / c2Padic p n (padicDeg τ p k)) = 1 := by
          field_simp [ne_of_gt hc2_pos]
        calc (1 / 2 : ℝ) * c2Padic p n (padicDeg τ p k) *
              (padicQ τ p ε k : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
              (2 / c2Padic p n (padicDeg τ p k) * (padicQ τ p ε k : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 3 / 2))) *
              (padicH τ p ε k : ℝ) ^ ((τ (padicDeg τ p k) : ℝ) / 2)
            = ((1 / 2 : ℝ) * c2Padic p n (padicDeg τ p k) * (2 / c2Padic p n (padicDeg τ p k))) *
              ((padicQ τ p ε k : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
                (padicQ τ p ε k : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 3 / 2))) *
              (padicH τ p ε k : ℝ) ^ ((τ (padicDeg τ p k) : ℝ) / 2) := by ring
          _ = (padicH τ p ε k : ℝ) ^ ((τ (padicDeg τ p k) : ℝ) / 2) := by
              rw [hccancel, hqcancel, one_mul, one_mul]
      have hR : (1 / 2 : ℝ) * c2Padic p n (padicDeg τ p k) *
          (padicQ τ p ε k : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
          (padicH τ p ε k : ℝ) ^ ((τ (padicDeg τ p k) : ℝ) / 2) *
          (padicH τ p ε k : ℝ) ^ ((τ (padicDeg τ p k) : ℝ) / 2) =
          (1 / 2 : ℝ) * c2Padic p n (padicDeg τ p k) *
          (padicQ τ p ε k : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
          (padicH τ p ε k : ℝ) ^ (τ (padicDeg τ p k) : ℝ) := by
        rw [mul_assoc _ ((padicH τ p ε k : ℝ) ^ _), ← Real.rpow_add hHk_pos]
        congr 2; ring
      rw [hL, hR] at hmul
      exact hmul
    unfold padicB
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hHk_pos.le _) hbase_ge
      (by positivity : 0 ≤ 1 / ((n : ℝ) + 3 / 2))
    rw [← Real.rpow_mul hHk_pos.le] at hr
    have hexp : (τ (padicDeg τ p k) : ℝ) / 2 * (1 / ((n : ℝ) + 3 / 2)) =
        (τ (padicDeg τ p k) : ℝ) / (2 * ((n : ℝ) + 3 / 2)) := by rw [div_mul_div_comm, mul_one]
    rwa [hexp] at hr
  exact ⟨hlower, hupper⟩

lemma padicB_ge_H (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (hτ_mono : ∀ d₁ d₂, 2 ≤ d₁ → d₁ ≤ d₂ → τ d₁ ≤ τ d₂)
    (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) {n k : ℕ} (hn : 1 ≤ n)
    (hdk : n < padicDeg τ p k) :
    (padicH τ p ε k : ℝ) ≤ padicB τ p ε k n := by
  have hp : p.Prime := Fact.out
  have h61 := lemma_6_1_i τ hτ p ε k
  have hHk_ge1 : (1 : ℝ) ≤ (padicH τ p ε k : ℝ) := by
    exact_mod_cast le_trans (Nat.one_le_pow _ _ (pow_pos hp.pos _)) h61.2.2.2.2.2.2.2.2.1
  have hexp_ge1 : (1 : ℝ) ≤ (τ (padicDeg τ p k) : ℝ) / (2 * ((n : ℝ) + 3 / 2)) := by
    rw [one_le_div (by positivity)]
    have hτ_ge : 4 * (padicDeg τ p k : ℝ) ^ 2 ≤ (τ (padicDeg τ p k) : ℝ) := by
      exact_mod_cast hτ (padicDeg τ p k) (padicEpoch_deg_bounds τ p k).1
    have hnd : (n : ℝ) + 1 ≤ (padicDeg τ p k : ℝ) := by exact_mod_cast hdk
    nlinarith
  calc (padicH τ p ε k : ℝ) = (padicH τ p ε k : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (padicH τ p ε k : ℝ) ^ ((τ (padicDeg τ p k) : ℝ) / (2 * ((n : ℝ) + 3 / 2))) :=
        Real.rpow_le_rpow_of_exponent_le hHk_ge1 hexp_ge1
    _ ≤ padicB τ p ε k n := (lemma_6_3_iii τ hτ hτ_mono p ε hn hdk).1

/-- Exponent product `E(n) := ∏_{d=2}^n (d * τ_d)` from Proposition 6.4. -/
def padicExpE (τ : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∏ d ∈ Finset.Icc 2 n, (d * τ d)

lemma padicExpE_pos (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (n : ℕ) :
    1 ≤ padicExpE τ n := by
  unfold padicExpE
  refine Finset.one_le_prod' fun d hd => ?_
  have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
  have hτd := hτ d hd2
  nlinarith

/-- Constant `M_*^{(p)}(n)` from Proposition 6.4. -/
def padicMStar (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) : ℕ :=
  max (p ^ 4) ((Finset.Icc 2 n).sup fun d => p ^ 4 * (2 * padicU p d * 2 ^ d) ^ (τ d))

lemma padicMStar_ge_p4 (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) :
    p ^ 4 ≤ padicMStar τ p n := le_max_left _ _

lemma padicMStar_pos (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) :
    1 ≤ padicMStar τ p n :=
  le_trans (Nat.one_le_pow 4 p (Fact.out : p.Prime).pos) (padicMStar_ge_p4 τ p n)

/-- Constant `K_1^{(p)}(n) := (p^4)^{E(n)} * (M_*^{(p)}(n))^{n E(n)}` from Proposition 6.4. -/
def padicK1 (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) : ℕ :=
  (p ^ 4) ^ (padicExpE τ n) * (padicMStar τ p n) ^ (n * padicExpE τ n)

lemma padicK1_pos (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] (n : ℕ) : 1 ≤ padicK1 τ p n := by
  unfold padicK1
  have h1 : 1 ≤ (p ^ 4) ^ padicExpE τ n := Nat.one_le_pow _ _ (pow_pos (Fact.out : p.Prime).pos 4)
  have h2 : 1 ≤ (padicMStar τ p n) ^ (n * padicExpE τ n) := Nat.one_le_pow _ _ (padicMStar_pos τ p n)
  exact Nat.mul_le_mul h1 h2

/-- Proposition 6.4 (Bounded-gap transfer): for consecutive indices `k₁ < k₂` with
`k₁ ≥ K_0^{(p)}(n)` and `d_{k₁}, d_{k₂} > n`,
`q_{k₂}(ε) ≤ K_1^{(p)}(n) * (H_{k₁}(ε)^{τ(d_{k₁})})^{E(n)}`. -/
theorem proposition_6_4 (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) {n k₁ k₂ : ℕ} (hn : 1 ≤ n)
    (hk₁ : padicK0 τ hτ p n hn ≤ k₁) (hk12 : k₁ < k₂)
    (hd1 : n < padicDeg τ p k₁) (hd2 : n < padicDeg τ p k₂)
    (hconsec : ∀ j, k₁ < j → j < k₂ → padicDeg τ p j ≤ n) :
    padicQ τ p ε k₂ ≤ padicK1 τ p n * (padicH τ p ε k₁ ^ τ (padicDeg τ p k₁)) ^ padicExpE τ n := by
  have hp : p.Prime := Fact.out
  have h61_1 := lemma_6_1_i τ hτ p ε k₁
  have hH1_pos : 1 ≤ padicH τ p ε k₁ :=
    le_trans (Nat.one_le_pow _ _ (pow_pos hp.pos _)) h61_1.2.2.2.2.2.2.2.2.1
  have hq1_le : padicQ τ p ε (k₁ + 1) ≤ p ^ 4 * padicH τ p ε k₁ ^ τ (padicDeg τ p k₁) :=
    le_of_lt (padicE_succ_bounds τ p ε k₁ hH1_pos).2.2
  have hE1 : 1 ≤ padicExpE τ n := padicExpE_pos τ hτ n
  rcases lemma_6_2_ii τ hτ p hn hk₁ hk12 hd1 hd2 hconsec with hk2_eq | ⟨hk2_eq, _, hmid⟩
  · subst hk2_eq
    have h1 : p ^ 4 ≤ padicK1 τ p n := by
      unfold padicK1
      have ha : p ^ 4 ≤ (p ^ 4) ^ padicExpE τ n := Nat.le_self_pow (by omega) _
      have hb : 1 ≤ padicMStar τ p n ^ (n * padicExpE τ n) := Nat.one_le_pow _ _ (padicMStar_pos τ p n)
      exact le_trans ha (Nat.le_mul_of_pos_right _ hb)
    have h2 : padicH τ p ε k₁ ^ τ (padicDeg τ p k₁) ≤
        (padicH τ p ε k₁ ^ τ (padicDeg τ p k₁)) ^ padicExpE τ n :=
      Nat.le_self_pow (by omega) _
    exact le_trans hq1_le (Nat.mul_le_mul h1 h2)
  · -- Inductive bound along j = k₁ + 1, ..., k₁ + n
    have hiter : ∀ m, 1 ≤ m → m ≤ n →
        padicQ τ p ε (k₁ + m) ≤
          padicMStar τ p n ^ ((m - 1) * padicExpE τ m) *
          (p ^ 4 * padicH τ p ε k₁ ^ τ (padicDeg τ p k₁)) ^ padicExpE τ m := by
      intro m hm1 hmn
      induction m, hm1 using Nat.le_induction with
      | base =>
        have hE_1 : padicExpE τ 1 = 1 := by simp [padicExpE]
        simpa [hE_1] using hq1_le
      | succ m hm1 ihm =>
        have hdm : padicDeg τ p (k₁ + m) = m + 1 := hmid m hm1 (by omega)
        have h61_m := lemma_6_1_i τ hτ p ε (k₁ + m)
        have hHm_pos : 1 ≤ padicH τ p ε (k₁ + m) :=
          le_trans (Nat.one_le_pow _ _ (pow_pos hp.pos _)) h61_m.2.2.2.2.2.2.2.2.1
        have hstep_q : padicQ τ p ε (k₁ + (m + 1)) ≤
            p ^ 4 * padicH τ p ε (k₁ + m) ^ τ (m + 1) := by
          have heq : k₁ + (m + 1) = (k₁ + m) + 1 := by omega
          rw [heq, ← hdm]
          exact le_of_lt (padicE_succ_bounds τ p ε (k₁ + m) hHm_pos).2.2
        have hHm_le : padicH τ p ε (k₁ + m) ≤
            (2 * padicU p (m + 1) * 2 ^ (m + 1)) * padicQ τ p ε (k₁ + m) ^ (m + 1) := by
          have h := h61_m.2.2.2.2.2.2.2.2.2.1
          rw [hdm, mul_pow] at h
          linarith
        have hstep2 : padicQ τ p ε (k₁ + (m + 1)) ≤
            padicMStar τ p n * padicQ τ p ε (k₁ + m) ^ ((m + 1) * τ (m + 1)) := by
          have hM_ge : p ^ 4 * (2 * padicU p (m + 1) * 2 ^ (m + 1)) ^ τ (m + 1) ≤
              padicMStar τ p n := by
            have hmem : m + 1 ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨by omega, hmn⟩
            exact le_trans (Finset.le_sup (f := fun d => p ^ 4 * (2 * padicU p d * 2 ^ d) ^ τ d) hmem)
              (le_max_right _ _)
          calc padicQ τ p ε (k₁ + (m + 1))
              ≤ p ^ 4 * ((2 * padicU p (m + 1) * 2 ^ (m + 1)) * padicQ τ p ε (k₁ + m) ^ (m + 1)) ^ τ (m + 1) :=
                le_trans hstep_q (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hHm_le _))
            _ = (p ^ 4 * (2 * padicU p (m + 1) * 2 ^ (m + 1)) ^ τ (m + 1)) *
                padicQ τ p ε (k₁ + m) ^ ((m + 1) * τ (m + 1)) := by
                  rw [mul_pow, ← pow_mul]; ring
            _ ≤ padicMStar τ p n * padicQ τ p ε (k₁ + m) ^ ((m + 1) * τ (m + 1)) :=
                Nat.mul_le_mul_right _ hM_ge
        have hE_succ : padicExpE τ (m + 1) = padicExpE τ m * ((m + 1) * τ (m + 1)) := by
          unfold padicExpE
          have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), mul_comm]
        have hpow_ih := Nat.pow_le_pow_left (ihm (by omega)) ((m + 1) * τ (m + 1))
        calc padicQ τ p ε (k₁ + (m + 1))
            ≤ padicMStar τ p n *
                (padicMStar τ p n ^ ((m - 1) * padicExpE τ m) *
                 (p ^ 4 * padicH τ p ε k₁ ^ τ (padicDeg τ p k₁)) ^ padicExpE τ m) ^ ((m + 1) * τ (m + 1)) :=
              le_trans hstep2 (Nat.mul_le_mul_left _ hpow_ih)
          _ = padicMStar τ p n ^ (1 + (m - 1) * padicExpE τ (m + 1)) *
                (p ^ 4 * padicH τ p ε k₁ ^ τ (padicDeg τ p k₁)) ^ padicExpE τ (m + 1) := by
              rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_succ', hE_succ]
              congr 2; ring
          _ ≤ padicMStar τ p n ^ (m * padicExpE τ (m + 1)) *
                (p ^ 4 * padicH τ p ε k₁ ^ τ (padicDeg τ p k₁)) ^ padicExpE τ (m + 1) := by
              refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (padicMStar_pos τ p n) ?_)
              have hEm1 : 1 ≤ padicExpE τ (m + 1) := padicExpE_pos τ hτ (m + 1)
              have hm_sub : (m - 1) * padicExpE τ (m + 1) + padicExpE τ (m + 1) =
                  m * padicExpE τ (m + 1) := by
                cases m with
                | zero => omega
                | succ r => simp [Nat.succ_mul]
              omega
    rw [hk2_eq]
    have hfin := hiter n hn le_rfl
    rw [mul_pow] at hfin
    calc padicQ τ p ε (k₁ + n)
        ≤ padicMStar τ p n ^ ((n - 1) * padicExpE τ n) *
            ((p ^ 4) ^ padicExpE τ n * (padicH τ p ε k₁ ^ τ (padicDeg τ p k₁)) ^ padicExpE τ n) := hfin
      _ = ((p ^ 4) ^ padicExpE τ n * padicMStar τ p n ^ ((n - 1) * padicExpE τ n)) *
            (padicH τ p ε k₁ ^ τ (padicDeg τ p k₁)) ^ padicExpE τ n := by ring
      _ ≤ padicK1 τ p n * (padicH τ p ε k₁ ^ τ (padicDeg τ p k₁)) ^ padicExpE τ n := by
            unfold padicK1
            refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
            exact Nat.pow_le_pow_right (padicMStar_pos τ p n) (Nat.mul_le_mul_right _ (by omega))

/-! ## Part 5: Uniform p-Adic Transcendence Measures and Theorem 1.3 (Subsection 6.4) -/

/-- Uniform transcendence measure exponent `C_n^{(p)}` from (6.19). -/
noncomputable def padicCExp (τ : ℕ → ℕ) (n : ℕ) : ℝ :=
  2 * (n : ℝ) * ((n : ℝ) + 3 / 2) ^ 2 * (padicExpE τ n : ℝ) + (n : ℝ) + 5 / 2

/-- Uniform transcendence measure constant `c_n^{(p)}` from (6.20). -/
noncomputable def padicCConst (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] (n : ℕ) : ℝ :=
  if hn : 1 ≤ n then
    c2Padic p n (n + 1) *
      min ((padicQHigh τ p (padicK0 τ hτ p n hn) : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))))
          ((padicK1 τ p n : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))))
  else 1

lemma padicCExp_pos (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) {n : ℕ} (hn : 1 ≤ n) :
    0 < padicCExp τ n := by
  unfold padicCExp
  have hE : (0 : ℝ) < (padicExpE τ n : ℝ) := by exact_mod_cast padicExpE_pos τ hτ n
  positivity

lemma padicCConst_pos (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    0 < padicCConst τ hτ p n := by
  unfold padicCConst
  rw [dif_pos hn]
  have hp : p.Prime := Fact.out
  have hc2 := c2Padic_pos p n (n + 1)
  have hqH_pos : (0 : ℝ) < (padicQHigh τ p (padicK0 τ hτ p n hn) : ℝ) := by
    have h61 := lemma_6_1_i τ hτ p (fun _ => false) (padicK0 τ hτ p n hn)
    exact_mod_cast lt_of_lt_of_le (pow_pos hp.pos _) h61.2.2.2.2.2.2.1
  have hK1_pos : (0 : ℝ) < (padicK1 τ p n : ℝ) := by exact_mod_cast padicK1_pos τ hτ p n
  have h1 := Real.rpow_pos_of_pos hqH_pos (-((n : ℝ) * ((n : ℝ) + 3 / 2)))
  have h2 := Real.rpow_pos_of_pos hK1_pos (-((n : ℝ) * ((n : ℝ) + 3 / 2)))
  exact mul_pos hc2 (lt_min h1 h2)

/-- Proposition 6.5 (Uniform p-adic transcendence measure): for every `n ≥ 1`, every
`ε ∈ {0, 1}^ℕ`, and every nonzero `P ∈ ℤ[X]` of degree at most `n`,
`‖P(Φ_p(ε))‖ ≥ c_n^{(p)} * H(P)^{-C_n^{(p)}}`. -/
theorem proposition_6_5 (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (hτ_mono : ∀ d₁ d₂, 2 ≤ d₁ → d₁ ≤ d₂ → τ d₁ ≤ τ d₂)
    (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n)
    (P : Polynomial ℤ) (hP0 : P ≠ 0) (hPdeg : P.natDegree ≤ n) :
    padicCConst τ hτ p n * (polyHeight P : ℝ) ^ (-(padicCExp τ n)) ≤
      ‖Polynomial.aeval ((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) P‖ := by
  have hp : p.Prime := Fact.out
  set K0 := padicK0 τ hτ p n hn
  have hK0_deg : padicDeg τ p K0 = n + 1 := padicK0_deg τ hτ p hn
  have hHP_ge1 : (1 : ℝ) ≤ (polyHeight P : ℝ) := by
    exact_mod_cast EffectiveMahlerTNumbers.polyHeight_pos_of_ne_zero hP0
  have hHP_pos : (0 : ℝ) < (polyHeight P : ℝ) := lt_of_lt_of_le zero_lt_one hHP_ge1
  have hc_def : padicCConst τ hτ p n = c2Padic p n (n + 1) *
      min ((padicQHigh τ p K0 : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))))
          ((padicK1 τ p n : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2)))) := by
    unfold padicCConst; rw [dif_pos hn]
  by_cases hsmall : (polyHeight P : ℝ) ≤ padicB τ p ε K0 n
  · -- Case 1: H(P) ≤ B_{K0}(n)
    have hdk0 : n < padicDeg τ p K0 := by omega
    rw [lemma_6_3_ii τ hτ p ε hn hdk0 P hP0 hPdeg hsmall]
    have h1 := lemma_6_3_i τ hτ p ε hn hdk0 P hP0 hPdeg
    rw [hK0_deg] at h1
    have h61 := lemma_6_1_i τ hτ p ε K0
    have hq_pos : (0 : ℝ) < (padicQ τ p ε K0 : ℝ) := by exact_mod_cast pow_pos hp.pos _
    have hq_le : (padicQ τ p ε K0 : ℝ) ≤ (padicQHigh τ p K0 : ℝ) := by
      exact_mod_cast h61.2.2.2.2.2.2.1
    have hq_rpow : (padicQHigh τ p K0 : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) ≤
        (padicQ τ p ε K0 : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) :=
      Real.rpow_le_rpow_of_nonpos hq_pos hq_le (neg_nonpos.mpr (by positivity))
    have hH_rpow : (polyHeight P : ℝ) ^ (-(padicCExp τ n)) ≤
        (polyHeight P : ℝ) ^ (-((n : ℝ) + 3 / 2)) := by
      refine Real.rpow_le_rpow_of_exponent_le hHP_ge1 ?_
      unfold padicCExp
      have hE : (0 : ℝ) ≤ (padicExpE τ n : ℝ) := by positivity
      have hterm : 0 ≤ 2 * (n : ℝ) * ((n : ℝ) + 3 / 2) ^ 2 * (padicExpE τ n : ℝ) := by positivity
      linarith
    have hc2_pos := c2Padic_pos p n (n + 1)
    refine le_trans ?_ h1
    rw [hc_def]
    calc c2Padic p n (n + 1) *
          min ((padicQHigh τ p K0 : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))))
              ((padicK1 τ p n : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2)))) *
          (polyHeight P : ℝ) ^ (-(padicCExp τ n))
        ≤ c2Padic p n (n + 1) *
          (padicQHigh τ p K0 : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
          (polyHeight P : ℝ) ^ (-((n : ℝ) + 3 / 2)) := by
            gcongr
            exact min_le_left _ _
      _ ≤ c2Padic p n (n + 1) *
          (padicQ τ p ε K0 : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
          (polyHeight P : ℝ) ^ (-((n : ℝ) + 3 / 2)) := by
            gcongr
  · -- Case 2: H(P) > B_{K0}(n)
    push Not at hsmall
    -- Existence of k > K0 with d_k > n and H(P) ≤ B_k(n)
    have hex_k2 : ∃ k, K0 < k ∧ n < padicDeg τ p k ∧ (polyHeight P : ℝ) ≤ padicB τ p ε k n := by
      rcases padicDeg_frequently_eq τ hτ p (by omega : 2 ≤ n + 1) (max (K0 + 1) (polyHeight P)) with
        ⟨k, hk_ge, hdk_eq⟩
      refine ⟨k, by omega, by omega, ?_⟩
      have h61 := lemma_6_1_i τ hτ p ε k
      have hHk_ge : polyHeight P ≤ padicH τ p ε k := by
        have h1 : polyHeight P ≤ k := le_trans (le_max_right _ _) hk_ge
        have h2 : k + 4 ≤ padicHLow τ p k := padicHLow_ge_add_four τ hτ p k
        have h3 : padicHLow τ p k ≤ padicH τ p ε k :=
          le_trans h61.2.2.2.2.2.2.2.1 h61.2.2.2.2.2.2.2.2.1
        omega
      exact le_trans (by exact_mod_cast hHk_ge) (padicB_ge_H τ hτ hτ_mono p ε hn (by omega))
    let k₂ := Nat.find hex_k2
    have hk2_spec := Nat.find_spec hex_k2
    have hk2_gt : K0 < k₂ := hk2_spec.1
    have hd2 : n < padicDeg τ p k₂ := hk2_spec.2.1
    have hHB2 : (polyHeight P : ℝ) ≤ padicB τ p ε k₂ n := hk2_spec.2.2
    -- Let k₁ be the largest index in [K0, k₂) with d_{k₁} > n
    let S := (Finset.Ico K0 k₂).filter (fun j => n < padicDeg τ p j)
    have hS_ne : S.Nonempty := ⟨K0, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hk2_gt⟩, by omega⟩⟩
    let k₁ := S.max' hS_ne
    have hk1_mem : k₁ ∈ S := Finset.max'_mem S hS_ne
    have hk1_ge : K0 ≤ k₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk1_mem).1).1
    have hk12 : k₁ < k₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk1_mem).1).2
    have hd1 : n < padicDeg τ p k₁ := (Finset.mem_filter.mp hk1_mem).2
    have hconsec : ∀ j, k₁ < j → j < k₂ → padicDeg τ p j ≤ n := by
      intro j hj1 hj2
      by_contra hgt
      push Not at hgt
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hj2⟩, hgt⟩
      have := Finset.le_max' S j hjS
      omega
    have hB1_lt_H : padicB τ p ε k₁ n < (polyHeight P : ℝ) := by
      by_cases h10 : k₁ = K0
      · rwa [h10]
      · have hnot := Nat.find_min hex_k2 hk12
        push Not at hnot
        exact hnot (by omega) hd1
    -- Apply Lemma 6.3(i)-(ii) at k₂
    rw [lemma_6_3_ii τ hτ p ε hn hd2 P hP0 hPdeg hHB2]
    have hmeas2 := lemma_6_3_i τ hτ p ε hn hd2 P hP0 hPdeg
    -- Bound q_{k₂} via Proposition 6.4 and Lemma 6.3(iii)
    have h64 := proposition_6_4 τ hτ p ε hn hk1_ge hk12 hd1 hd2 hconsec
    have hH1_pos : (0 : ℝ) < (padicH τ p ε k₁ : ℝ) := by
      have h61 := lemma_6_1_i τ hτ p ε k₁
      exact_mod_cast le_trans (Nat.one_le_pow _ _ (pow_pos hp.pos _)) h61.2.2.2.2.2.2.2.2.1
    have hB1_low := (lemma_6_3_iii τ hτ hτ_mono p ε hn hd1).1
    have hH1_pow_le : (padicH τ p ε k₁ : ℝ) ^ (τ (padicDeg τ p k₁) : ℝ) ≤
        (polyHeight P : ℝ) ^ (2 * ((n : ℝ) + 3 / 2)) := by
      have hle : (padicH τ p ε k₁ : ℝ) ^ ((τ (padicDeg τ p k₁) : ℝ) / (2 * ((n : ℝ) + 3 / 2))) ≤
          (polyHeight P : ℝ) := le_trans hB1_low (le_of_lt hB1_lt_H)
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hH1_pos.le _) hle (by positivity : 0 ≤ 2 * ((n : ℝ) + 3 / 2))
      rw [← Real.rpow_mul hH1_pos.le] at hr
      have hcancel : (τ (padicDeg τ p k₁) : ℝ) / (2 * ((n : ℝ) + 3 / 2)) * (2 * ((n : ℝ) + 3 / 2)) =
          (τ (padicDeg τ p k₁) : ℝ) := by
        field_simp [show (2 : ℝ) * ((n : ℝ) + 3 / 2) ≠ 0 by positivity]
      rwa [hcancel] at hr
    have hq2_le : (padicQ τ p ε k₂ : ℝ) ≤
        (padicK1 τ p n : ℝ) * (polyHeight P : ℝ) ^ (2 * ((n : ℝ) + 3 / 2) * (padicExpE τ n : ℝ)) := by
      have h64R : (padicQ τ p ε k₂ : ℝ) ≤
          (padicK1 τ p n : ℝ) * ((padicH τ p ε k₁ : ℝ) ^ (τ (padicDeg τ p k₁) : ℝ)) ^ (padicExpE τ n : ℝ) := by
        rw [Real.rpow_natCast, Real.rpow_natCast]
        exact_mod_cast h64
      have hpowE : ((padicH τ p ε k₁ : ℝ) ^ (τ (padicDeg τ p k₁) : ℝ)) ^ (padicExpE τ n : ℝ) ≤
          ((polyHeight P : ℝ) ^ (2 * ((n : ℝ) + 3 / 2))) ^ (padicExpE τ n : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hH1_pos.le _) hH1_pow_le (by positivity)
      rw [← Real.rpow_mul hHP_pos.le] at hpowE
      exact le_trans h64R (mul_le_mul_of_nonneg_left hpowE (by positivity))
    -- Lower bound c2Padic p n (d k₂) ≥ c2Padic p n (n + 1) * H(P)^{-1}
    have hc2_ge : c2Padic p n (n + 1) * (polyHeight P : ℝ) ^ (-1 : ℝ) ≤
        c2Padic p n (padicDeg τ p k₂) := by
      by_cases hd2_eq : padicDeg τ p k₂ = n + 1
      · rw [hd2_eq]
        have hHinv : (polyHeight P : ℝ) ^ (-1 : ℝ) ≤ 1 := by
          rw [Real.rpow_neg_one]
          exact inv_le_one_of_one_le₀ hHP_ge1
        have hc2p := c2Padic_pos p n (n + 1)
        nlinarith
      · have hd2_ge : n + 2 ≤ padicDeg τ p k₂ := by omega
        have hd2_3 : 3 ≤ padicDeg τ p k₂ := by omega
        have hk2_succ : k₂ = k₁ + 1 := by
          rcases lemma_6_2_ii τ hτ p hn hk1_ge hk12 hd1 hd2 hconsec with h | ⟨_, hdeg, _⟩
          · exact h
          · omega
        have hT_le_HL : padicT τ p (padicDeg τ p k₂) ≤ padicHLow τ p k₁ := by
          have := padicT_le_padicHLow_prev τ hτ p k₁ (hk2_succ ▸ hd2_3)
          rwa [← hk2_succ] at this
        have h61_1 := lemma_6_1_i τ hτ p ε k₁
        have hT_le_H1 : (padicT τ p (padicDeg τ p k₂) : ℝ) ≤ (padicH τ p ε k₁ : ℝ) := by
          exact_mod_cast le_trans hT_le_HL (le_trans h61_1.2.2.2.2.2.2.2.1 h61_1.2.2.2.2.2.2.2.2.1)
        have hτ2 : 16 ≤ τ 2 := by have := hτ 2 le_rfl; nlinarith
        have hT_rpow := padicT_rpow_ge τ hτ2 p hd2_3 hn hd2
        have hτ_le : (τ 2 : ℝ) ≤ (τ (padicDeg τ p k₁) : ℝ) := by
          exact_mod_cast hτ_mono 2 (padicDeg τ p k₁) le_rfl (padicEpoch_deg_bounds τ p k₁).1
        have hH1_ge1 : (1 : ℝ) ≤ (padicH τ p ε k₁ : ℝ) := by
          exact_mod_cast le_trans (Nat.one_le_pow _ _ (pow_pos hp.pos _)) h61_1.2.2.2.2.2.2.2.2.1
        have hc2_inv_lt : (c2Padic p n (padicDeg τ p k₂))⁻¹ < (polyHeight P : ℝ) := by
          have h1 : (c2Padic p n (padicDeg τ p k₂))⁻¹ < 2 / c2Padic p n (padicDeg τ p k₂) := by
            have hc2p := c2Padic_pos p n (padicDeg τ p k₂)
            rw [div_eq_mul_inv]
            have : (0 : ℝ) < (c2Padic p n (padicDeg τ p k₂))⁻¹ := inv_pos.mpr hc2p
            linarith
          have h2 : (padicT τ p (padicDeg τ p k₂) : ℝ) ^ ((τ 2 : ℝ) / (2 * ((n : ℝ) + 3 / 2))) ≤
              (padicH τ p ε k₁ : ℝ) ^ ((τ (padicDeg τ p k₁) : ℝ) / (2 * ((n : ℝ) + 3 / 2))) := by
            calc (padicT τ p (padicDeg τ p k₂) : ℝ) ^ ((τ 2 : ℝ) / (2 * ((n : ℝ) + 3 / 2)))
                ≤ (padicH τ p ε k₁ : ℝ) ^ ((τ 2 : ℝ) / (2 * ((n : ℝ) + 3 / 2))) :=
                  Real.rpow_le_rpow (by positivity) hT_le_H1 (by positivity)
              _ ≤ (padicH τ p ε k₁ : ℝ) ^ ((τ (padicDeg τ p k₁) : ℝ) / (2 * ((n : ℝ) + 3 / 2))) :=
                  Real.rpow_le_rpow_of_exponent_le hH1_ge1
                    (div_le_div_of_nonneg_right hτ_le (by positivity))
          exact lt_of_lt_of_le h1 (le_trans (le_trans hT_rpow.1 hT_rpow.2)
            (le_trans h2 (le_trans hB1_low (le_of_lt hB1_lt_H))))
        have hHinv_lt : (polyHeight P : ℝ) ^ (-1 : ℝ) < c2Padic p n (padicDeg τ p k₂) := by
          rw [Real.rpow_neg_one]
          have hc2p := c2Padic_pos p n (padicDeg τ p k₂)
          have := inv_strictAnti₀ (inv_pos.mpr hc2p) hc2_inv_lt
          rwa [inv_inv] at this
        have hc2_lt1 := c2Padic_lt_one p n (n + 1)
        have hHinv_pos : (0 : ℝ) < (polyHeight P : ℝ) ^ (-1 : ℝ) := Real.rpow_pos_of_pos hHP_pos (-1)
        nlinarith
    -- Combine bounds
    have hq2_pos : (0 : ℝ) < (padicQ τ p ε k₂ : ℝ) := by exact_mod_cast pow_pos hp.pos _
    have hK1_pos : (0 : ℝ) < (padicK1 τ p n : ℝ) := by exact_mod_cast padicK1_pos τ hτ p n
    have hq2_rpow : (padicK1 τ p n : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
        (polyHeight P : ℝ) ^ (-(2 * (n : ℝ) * ((n : ℝ) + 3 / 2) ^ 2 * (padicExpE τ n : ℝ))) ≤
        (padicQ τ p ε k₂ : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) := by
      have hneg_exp : -((n : ℝ) * ((n : ℝ) + 3 / 2)) ≤ 0 := neg_nonpos.mpr (by positivity)
      have hr := Real.rpow_le_rpow_of_nonpos hq2_pos hq2_le hneg_exp
      rw [Real.mul_rpow hK1_pos.le (Real.rpow_nonneg hHP_pos.le _), ← Real.rpow_mul hHP_pos.le] at hr
      have hexp : 2 * ((n : ℝ) + 3 / 2) * (padicExpE τ n : ℝ) * -((n : ℝ) * ((n : ℝ) + 3 / 2)) =
          -(2 * (n : ℝ) * ((n : ℝ) + 3 / 2) ^ 2 * (padicExpE τ n : ℝ)) := by ring
      rwa [hexp] at hr
    refine le_trans ?_ hmeas2
    have hH_comb : (polyHeight P : ℝ) ^ (-(padicCExp τ n)) =
        (polyHeight P : ℝ) ^ (-1 : ℝ) *
        (polyHeight P : ℝ) ^ (-(2 * (n : ℝ) * ((n : ℝ) + 3 / 2) ^ 2 * (padicExpE τ n : ℝ))) *
        (polyHeight P : ℝ) ^ (-((n : ℝ) + 3 / 2)) := by
      rw [← Real.rpow_add hHP_pos, ← Real.rpow_add hHP_pos]
      congr 1
      unfold padicCExp
      ring
    rw [hc_def, hH_comb]
    have hmin_le : min ((padicQHigh τ p K0 : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))))
        ((padicK1 τ p n : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2)))) ≤
        (padicK1 τ p n : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) := min_le_right _ _
    have hc2n_pos := c2Padic_pos p n (n + 1)
    have hc2k2_pos := (c2Padic_pos p n (padicDeg τ p k₂)).le
    have hp1 : 0 ≤ (polyHeight P : ℝ) ^ (-1 : ℝ) := Real.rpow_nonneg hHP_pos.le _
    have hp2 : 0 ≤ (polyHeight P : ℝ) ^ (-(2 * (n : ℝ) * ((n : ℝ) + 3 / 2) ^ 2 * (padicExpE τ n : ℝ))) :=
      Real.rpow_nonneg hHP_pos.le _
    have hp3 : 0 ≤ (polyHeight P : ℝ) ^ (-((n : ℝ) + 3 / 2)) := Real.rpow_nonneg hHP_pos.le _
    have hK1r_pos : 0 ≤ (padicK1 τ p n : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) :=
      Real.rpow_nonneg hK1_pos.le _
    calc c2Padic p n (n + 1) *
          min ((padicQHigh τ p K0 : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))))
              ((padicK1 τ p n : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2)))) *
          ((polyHeight P : ℝ) ^ (-1 : ℝ) *
            (polyHeight P : ℝ) ^ (-(2 * (n : ℝ) * ((n : ℝ) + 3 / 2) ^ 2 * (padicExpE τ n : ℝ))) *
            (polyHeight P : ℝ) ^ (-((n : ℝ) + 3 / 2)))
        ≤ c2Padic p n (n + 1) *
          (padicK1 τ p n : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
          ((polyHeight P : ℝ) ^ (-1 : ℝ) *
            (polyHeight P : ℝ) ^ (-(2 * (n : ℝ) * ((n : ℝ) + 3 / 2) ^ 2 * (padicExpE τ n : ℝ))) *
            (polyHeight P : ℝ) ^ (-((n : ℝ) + 3 / 2))) := by
            gcongr
      _ = (c2Padic p n (n + 1) * (polyHeight P : ℝ) ^ (-1 : ℝ)) *
          ((padicK1 τ p n : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
            (polyHeight P : ℝ) ^ (-(2 * (n : ℝ) * ((n : ℝ) + 3 / 2) ^ 2 * (padicExpE τ n : ℝ)))) *
          (polyHeight P : ℝ) ^ (-((n : ℝ) + 3 / 2)) := by ring
      _ ≤ c2Padic p n (padicDeg τ p k₂) *
          (padicQ τ p ε k₂ : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
          (polyHeight P : ℝ) ^ (-((n : ℝ) + 3 / 2)) := by
            gcongr

/-- Helper: `k ↦ α_k^{(p)}(ε)` is injective because `‖Φ_p(ε) - α_k(ε)‖` is strictly decreasing. -/
lemma padicAlpha_injective (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) :
    Function.Injective (fun k => ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p])) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr hp1)
  have hanti : StrictAnti (fun k => ‖((padicPhi τ hτ p ε : ℤ_[p]) : ℚ_[p]) -
      ((padicAlpha τ p ε k : ℤ_[p]) : ℚ_[p])‖) := by
    refine strictAnti_nat_of_succ_lt fun k => ?_
    rw [(lemma_6_1_iii τ hτ p ε (k + 1)).2.1, (lemma_6_1_iii τ hτ p ε k).2.1]
    have hhi := (lemma_6_1_ii τ hτ p ε (k + 1)).2.2.1
    have hlo := (lemma_6_1_ii τ hτ p ε k).2.1
    have hstep := (lemma_6_1_ii τ hτ p ε (k + 1)).1
    exact lt_of_le_of_lt hhi (lt_of_lt_of_le
      (pow_lt_pow_right_of_lt_one₀ (by positivity) hinv_lt1 (by omega)) hlo)
  intro k₁ k₂ heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hanti hlt; dsimp only at heq this; rw [heq] at this; exact lt_irrefl _ this
  · have := hanti hgt; dsimp only at heq this; rw [heq] at this; exact lt_irrefl _ this

/-- **Theorem 1.3 (Effective p-adic Mahler T-numbers)**:
For every prime `p` and every sequence `(τ_d)_{d ≥ 2}` with `τ_d ≥ 4 d^2`, there exist a
continuous injection `Φ_p : {0, 1}^ℕ → ℤ_p`, uniform effective p-adic transcendence measures
`(c_n^{(p)}, C_n^{(p)})`, and explicit integer approximants `b_M(ε)` such that every
`ξ = Φ_p(ε)` is a p-adic Mahler T-number with `w_d(ξ) ≥ w_d^*(ξ) ≥ τ_d - 1` for all `d ≥ 2`. -/
theorem theorem_1_3 (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] :
    ∃ (Φp : (ℕ → Bool) → ℤ_[p]) (cp Cp : ℕ → ℝ) (b : (ℕ → Bool) → ℕ → ℤ),
      Continuous Φp ∧ Function.Injective Φp ∧
      (∀ n ≥ 1, 0 < cp n ∧ 0 < Cp n) ∧
      (∀ ε M, 1 ≤ M → ‖((Φp ε : ℤ_[p]) : ℚ_[p]) - (b ε M : ℚ_[p])‖ < (p : ℝ)⁻¹ ^ M) ∧
      (∀ ε,
        IsPadicTNumber p ((Φp ε : ℤ_[p]) : ℚ_[p]) ∧
        (∀ d ≥ 2, ((τ d - 1 : ℕ) : EReal) ≤ padicKoksmaWStar p ((Φp ε : ℤ_[p]) : ℚ_[p]) d ∧
                  padicKoksmaWStar p ((Φp ε : ℤ_[p]) : ℚ_[p]) d ≤ padicMahlerW p ((Φp ε : ℤ_[p]) : ℚ_[p]) d) ∧
        (∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
          cp n * (polyHeight P : ℝ) ^ (-Cp n) ≤ ‖Polynomial.aeval ((Φp ε : ℤ_[p]) : ℚ_[p]) P‖)) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  let τ' := padicTauTilde τ
  have hτ' : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ' d := fun d hd => padicTauTilde_ge_four_sq τ hτ hd
  have hτ'_mono : ∀ d₁ d₂, 2 ≤ d₁ → d₁ ≤ d₂ → τ' d₁ ≤ τ' d₂ := fun _ _ _ h => padicTauTilde_mono τ h
  refine ⟨padicPhi τ' hτ' p, padicCConst τ' hτ' p, padicCExp τ',
    fun ε M => padicA τ' p ε M,
    padicPhi_continuous τ' hτ' p,
    padicPhi_injective τ' hτ' p,
    fun n hn => ⟨padicCConst_pos τ' hτ' p hn, padicCExp_pos τ' hτ' hn⟩,
    fun ε M hM => lemma_6_2_iv_approx τ' hτ' p ε M hM,
    ?_⟩
  intro ε
  have hmeas : ∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
      padicCConst τ' hτ' p n * (polyHeight P : ℝ) ^ (-padicCExp τ' n) ≤
        ‖Polynomial.aeval ((padicPhi τ' hτ' p ε : ℤ_[p]) : ℚ_[p]) P‖ :=
    fun n hn P hP0 hPdeg => proposition_6_5 τ' hτ' hτ'_mono p ε hn P hP0 hPdeg
  have htrans : ∀ d ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ d →
      Polynomial.aeval ((padicPhi τ' hτ' p ε : ℤ_[p]) : ℚ_[p]) P ≠ 0 := by
    intro d hd P hP0 hPdeg hzero
    have hm := hmeas d hd P hP0 hPdeg
    rw [hzero, norm_zero] at hm
    have hc := padicCConst_pos τ' hτ' p hd
    have hH_pos : (0 : ℝ) < (polyHeight P : ℝ) := by
      exact_mod_cast EffectiveMahlerTNumbers.polyHeight_pos_of_ne_zero hP0
    have hrp := Real.rpow_pos_of_pos hH_pos (-padicCExp τ' d)
    linarith [mul_pos hc hrp]
  have hw_bounds : ∀ d ≥ 2,
      ((τ d - 1 : ℕ) : EReal) ≤ padicKoksmaWStar p ((padicPhi τ' hτ' p ε : ℤ_[p]) : ℚ_[p]) d ∧
      padicKoksmaWStar p ((padicPhi τ' hτ' p ε : ℤ_[p]) : ℚ_[p]) d ≤
        padicMahlerW p ((padicPhi τ' hτ' p ε : ℤ_[p]) : ℚ_[p]) d := by
    intro d hd
    refine ⟨?_, padicKoksmaWStar_le_padicMahlerW p (padicPhi τ' hτ' p ε) d (htrans d (by omega))⟩
    apply le_sSup
    refine ⟨((τ d - 1 : ℕ) : ℝ), rfl, ?_⟩
    have hinf_k : { k : ℕ | padicDeg τ' p k = d }.Infinite := by
      rw [Set.infinite_iff_exists_gt]
      intro K
      rcases padicDeg_frequently_eq τ' hτ' p hd (K + 1) with ⟨k, hk, hdk⟩
      exact ⟨k, hdk, by omega⟩
    have hinf_img : ((fun k => ((padicAlpha τ' p ε k : ℤ_[p]) : ℚ_[p])) ''
        { k : ℕ | padicDeg τ' p k = d }).Infinite :=
      hinf_k.image (padicAlpha_injective τ' hτ' p ε).injOn
    refine hinf_img.mono ?_
    rintro _ ⟨k, hdk, rfl⟩
    have h61 := lemma_6_1_i τ' hτ' p ε k
    have h61iii := lemma_6_1_iii τ' hτ' p ε k
    refine ⟨padicF τ' p ε k, h61.2.2.2.2.1, by rw [h61.2.2.2.1, hdk], h61iii.1, ?_⟩
    have hH_eq : padicH τ' p ε k = polyHeight (padicF τ' p ε k) := by cases k <;> rfl
    have hH_ge1 : (1 : ℝ) ≤ (polyHeight (padicF τ' p ε k) : ℝ) := by
      have hqpos : 1 ≤ padicQ τ' p ε k := pow_pos hp.pos _
      rw [← hH_eq]
      exact_mod_cast le_trans (Nat.one_le_pow _ _ hqpos) h61.2.2.2.2.2.2.2.2.1
    have hH_pos : (0 : ℝ) < (polyHeight (padicF τ' p ε k) : ℝ) := lt_of_lt_of_le zero_lt_one hH_ge1
    have hτd1 : 1 ≤ τ d := by have := hτ d hd; nlinarith
    have hexp_eq : -((τ d - 1 : ℕ) : ℝ) - 1 = -(τ d : ℝ) := by
      have hcast : ((τ d - 1 : ℕ) : ℝ) = (τ d : ℝ) - 1 := by
        rw [Nat.cast_sub hτd1, Nat.cast_one]
      linarith
    rw [hexp_eq]
    have hτ_le : (τ d : ℝ) ≤ (τ' d : ℝ) := by exact_mod_cast padicTauTilde_ge_self τ hd
    have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr hp1)
    have hpow_le : (polyHeight (padicF τ' p ε k) : ℝ) ^ (-(τ' d : ℝ)) ≤
        (polyHeight (padicF τ' p ε k) : ℝ) ^ (-(τ d : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hH_ge1 (by linarith)
    have hpow_pos : (0 : ℝ) < (polyHeight (padicF τ' p ε k) : ℝ) ^ (-(τ' d : ℝ)) :=
      Real.rpow_pos_of_pos hH_pos _
    have hdist : ‖((padicPhi τ' hτ' p ε : ℤ_[p]) : ℚ_[p]) -
        ((padicAlpha τ' p ε k : ℤ_[p]) : ℚ_[p])‖ ≤
        (p : ℝ)⁻¹ * (polyHeight (padicF τ' p ε k) : ℝ) ^ (-(τ' d : ℝ)) := by
      have := h61iii.2.2
      rw [hdk, hH_eq] at this
      exact this
    exact lt_of_le_of_lt hdist (lt_of_lt_of_le (by nlinarith) hpow_le)
  refine ⟨⟨?_, ?_⟩, hw_bounds, hmeas⟩
  · intro n hn
    exact padicMahlerW_lt_top_of_measure p ((padicPhi τ' hτ' p ε : ℤ_[p]) : ℚ_[p]) n
      (padicCConst τ' hτ' p n) (padicCExp τ' n)
      (padicCConst_pos τ' hτ' p hn) (le_of_lt (padicCExp_pos τ' hτ' hn))
      (hmeas n hn)
  · intro M N
    set n := max (max N 2) (Nat.ceil M + 1)
    have hnN : N ≤ n := le_trans (le_max_left N 2) (le_max_left _ _)
    have hn2 : 2 ≤ n := le_trans (le_max_right N 2) (le_max_left _ _)
    have hnM : Nat.ceil M + 1 ≤ n := le_max_right _ _
    refine ⟨n, hnN, by omega, ?_⟩
    have hw := hw_bounds n hn2
    have hMn_le : (M * (n : ℝ) : ℝ) ≤ ((τ n - 1 : ℕ) : ℝ) := by
      have hM_le : M ≤ (n : ℝ) := le_trans (Nat.le_ceil M) (by exact_mod_cast (by omega : Nat.ceil M ≤ n))
      have hτn : 4 * n ^ 2 ≤ τ n := hτ n hn2
      have hτn1 : 1 ≤ τ n := by nlinarith
      have hnat1 : n * n + 1 ≤ τ n := by nlinarith
      have hnat : n * n ≤ τ n - 1 := by omega
      have hnatR : (n : ℝ) * (n : ℝ) ≤ ((τ n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hcoe : ((M * (n : ℝ) : ℝ) : EReal) ≤ ((τ n - 1 : ℕ) : EReal) := by
      exact_mod_cast hMn_le
    exact le_trans hcoe (le_trans hw.1 hw.2)

end EffectiveMahlerTNumbers
