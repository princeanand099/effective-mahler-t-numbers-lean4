import ChallengeDefs
import EffectiveMahlerTNumbers.Section2Translates
import EffectiveMahlerTNumbers.Section3HermitePade
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Sections 4 and 5: Archimedean Epoch-Gated Dyadic Tree, Real and Complex T-Numbers

This file formalizes Sections 4 and 5 of
*Effective Constructions of Real, Complex, and p-Adic Mahler T-Numbers* (Prince Anand, 2026):
1. Subsection 4.1: Generators `archM`, `archEta`, constants `c2Arch`, gating thresholds `archT`,
   and uniform height envelopes `archEnv`.
2. Subsection 4.3: Epoch termination, bounded gaps, and gating bound (Lemma 4.2).
3. Subsection 4.2 & 4.4: Dyadic tree of approximants `archTreeNode`, Lemma 4.1, and explicit
   rational approximants (Lemma 4.3(ii)).
4. Subsections 5.1–5.3: Height cutoffs `archB`, Lemma 5.1, Proposition 5.2, Proposition 5.3.
5. Subsection 5.4: Theorem 1.1 and Corollary 1.2(i)–(ii) (`theorem_1_1_and_cor_1_2`).
-/

namespace EffectiveMahlerTNumbers

open Polynomial Filter
open scoped Topology BigOperators

/-! ## Part 1: Subsection 4.1 — Generators, Gating Thresholds, and Uniform Height Envelopes -/

/-- Natural-number version of `padeC n d = 16 * (64 * d^3 * 256^d)^n`. -/
def padeCNat (n d : ℕ) : ℕ :=
  16 * (64 * d ^ 3 * 256 ^ d) ^ n

lemma padeCNat_cast (n d : ℕ) : (padeCNat n d : ℝ) = padeC n d := by
  unfold padeCNat padeC
  push_cast
  ring

lemma padeCNat_ge_16 (n d : ℕ) (hd : 1 ≤ d) : 16 ≤ padeCNat n d := by
  unfold padeCNat
  have h1 : 1 ≤ 64 * d ^ 3 * 256 ^ d := by
    have : 1 ≤ d ^ 3 := one_le_pow₀ hd
    have : 1 ≤ 256 ^ d := one_le_pow₀ (by norm_num)
    nlinarith
  have h2 : 1 ≤ (64 * d ^ 3 * 256 ^ d) ^ n := one_le_pow₀ h1
  omega

lemma padeCNat_mono_left {n₁ n₂ d : ℕ} (hd : 1 ≤ d) (h : n₁ ≤ n₂) :
    padeCNat n₁ d ≤ padeCNat n₂ d := by
  unfold padeCNat
  have h1 : 1 ≤ 64 * d ^ 3 * 256 ^ d := by
    have : 1 ≤ d ^ 3 := one_le_pow₀ hd
    have : 1 ≤ 256 ^ d := one_le_pow₀ (by norm_num)
    nlinarith
  exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right h1 h)

/-- Archimedean generator parameter `m_d := 4 * C(d - 1, d)^(2 * d^2) + 2` from (4.1). -/
def archM (d : ℕ) : ℕ :=
  4 * (padeCNat (d - 1) d) ^ (2 * d ^ 2) + 2

lemma archM_mod_four (d : ℕ) : archM d % 4 = 2 := by
  unfold archM
  omega

lemma archM_ge_two (d : ℕ) : 2 ≤ archM d := by
  unfold archM
  omega

lemma archM_ge_66 {d : ℕ} (hd : 2 ≤ d) : 66 ≤ archM d := by
  unfold archM
  have h1 : 16 ≤ padeCNat (d - 1) d := padeCNat_ge_16 (d - 1) d (by omega)
  have h2 : 1 ≤ 2 * d ^ 2 := by nlinarith
  have h3 : 16 ≤ (padeCNat (d - 1) d) ^ (2 * d ^ 2) := by
    calc 16 = 16 ^ 1 := (pow_one 16).symm
      _ ≤ (padeCNat (d - 1) d) ^ 1 := Nat.pow_le_pow_left h1 1
      _ ≤ (padeCNat (d - 1) d) ^ (2 * d ^ 2) := Nat.pow_le_pow_right (by omega) h2
  omega

lemma padeC_pow_le_archM {d n : ℕ} (hd : 2 ≤ d) (hnd : n < d) :
    padeC n d ^ (2 * n ^ 2 + 3 * n) ≤ (archM d : ℝ) := by
  rw [← padeCNat_cast]
  have h1 : padeCNat n d ≤ padeCNat (d - 1) d := padeCNat_mono_left (by omega) (by omega)
  have h2 : 2 * n ^ 2 + 3 * n ≤ 2 * d ^ 2 := by
    have hn : n + 1 ≤ d := hnd
    nlinarith
  have h3 : (padeCNat n d) ^ (2 * n ^ 2 + 3 * n) ≤ (padeCNat (d - 1) d) ^ (2 * d ^ 2) := by
    calc (padeCNat n d) ^ (2 * n ^ 2 + 3 * n)
        ≤ (padeCNat (d - 1) d) ^ (2 * n ^ 2 + 3 * n) := Nat.pow_le_pow_left h1 _
      _ ≤ (padeCNat (d - 1) d) ^ (2 * d ^ 2) :=
          Nat.pow_le_pow_right (by have := padeCNat_ge_16 (d - 1) d (by omega); omega) h2
  have h4 : (padeCNat n d) ^ (2 * n ^ 2 + 3 * n) ≤ archM d := by
    unfold archM
    omega
  exact_mod_cast h4

/-- Archimedean algebraic generator `η_d := (1 + 1 / m_d)^(1 / d)` from (4.1). -/
noncomputable def archEta (d : ℕ) : ℝ :=
  realBinomRoot d (archM d)

lemma one_lt_archEta {d : ℕ} (hd : 2 ≤ d) : 1 < archEta d := by
  unfold archEta realBinomRoot
  have hm : (0 : ℝ) < (archM d : ℝ) := by exact_mod_cast (show 0 < archM d by have := archM_ge_two d; omega)
  have hbase : (1 : ℝ) < 1 + 1 / (archM d : ℝ) := by
    have : (0 : ℝ) < 1 / (archM d : ℝ) := div_pos one_pos hm
    linarith
  have hexp : (0 : ℝ) < 1 / (d : ℝ) := div_pos one_pos (by exact_mod_cast (by omega : 0 < d))
  exact Real.one_lt_rpow hbase hexp

lemma archEta_lt_three_halves {d : ℕ} (hd : 2 ≤ d) : archEta d < 3 / 2 := by
  unfold archEta realBinomRoot
  have hm66 : (66 : ℝ) ≤ (archM d : ℝ) := by exact_mod_cast archM_ge_66 hd
  have hbase_lt : 1 + 1 / (archM d : ℝ) < 3 / 2 := by
    have : 1 / (archM d : ℝ) ≤ 1 / 66 := one_div_le_one_div_of_le (by norm_num) hm66
    linarith
  have hbase_ge1 : (1 : ℝ) ≤ 1 + 1 / (archM d : ℝ) := by
    have : (0 : ℝ) ≤ 1 / (archM d : ℝ) := by positivity
    linarith
  have hexp_le1 : (1 : ℝ) / (d : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (by omega : 0 < d))]
    exact_mod_cast (by omega : 1 ≤ d)
  calc (1 + 1 / (archM d : ℝ)) ^ ((1 : ℝ) / (d : ℝ))
      ≤ (1 + 1 / (archM d : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le1
    _ = 1 + 1 / (archM d : ℝ) := Real.rpow_one _
    _ < 3 / 2 := hbase_lt

/-- Translated archimedean constant `c_2(n, d) := c_1(n, m_d) * 4^{-(n+1)(n+1/2)}` from (4.3). -/
noncomputable def c2Arch (n d : ℕ) : ℝ :=
  c1Arch n (archM d) * (4 : ℝ) ^ (-(((n : ℝ) + 1) * ((n : ℝ) + 1 / 2)))

lemma c1Arch_pos (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) : 0 < c1Arch n m := by
  unfold c1Arch
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hf : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  positivity

lemma c1Arch_lt_one (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) : c1Arch n m < 1 := by
  unfold c1Arch
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hf : (1 : ℝ) ≤ (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hbase : (1 : ℝ) ≤ 2 * (n : ℝ) * (Nat.factorial n : ℝ) * (m : ℝ) := by
    have h12 : (1 : ℝ) ≤ 2 * (n : ℝ) * (Nat.factorial n : ℝ) := by nlinarith
    nlinarith
  have hpow : (1 : ℝ) ≤ (2 * (n : ℝ) * (Nat.factorial n : ℝ) * (m : ℝ)) ^ ((n : ℝ) + 1 / 2) :=
    Real.one_le_rpow hbase (by positivity)
  have hden : (1 : ℝ) < (2 : ℝ) * (Nat.factorial n : ℝ) *
      (2 * (n : ℝ) * (Nat.factorial n : ℝ) * (m : ℝ)) ^ ((n : ℝ) + 1 / 2) := by nlinarith
  exact inv_lt_one_of_one_lt₀ hden

lemma c2Arch_pos (n d : ℕ) (hn : 1 ≤ n) : 0 < c2Arch n d := by
  unfold c2Arch
  have h1 : 0 < c1Arch n (archM d) := c1Arch_pos n (archM d) hn (by have := archM_ge_two d; omega)
  positivity

lemma c2Arch_lt_one (n d : ℕ) (hn : 1 ≤ n) : c2Arch n d < 1 := by
  unfold c2Arch
  have h1 : c1Arch n (archM d) < 1 := c1Arch_lt_one n (archM d) hn (by have := archM_ge_two d; omega)
  have h2 : (4 : ℝ) ^ (-(((n : ℝ) + 1) * ((n : ℝ) + 1 / 2))) ≤ 1 := by
    calc (4 : ℝ) ^ (-(((n : ℝ) + 1) * ((n : ℝ) + 1 / 2)))
        ≤ (4 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      _ = 1 := Real.rpow_zero _
  have h1pos : 0 < c1Arch n (archM d) := c1Arch_pos n (archM d) hn (by have := archM_ge_two d; omega)
  nlinarith

/-- Explicit computable natural-number upper bound on `(c2Arch n d)⁻¹`. -/
def c2ArchInvNat (n d : ℕ) : ℕ :=
  2 * n.factorial * (2 * max 1 n * n.factorial * archM d) ^ (n + 1) * 2 ^ ((n + 1) * (2 * n + 1))

lemma c2ArchInvNat_pos (n d : ℕ) : 1 ≤ c2ArchInvNat n d := by
  unfold c2ArchInvNat
  have hf : 0 < n.factorial := Nat.factorial_pos n
  have hm : 0 < archM d := by have := archM_ge_two d; omega
  have h1 : 0 < 2 * max 1 n := by omega
  have h2 : 0 < 2 * max 1 n * n.factorial * archM d := Nat.mul_pos (Nat.mul_pos h1 hf) hm
  have h3 : 0 < (2 * max 1 n * n.factorial * archM d) ^ (n + 1) := Nat.pow_pos h2
  have h4 : 0 < 2 ^ ((n + 1) * (2 * n + 1)) := Nat.two_pow_pos _
  exact Nat.mul_pos (Nat.mul_pos (by omega) h3) h4

lemma c2Arch_inv_le_c2ArchInvNat (n d : ℕ) (hn : 1 ≤ n) :
    (c2Arch n d)⁻¹ ≤ (c2ArchInvNat n d : ℝ) := by
  unfold c2Arch c1Arch c2ArchInvNat
  rw [Nat.max_eq_right hn]
  rw [mul_inv, inv_inv, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), inv_inv]
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hf : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hm : (2 : ℝ) ≤ (archM d : ℝ) := by exact_mod_cast archM_ge_two d
  have hbase : (1 : ℝ) ≤ 2 * (n : ℝ) * (n.factorial : ℝ) * (archM d : ℝ) := by
    have h12 : (1 : ℝ) ≤ 2 * (n : ℝ) * (n.factorial : ℝ) := by nlinarith
    nlinarith
  have hpow1 :
      (2 * (n : ℝ) * (n.factorial : ℝ) * (archM d : ℝ)) ^ ((n : ℝ) + 1 / 2) ≤
        (2 * (n : ℝ) * (n.factorial : ℝ) * (archM d : ℝ)) ^ (n + 1) := by
    rw [← Real.rpow_natCast (2 * (n : ℝ) * (n.factorial : ℝ) * (archM d : ℝ)) (n + 1)]
    apply Real.rpow_le_rpow_of_exponent_le hbase
    push_cast
    linarith
  have hpow4 :
      (4 : ℝ) ^ (((n : ℝ) + 1) * ((n : ℝ) + 1 / 2)) =
        (2 : ℝ) ^ ((n + 1) * (2 * n + 1)) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [hpow4]
  push_cast
  have hfac_nonneg : (0 : ℝ) ≤ 2 * (n.factorial : ℝ) := by positivity
  have h2pow_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ ((n + 1) * (2 * n + 1)) := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 hfac_nonneg) h2pow_nonneg

/-- Exact integer inverse square `c_1(n, m)^{-2} = 4 (n!)^2 (2 n n! m)^{2n + 1}` from (1.2). -/
def c1ArchInvSq (n m : ℕ) : ℕ :=
  4 * (n.factorial) ^ 2 * (2 * n * n.factorial * m) ^ (2 * n + 1)

/-- Exact integer inverse square `c_2(n, d)^{-2} = c_1(n, m_d)^{-2} * 4^{(n + 1)(2n + 1)}` from (4.3). -/
def c2ArchInvSq (n d : ℕ) : ℕ :=
  c1ArchInvSq n (archM d) * 4 ^ ((n + 1) * (2 * n + 1))

lemma c1ArchInvSq_pos {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) : 1 ≤ c1ArchInvSq n m := by
  unfold c1ArchInvSq
  have hf : 0 < n.factorial := Nat.factorial_pos n
  exact Nat.succ_le_of_lt (by positivity)

lemma c2ArchInvSq_pos {n : ℕ} (hn : 1 ≤ n) (d : ℕ) : 1 ≤ c2ArchInvSq n d := by
  unfold c2ArchInvSq
  have h1 : 0 < c1ArchInvSq n (archM d) := c1ArchInvSq_pos hn (by have := archM_ge_two d; omega)
  exact Nat.succ_le_of_lt (by positivity)

lemma c1Arch_inv_sq_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ((c1Arch n m)⁻¹) ^ 2 = (c1ArchInvSq n m : ℝ) := by
  unfold c1Arch c1ArchInvSq
  rw [inv_inv, mul_pow]
  have hbase : (0 : ℝ) ≤ 2 * (n : ℝ) * (n.factorial : ℝ) * (m : ℝ) := by positivity
  rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hbase]
  have hexp : ((n : ℝ) + 1 / 2) * (2 : ℕ) = ((2 * n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast]
  push_cast
  ring

lemma c2Arch_inv_sq_eq {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    ((c2Arch n d)⁻¹) ^ 2 = (c2ArchInvSq n d : ℝ) := by
  unfold c2Arch c2ArchInvSq
  rw [mul_inv, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), inv_inv, mul_pow,
    c1Arch_inv_sq_eq hn (by have := archM_ge_two d; omega)]
  rw [← Real.rpow_natCast ((4 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
  have hexp : ((n : ℝ) + 1) * ((n : ℝ) + 1 / 2) * (2 : ℕ) = (((n + 1) * (2 * n + 1) : ℕ) : ℝ) := by
    push_cast; ring
  rw [hexp, Real.rpow_natCast]
  push_cast
  ring

lemma archTTerm_exists {t2 : ℕ} (ht2 : 1 ≤ t2) (D n : ℕ) :
    ∃ K : ℕ, (4 * D ^ 4 * 4 ^ D * c2ArchInvSq n D) ^ (D + 2) ≤ K ^ t2 :=
  ⟨(4 * D ^ 4 * 4 ^ D * c2ArchInvSq n D) ^ (D + 2), Nat.le_self_pow (by omega) _⟩

/-- Exact ceiling `⌈(2 D^2 2^D / c_2(n, D))^{2(D + 2) / t_2}⌉` via exact integer powering. -/
def archTTerm (t2 D n : ℕ) : ℕ :=
  if ht2 : 1 ≤ t2 then Nat.find (archTTerm_exists ht2 D n) else 2

lemma archTTerm_eq_ceil {t2 D n : ℕ} (ht2 : 1 ≤ t2) (hn : 1 ≤ n) :
    archTTerm t2 D n =
      Nat.ceil ((2 * (D : ℝ) ^ 2 * (2 : ℝ) ^ D / c2Arch n D) ^
        (2 * ((D : ℝ) + 2) / (t2 : ℝ))) := by
  have hc2_pos : 0 < c2Arch n D := c2Arch_pos n D hn
  have ht2_pos : (0 : ℝ) < (t2 : ℝ) := by exact_mod_cast (by omega : 0 < t2)
  set X : ℝ := 2 * (D : ℝ) ^ 2 * (2 : ℝ) ^ D / c2Arch n D
  have hX_nonneg : 0 ≤ X := by positivity
  have hX_sq : X ^ 2 = ((4 * D ^ 4 * 4 ^ D * c2ArchInvSq n D : ℕ) : ℝ) := by
    change (2 * (D : ℝ) ^ 2 * (2 : ℝ) ^ D / c2Arch n D) ^ 2 = _
    rw [div_eq_mul_inv, mul_pow, c2Arch_inv_sq_eq hn D]
    push_cast
    rw [show (4 : ℝ) ^ D = ((2 : ℝ) ^ D) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    ring
  have hiff : ∀ K : ℕ,
      (4 * D ^ 4 * 4 ^ D * c2ArchInvSq n D) ^ (D + 2) ≤ K ^ t2 ↔
        X ^ (2 * ((D : ℝ) + 2) / (t2 : ℝ)) ≤ (K : ℝ) := by
    intro K
    rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hX_nonneg _) (Nat.cast_nonneg K) ht2_pos,
      ← Real.rpow_mul hX_nonneg, div_mul_cancel₀ _ ht2_pos.ne',
      show (2 * ((D : ℝ) + 2)) = ((2 * (D + 2) : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, Real.rpow_natCast, pow_mul, hX_sq]
    exact_mod_cast Iff.rfl
  unfold archTTerm
  rw [dif_pos ht2]
  apply le_antisymm
  · exact Nat.find_min' _ ((hiff _).mpr (Nat.le_ceil _))
  · exact Nat.ceil_le.mpr ((hiff _).mp (Nat.find_spec (archTTerm_exists ht2 D n)))

/-- Exact epoch gating threshold `T(D)` from (4.4) (equal to `exactArchT τ D` for `D ≥ 3`, `τ 2 ≥ 1`). -/
def archT (τ : ℕ → ℕ) (D : ℕ) : ℕ :=
  max 2 ((Finset.Ico 1 D).sup (archTTerm (τ 2) D))

lemma two_le_archT (τ : ℕ → ℕ) (D : ℕ) : 2 ≤ archT τ D := le_max_left _ _

lemma archT_eq_exactArchT {τ : ℕ → ℕ} (hτ2 : 1 ≤ τ 2) {D : ℕ} (hD : 3 ≤ D) :
    archT τ D = exactArchT τ D := by
  have hc2_eq : ∀ n d, c2Arch n d = exactC2Arch n d := fun _ _ => rfl
  have hsup : (Finset.Ico 1 D).sup (archTTerm (τ 2) D) = exactArchT τ D := by
    unfold exactArchT
    refine Finset.sup_congr rfl fun n hn => ?_
    simpa [hc2_eq] using archTTerm_eq_ceil hτ2 (Finset.mem_Ico.mp hn).1
  have hge2 : 2 ≤ exactArchT τ D := by
    have hmem : 1 ∈ Finset.Ico 1 D := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hc2_pos : 0 < exactC2Arch 1 D := c2Arch_pos 1 D le_rfl
    have hc2_lt1 : exactC2Arch 1 D < 1 := c2Arch_lt_one 1 D le_rfl
    have hD_ge3 : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have h2D_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
    have hbase : (1 : ℝ) < 2 * (D : ℝ) ^ 2 * (2 : ℝ) ^ D / exactC2Arch 1 D := by
      rw [one_lt_div hc2_pos]
      nlinarith
    have hexp : (0 : ℝ) < 2 * ((D : ℝ) + 2) / (τ 2 : ℝ) := by
      have : (0 : ℝ) < (τ 2 : ℝ) := by exact_mod_cast (by omega : 0 < τ 2)
      positivity
    have hrpow : (1 : ℝ) < (2 * (D : ℝ) ^ 2 * (2 : ℝ) ^ D / exactC2Arch 1 D) ^
        (2 * ((D : ℝ) + 2) / (τ 2 : ℝ)) := Real.one_lt_rpow hbase hexp
    have hceil : 1 < Nat.ceil ((2 * (D : ℝ) ^ 2 * (2 : ℝ) ^ D / exactC2Arch 1 D) ^
        (2 * ((D : ℝ) + 2) / (τ 2 : ℝ))) := Nat.lt_ceil.mpr (by simpa using hrpow)
    exact le_trans (by omega) (Finset.le_sup (f := fun n =>
      Nat.ceil ((2 * (D : ℝ) ^ 2 * (2 : ℝ) ^ D / exactC2Arch n D) ^
        (2 * ((D : ℝ) + 2) / (τ 2 : ℝ)))) hmem)
  unfold archT
  rw [hsup, Nat.max_eq_right hge2]

/-- Inequality (4.5) for the epoch gating threshold `T(D)`. -/
lemma archT_spec {τ : ℕ → ℕ} (hτ2 : 16 ≤ τ 2) {D n : ℕ} (hD : 3 ≤ D) (hn1 : 1 ≤ n) (hnD : n < D) :
    2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n / c2Arch n D ≤
      (archT τ D : ℝ) ^ ((τ 2 : ℝ) / (2 * ((D : ℝ) + 2))) ∧
    (archT τ D : ℝ) ^ ((τ 2 : ℝ) / (2 * ((D : ℝ) + 2))) ≤
      (archT τ D : ℝ) ^ ((τ 2 : ℝ) / (2 * ((n : ℝ) + 3 / 2))) ∧
    (c2Arch n D)⁻¹ < (archT τ D : ℝ) ^ ((τ 2 : ℝ) / (2 * ((n : ℝ) + 3 / 2))) := by
  have hc2_pos : 0 < c2Arch n D := c2Arch_pos n D hn1
  have hτ2_pos : (0 : ℝ) < (τ 2 : ℝ) := by exact_mod_cast (by omega : 0 < τ 2)
  have hD2_pos : (0 : ℝ) < 2 * ((D : ℝ) + 2) := by positivity
  have hn32_pos : (0 : ℝ) < 2 * ((n : ℝ) + 3 / 2) := by positivity
  set X : ℝ := 2 * (D : ℝ) ^ 2 * (2 : ℝ) ^ D / c2Arch n D
  have hX_pos : 0 < X := by positivity
  have hterm_le : archTTerm (τ 2) D n ≤ archT τ D :=
    le_trans (Finset.le_sup (f := archTTerm (τ 2) D) (Finset.mem_Ico.mpr ⟨hn1, hnD⟩)) (le_max_right _ _)
  have hT_ge : X ^ ((2 * ((D : ℝ) + 2)) / (τ 2 : ℝ)) ≤ (archT τ D : ℝ) := by
    rw [archTTerm_eq_ceil (by omega) hn1] at hterm_le
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hterm_le)
  have h1 : X ≤ (archT τ D : ℝ) ^ ((τ 2 : ℝ) / (2 * ((D : ℝ) + 2))) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hX_pos.le _) hT_ge (div_nonneg hτ2_pos.le hD2_pos.le)
    rw [← Real.rpow_mul hX_pos.le] at hpow
    have hmul : 2 * ((D : ℝ) + 2) / (τ 2 : ℝ) * ((τ 2 : ℝ) / (2 * ((D : ℝ) + 2))) = 1 := by field_simp
    rwa [hmul, Real.rpow_one] at hpow
  have hnum_le : 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n ≤ 2 * (D : ℝ) ^ 2 * (2 : ℝ) ^ D := by
    have hnD_r : (n : ℝ) ≤ (D : ℝ) := by exact_mod_cast hnD.le
    have hsq : (n : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by nlinarith
    have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ D := pow_le_pow_right₀ (by norm_num) hnD.le
    have h2n_pos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    nlinarith
  have hpart1 : 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n / c2Arch n D ≤
      (archT τ D : ℝ) ^ ((τ 2 : ℝ) / (2 * ((D : ℝ) + 2))) :=
    le_trans (div_le_div_of_nonneg_right hnum_le hc2_pos.le) h1
  have hT1 : (1 : ℝ) ≤ (archT τ D : ℝ) :=
    by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) (two_le_archT τ D)
  have hexp_le : (τ 2 : ℝ) / (2 * ((D : ℝ) + 2)) ≤ (τ 2 : ℝ) / (2 * ((n : ℝ) + 3 / 2)) := by
    apply div_le_div_of_nonneg_left hτ2_pos.le hn32_pos
    have : (n : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast hnD
    linarith
  have hpart2 : (archT τ D : ℝ) ^ ((τ 2 : ℝ) / (2 * ((D : ℝ) + 2))) ≤
      (archT τ D : ℝ) ^ ((τ 2 : ℝ) / (2 * ((n : ℝ) + 3 / 2))) :=
    Real.rpow_le_rpow_of_exponent_le hT1 hexp_le
  have hpart3 : (c2Arch n D)⁻¹ < (archT τ D : ℝ) ^ ((τ 2 : ℝ) / (2 * ((n : ℝ) + 3 / 2))) := by
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn1
    have hgt1 : (1 : ℝ) < 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by nlinarith
    have hlt : (c2Arch n D)⁻¹ < 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n / c2Arch n D := by
      rw [inv_eq_one_div]
      exact div_lt_div_of_pos_right hgt1 hc2_pos
    exact lt_of_lt_of_le hlt (le_trans hpart1 hpart2)
  exact ⟨hpart1, hpart2, hpart3⟩

private lemma archE1_exists_aux (N m : ℕ) (hm : 1 ≤ m) :
    ∃ e : ℕ, 2 ≤ e ∧ N ≤ (m * (2 ^ e) ^ 2) ^ 8 := by
  refine ⟨N + 2, by omega, ?_⟩
  have h1 : N < 2 ^ (N + 2) := lt_trans (by omega) Nat.lt_two_pow_self
  have h2 : 2 ^ (N + 2) ≤ (2 ^ (N + 2)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h3 : (2 ^ (N + 2)) ^ 2 ≤ m * (2 ^ (N + 2)) ^ 2 :=
    Nat.le_mul_of_pos_left _ (by omega)
  have h4 : m * (2 ^ (N + 2)) ^ 2 ≤ (m * (2 ^ (N + 2)) ^ 2) ^ 8 :=
    Nat.le_self_pow (by norm_num) _
  exact le_trans (le_of_lt h1) (le_trans h2 (le_trans h3 h4))

lemma archE1_exists : ∃ e : ℕ, 2 ≤ e ∧ 16 * c2ArchInvSq 1 2 ≤ (archM 2 * (2 ^ e) ^ 2) ^ 8 :=
  archE1_exists_aux (16 * c2ArchInvSq 1 2) (archM 2) (by have := archM_ge_two 2; omega)

/-- Exact least starting dyadic exponent `e_1 ≥ 2` from Section 4.1. -/
def archE1 : ℕ := Nat.find archE1_exists

lemma archE1_pred_iff (e : ℕ) :
    16 * c2ArchInvSq 1 2 ≤ (archM 2 * (2 ^ e) ^ 2) ^ 8 ↔
      4 / c2Arch 1 2 ≤ ((archM 2 * (2 ^ e) ^ 2 : ℕ) : ℝ) ^ 4 := by
  have hc2_pos : 0 < c2Arch 1 2 := c2Arch_pos 1 2 le_rfl
  symm
  rw [← sq_le_sq₀ (by positivity) (by positivity), div_eq_mul_inv, mul_pow,
    c2Arch_inv_sq_eq le_rfl 2, ← pow_mul]
  norm_num
  exact_mod_cast Iff.rfl

lemma archE1_ge_two : 2 ≤ archE1 := (Nat.find_spec archE1_exists).1

lemma archE1_spec : 4 / c2Arch 1 2 ≤ ((archM 2 * (2 ^ archE1) ^ 2 : ℕ) : ℝ) ^ 4 :=
  (archE1_pred_iff archE1).mp (Nat.find_spec archE1_exists).2

lemma archE1_eq_exactArchE1 : archE1 = exactArchE1 := by
  have hne : { e : ℕ | 2 ≤ e ∧ 4 / exactC2Arch 1 2 ≤ ((exactArchM 2 * (2 ^ e) ^ 2 : ℕ) : ℝ) ^ 4 }.Nonempty :=
    ⟨archE1, archE1_ge_two, archE1_spec⟩
  apply le_antisymm
  · have hmem := Nat.sInf_mem hne
    exact Nat.find_min' archE1_exists ⟨hmem.1, (archE1_pred_iff _).mpr hmem.2⟩
  · exact Nat.sInf_le ⟨archE1_ge_two, archE1_spec⟩

attribute [irreducible] archE1

/-- State of the uniform epoch-gated height envelope at step `k` (0-indexed; `k = 0` is stage 1). -/
structure ArchEnvState where
  epoch : ℕ
  deg : ℕ
  qLow : ℕ
  qHigh : ℕ
  hLow : ℕ
  hHigh : ℕ

/-- Initial uniform height envelope state at `k = 0` (paper stage 1). -/
def archEnvInit : ArchEnvState where
  epoch := 2
  deg := 2
  qLow := 2 ^ archE1
  qHigh := 2 ^ archE1
  hLow := archM 2 * (2 ^ archE1) ^ 2
  hHigh := 2 * archM 2 * (4 * 2 ^ archE1) ^ 2

/-- One step of the epoch-gated uniform height envelope (4.6)–(4.7). -/
def archEnvStep (τ : ℕ → ℕ) (s : ArchEnvState) : ArchEnvState :=
  let nextEpoch :=
    if s.deg < s.epoch then s.epoch
    else if archT τ (s.epoch + 1) ≤ s.hLow then s.epoch + 1
    else s.epoch
  let nextDeg :=
    if s.deg < s.epoch then s.deg + 1 else 2
  let nextQLow := 32 * s.hLow ^ (τ s.deg)
  let nextQHigh := 64 * s.hHigh ^ (τ s.deg)
  { epoch := nextEpoch
    deg := nextDeg
    qLow := nextQLow
    qHigh := nextQHigh
    hLow := archM nextDeg * nextQLow ^ nextDeg
    hHigh := 2 * archM nextDeg * (4 * nextQHigh) ^ nextDeg }

/-- Uniform epoch-gated height envelope at 0-indexed step `k`. -/
def archEnv (τ : ℕ → ℕ) : ℕ → ArchEnvState
  | 0 => archEnvInit
  | k + 1 => archEnvStep τ (archEnv τ k)

/-! ## Part 2: Subsection 4.3 — Epoch Termination, Bounded Gaps, and Gating Bound (Lemma 4.2) -/

lemma archEnv_deg_bounds (τ : ℕ → ℕ) (k : ℕ) :
    2 ≤ (archEnv τ k).deg ∧ (archEnv τ k).deg ≤ (archEnv τ k).epoch := by
  induction k with
  | zero => simp [archEnv, archEnvInit]
  | succ k ih =>
    simp only [archEnv, archEnvStep]
    split_ifs <;> omega

lemma archEnv_epoch_mono_step (τ : ℕ → ℕ) (k : ℕ) :
    (archEnv τ k).epoch ≤ (archEnv τ (k + 1)).epoch := by
  simp only [archEnv, archEnvStep]
  split_ifs <;> omega

lemma archEnv_epoch_mono (τ : ℕ → ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (archEnv τ k₁).epoch ≤ (archEnv τ k₂).epoch := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (archEnv_epoch_mono_step τ _)

lemma archEnv_hLow_init_ge (τ : ℕ → ℕ) : 16 ≤ (archEnv τ 0).hLow := by
  simp only [archEnv, archEnvInit]
  have hm : 2 ≤ archM 2 := archM_ge_two 2
  have he : 4 ≤ 2 ^ archE1 := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ archE1 := Nat.pow_le_pow_right (by norm_num) archE1_ge_two
  nlinarith

lemma archEnv_hLow_pos (τ : ℕ → ℕ) (k : ℕ) : 1 ≤ (archEnv τ k).hLow := by
  induction k with
  | zero => have := archEnv_hLow_init_ge τ; omega
  | succ j ih =>
    simp only [archEnv, archEnvStep]
    set d' := if (archEnv τ j).deg < (archEnv τ j).epoch then (archEnv τ j).deg + 1 else 2
    have hm : 2 ≤ archM d' := archM_ge_two d'
    have hq : 1 ≤ 32 * (archEnv τ j).hLow ^ τ (archEnv τ j).deg := by
      have : 1 ≤ (archEnv τ j).hLow ^ τ (archEnv τ j).deg := one_le_pow₀ ih
      omega
    have hqp : 1 ≤ (32 * (archEnv τ j).hLow ^ τ (archEnv τ j).deg) ^ d' := one_le_pow₀ hq
    nlinarith

lemma archEnv_hLow_sq_lt_succ {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (k : ℕ) :
    (archEnv τ k).hLow ^ 2 < (archEnv τ (k + 1)).hLow := by
  have hd_cur : 2 ≤ (archEnv τ k).deg := (archEnv_deg_bounds τ k).1
  have hd_next : 2 ≤ (archEnv τ (k + 1)).deg := (archEnv_deg_bounds τ (k + 1)).1
  have hτ_ge16 : 16 ≤ τ (archEnv τ k).deg := by
    have := hτ _ hd_cur; nlinarith
  have h1 : 1 ≤ (archEnv τ k).hLow := archEnv_hLow_pos τ k
  simp only [archEnv, archEnvStep] at hd_next ⊢
  set H := (archEnv τ k).hLow
  set d' := if (archEnv τ k).deg < (archEnv τ k).epoch then (archEnv τ k).deg + 1 else 2
  have hm : 2 ≤ archM d' := archM_ge_two d'
  have hH_le : H ^ 2 ≤ H ^ τ (archEnv τ k).deg := Nat.pow_le_pow_right h1 (by omega)
  have hq_gt : H ^ 2 < 32 * H ^ τ (archEnv τ k).deg := by
    have hpos : 0 < H ^ 2 := pow_pos (by omega : 0 < H) 2
    nlinarith
  have hq_le_pow : 32 * H ^ τ (archEnv τ k).deg ≤ (32 * H ^ τ (archEnv τ k).deg) ^ d' :=
    Nat.le_self_pow (by omega) _
  nlinarith

lemma archEnv_hLow_ge_sixteen_pow {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (k : ℕ) :
    16 ^ (2 ^ k) ≤ (archEnv τ k).hLow := by
  induction k with
  | zero => simpa using archEnv_hLow_init_ge τ
  | succ k ih =>
    have hsq := archEnv_hLow_sq_lt_succ hτ k
    calc 16 ^ (2 ^ (k + 1)) = (16 ^ (2 ^ k)) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ (archEnv τ k).hLow ^ 2 := Nat.pow_le_pow_left ih 2
      _ ≤ (archEnv τ (k + 1)).hLow := hsq.le

lemma archEnv_hLow_strictMono {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) :
    StrictMono (fun k => (archEnv τ k).hLow) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have h1 : 16 ≤ (archEnv τ k).hLow := by
    have := archEnv_hLow_ge_sixteen_pow hτ k
    have h2 : 16 ≤ 16 ^ (2 ^ k) := Nat.le_self_pow (by positivity) 16
    omega
  have hsq := archEnv_hLow_sq_lt_succ hτ k
  nlinarith

/-- Gating invariant: whenever `3 ≤ D ≤ (archEnv τ k).epoch`, we have `archT τ D ≤ (archEnv τ k).hLow`. -/
lemma archEnv_gating_invariant {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (k : ℕ) :
    ∀ D, 3 ≤ D → D ≤ (archEnv τ k).epoch → archT τ D ≤ (archEnv τ k).hLow := by
  induction k with
  | zero =>
    intro D hD3 hD2
    simp [archEnv, archEnvInit] at hD2
    omega
  | succ k ih =>
    intro D hD3 hD_le
    have hLow_lt : (archEnv τ k).hLow < (archEnv τ (k + 1)).hLow :=
      archEnv_hLow_strictMono hτ (Nat.lt_succ_self k)
    simp only [archEnv, archEnvStep] at hD_le
    split_ifs at hD_le with hlt hgate
    · exact le_trans (ih D hD3 hD_le) hLow_lt.le
    · rcases Nat.eq_or_lt_of_le hD_le with rfl | hD_lt
      · exact le_trans hgate hLow_lt.le
      · exact le_trans (ih D hD3 (by omega)) hLow_lt.le
    · exact le_trans (ih D hD3 hD_le) hLow_lt.le

/-- Lemma 4.2(iii) at the uniform envelope level: if `(archEnv τ k).deg ≥ 3`, then `k ≥ 1` and
`archT τ (archEnv τ k).deg ≤ (archEnv τ (k - 1)).hLow`. -/
lemma lemma_4_2_iii_env {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) {k : ℕ}
    (hdeg : 3 ≤ (archEnv τ k).deg) :
    1 ≤ k ∧ archT τ (archEnv τ k).deg ≤ (archEnv τ (k - 1)).hLow := by
  cases k with
  | zero =>
    simp [archEnv, archEnvInit] at hdeg
  | succ k =>
    refine ⟨Nat.succ_pos k, ?_⟩
    simp only [Nat.add_sub_cancel]
    have hdeg_lt : (archEnv τ k).deg < (archEnv τ k).epoch := by
      simp only [archEnv, archEnvStep] at hdeg
      split_ifs at hdeg with hlt
      · exact hlt
      · omega
    have hepoch_eq : (archEnv τ (k + 1)).epoch = (archEnv τ k).epoch := by
      simp only [archEnv, archEnvStep, hdeg_lt, ↓reduceIte]
    have hle : (archEnv τ (k + 1)).deg ≤ (archEnv τ k).epoch := by
      rw [← hepoch_eq]
      exact (archEnv_deg_bounds τ (k + 1)).2
    exact archEnv_gating_invariant hτ k (archEnv τ (k + 1)).deg hdeg hle

/-- Epoch termination: every epoch `D ≥ 2` is reached in finitely many steps. -/
lemma archEnv_epoch_unbounded {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) :
    ∀ D : ℕ, 2 ≤ D → ∃ k : ℕ, D ≤ (archEnv τ k).epoch := by
  intro D hD
  induction D, hD using Nat.le_induction with
  | base => exact ⟨0, by simp [archEnv, archEnvInit]⟩
  | succ D hD2 ih =>
    rcases ih with ⟨k₀, hk₀⟩
    by_contra hnot
    push Not at hnot
    have heq : ∀ k ≥ k₀, (archEnv τ k).epoch = D := by
      intro k hk
      have h1 : D ≤ (archEnv τ k).epoch := le_trans hk₀ (archEnv_epoch_mono τ hk)
      have h2 : (archEnv τ k).epoch < D + 1 := hnot k
      omega
    set k₁ := max k₀ (archT τ (D + 1))
    have hk₁_ge : k₀ ≤ k₁ := le_max_left _ _
    have hLow_k₁ : archT τ (D + 1) ≤ (archEnv τ k₁).hLow := by
      have h1 : k₁ ≤ 2 ^ k₁ := Nat.lt_two_pow_self.le
      have h2 : 2 ^ k₁ ≤ 2 ^ (2 ^ k₁) := Nat.lt_two_pow_self.le
      have h3 : 2 ^ (2 ^ k₁) ≤ 16 ^ (2 ^ k₁) := Nat.pow_le_pow_left (by norm_num) _
      have h4 := archEnv_hLow_ge_sixteen_pow hτ k₁
      have h5 : archT τ (D + 1) ≤ k₁ := le_max_right _ _
      omega
    have hreach : ∀ r, r ≤ D - (archEnv τ k₁).deg →
        (archEnv τ (k₁ + r)).deg = (archEnv τ k₁).deg + r := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih_r =>
        intro hr
        have hprev := ih_r (by omega)
        have heq_r : (archEnv τ (k₁ + r)).epoch = D := heq (k₁ + r) (by omega)
        have hlt_r : (archEnv τ (k₁ + r)).deg < (archEnv τ (k₁ + r)).epoch := by omega
        rw [show k₁ + (r + 1) = (k₁ + r) + 1 by omega]
        simp only [archEnv, archEnvStep, hlt_r, ↓reduceIte]
        omega
    set r := D - (archEnv τ k₁).deg
    have hdeg_end : (archEnv τ (k₁ + r)).deg = D := by
      have := hreach r le_rfl
      have hle := (archEnv_deg_bounds τ k₁).2
      rw [heq k₁ hk₁_ge] at hle
      omega
    have hepoch_end : (archEnv τ (k₁ + r)).epoch = D := heq (k₁ + r) (by omega)
    have hLow_end : archT τ (D + 1) ≤ (archEnv τ (k₁ + r)).hLow :=
      le_trans hLow_k₁ ((archEnv_hLow_strictMono hτ).monotone (by omega))
    have hnext_epoch : (archEnv τ (k₁ + r + 1)).epoch = D + 1 := by
      simp only [archEnv, archEnvStep, hdeg_end, hepoch_end, lt_self_iff_false, ↓reduceIte,
        hLow_end]
    have hcontra := hnot (k₁ + r + 1)
    omega

/-- Lemma 4.2(i): Every integer `d ≥ 2` occurs infinitely often in `k ↦ (archEnv τ k).deg`. -/
lemma lemma_4_2_i {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) {d : ℕ} (hd : 2 ≤ d) (K : ℕ) :
    ∃ k ≥ K, (archEnv τ k).deg = d := by
  rcases archEnv_epoch_unbounded hτ d hd with ⟨k₀, hk₀⟩
  set k₁ := max K k₀
  have hepoch_k₁ : d ≤ (archEnv τ k₁).epoch := le_trans hk₀ (archEnv_epoch_mono τ (le_max_right K k₀))
  have hwalk : ∀ j, (archEnv τ j).deg ≤ d → d ≤ (archEnv τ j).epoch →
      ∃ k ≥ j, (archEnv τ k).deg = d := by
    intro j hdeg_le hepoch_ge
    suffices ∀ r, r ≤ d - (archEnv τ j).deg →
        (archEnv τ (j + r)).deg = (archEnv τ j).deg + r ∧
        (archEnv τ (j + r)).epoch = (archEnv τ j).epoch by
      refine ⟨j + (d - (archEnv τ j).deg), by omega, ?_⟩
      have := (this (d - (archEnv τ j).deg) le_rfl).1
      omega
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨hdeg_r, hepoch_r⟩
      have hlt : (archEnv τ (j + r)).deg < (archEnv τ (j + r)).epoch := by omega
      rw [show j + (r + 1) = (j + r) + 1 by omega]
      simp only [archEnv, archEnvStep, hlt, ↓reduceIte]
      exact ⟨by omega, hepoch_r⟩
  by_cases hle : (archEnv τ k₁).deg ≤ d
  · rcases hwalk k₁ hle hepoch_k₁ with ⟨k, hk, hdeg⟩
    exact ⟨k, le_trans (le_max_left K k₀) hk, hdeg⟩
  · have hcycle : ∀ r, r ≤ (archEnv τ k₁).epoch - (archEnv τ k₁).deg →
        (archEnv τ (k₁ + r)).deg = (archEnv τ k₁).deg + r ∧
        (archEnv τ (k₁ + r)).epoch = (archEnv τ k₁).epoch := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        rcases ih (by omega) with ⟨hdeg_r, hepoch_r⟩
        have hlt : (archEnv τ (k₁ + r)).deg < (archEnv τ (k₁ + r)).epoch := by omega
        rw [show k₁ + (r + 1) = (k₁ + r) + 1 by omega]
        simp only [archEnv, archEnvStep, hlt, ↓reduceIte]
        exact ⟨by omega, hepoch_r⟩
    set r := (archEnv τ k₁).epoch - (archEnv τ k₁).deg
    rcases hcycle r le_rfl with ⟨hdeg_end, hepoch_end⟩
    have hdeg_le_ep := (archEnv_deg_bounds τ k₁).2
    have hnotlt : ¬ (archEnv τ (k₁ + r)).deg < (archEnv τ (k₁ + r)).epoch := by omega
    have hreset_deg : (archEnv τ (k₁ + r + 1)).deg = 2 := by
      simp only [archEnv, archEnvStep, hnotlt, ↓reduceIte]
    have hreset_ep : d ≤ (archEnv τ (k₁ + r + 1)).epoch :=
      le_trans hepoch_k₁ (archEnv_epoch_mono τ (by omega))
    rcases hwalk (k₁ + r + 1) (by omega) hreset_ep with ⟨k, hk, hdeg⟩
    exact ⟨k, le_trans (le_max_left K k₀) (by omega), hdeg⟩

/-- Least index `K_0(n)` with `(archEnv τ k).deg = n + 1`. -/
def archK0 (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (n : ℕ) : ℕ :=
  if hn : 1 ≤ n then Nat.find (lemma_4_2_i hτ (show 2 ≤ n + 1 by omega) 0) else 0

lemma archK0_deg {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) {n : ℕ} (hn : 1 ≤ n) :
    (archEnv τ (archK0 τ hτ n)).deg = n + 1 := by
  unfold archK0
  simp only [hn, ↓reduceDIte]
  exact (Nat.find_spec (lemma_4_2_i hτ (show 2 ≤ n + 1 by omega) 0)).2

/-- Lemma 4.2(ii): Bounded gaps between consecutive indices `k₁ < k₂` with `k₁ ≥ K_0(n)` and
`d_{k₁} > n, d_{k₂} > n`. -/
lemma lemma_4_2_ii {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) {n k₁ k₂ : ℕ}
    (hn : 1 ≤ n) (hk₁_ge : archK0 τ hτ n ≤ k₁) (hk₁₂ : k₁ < k₂)
    (hd₁ : n < (archEnv τ k₁).deg) (hd₂ : n < (archEnv τ k₂).deg)
    (hconsec : ∀ j, k₁ < j → j < k₂ → (archEnv τ j).deg ≤ n) :
    k₂ = k₁ + 1 ∨
    (k₂ = k₁ + n ∧
      (∀ r, 1 ≤ r → r < n → (archEnv τ (k₁ + r)).deg = r + 1) ∧
      (archEnv τ k₂).deg = n + 1) := by
  have hepoch_k₁ : n + 1 ≤ (archEnv τ k₁).epoch := by
    have h0 : n + 1 ≤ (archEnv τ (archK0 τ hτ n)).epoch := by
      rw [← archK0_deg hτ hn]
      exact (archEnv_deg_bounds τ _).2
    exact le_trans h0 (archEnv_epoch_mono τ hk₁_ge)
  by_cases hlt : (archEnv τ k₁).deg < (archEnv τ k₁).epoch
  · left
    have hd_next : n < (archEnv τ (k₁ + 1)).deg := by
      simp only [archEnv, archEnvStep, hlt, ↓reduceIte]
      omega
    by_contra hne
    have := hconsec (k₁ + 1) (by omega) (by omega)
    omega
  · by_cases hn1 : n = 1
    · left
      subst hn1
      have hd_next : 1 < (archEnv τ (k₁ + 1)).deg := by
        have := (archEnv_deg_bounds τ (k₁ + 1)).1; omega
      by_contra hne
      have := hconsec (k₁ + 1) (by omega) (by omega)
      omega
    · right
      have hn2 : 2 ≤ n := by omega
      have hdeg_next : (archEnv τ (k₁ + 1)).deg = 2 := by
        simp only [archEnv, archEnvStep, hlt, ↓reduceIte]
      have hepoch_next : n + 1 ≤ (archEnv τ (k₁ + 1)).epoch :=
        le_trans hepoch_k₁ (archEnv_epoch_mono_step τ k₁)
      have hwalk : ∀ r, r ≤ n - 1 →
          (archEnv τ (k₁ + 1 + r)).deg = r + 2 ∧
          (archEnv τ (k₁ + 1 + r)).epoch = (archEnv τ (k₁ + 1)).epoch := by
        intro r
        induction r with
        | zero => intro _; simp [hdeg_next]
        | succ r ih =>
          intro hr
          rcases ih (by omega) with ⟨hdeg_r, hepoch_r⟩
          have hlt_r : (archEnv τ (k₁ + 1 + r)).deg < (archEnv τ (k₁ + 1 + r)).epoch := by omega
          rw [show k₁ + 1 + (r + 1) = (k₁ + 1 + r) + 1 by omega]
          simp only [archEnv, archEnvStep, hlt_r, ↓reduceIte]
          exact ⟨by omega, hepoch_r⟩
      have hdeg_k1n : (archEnv τ (k₁ + n)).deg = n + 1 := by
        have := (hwalk (n - 1) le_rfl).1
        rw [show k₁ + 1 + (n - 1) = k₁ + n by omega] at this
        omega
      have hk₂_eq : k₂ = k₁ + n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt₂ | hgt₂
        · have hr : k₂ - k₁ - 1 ≤ n - 1 := by omega
          have := (hwalk (k₂ - k₁ - 1) hr).1
          rw [show k₁ + 1 + (k₂ - k₁ - 1) = k₂ by omega] at this
          omega
        · have := hconsec (k₁ + n) (by omega) hgt₂
          omega
      refine ⟨hk₂_eq, ?_, by rw [hk₂_eq, hdeg_k1n]⟩
      intro r hr1 hrn
      have := (hwalk (r - 1) (by omega)).1
      rw [show k₁ + 1 + (r - 1) = k₁ + r by omega] at this
      omega

/-! ## Part 3: Subsections 4.2 & 4.4 — Dyadic Tree of Approximants (Lemma 4.1 & Lemma 4.3(ii)) -/

/-- Node of the archimedean dyadic tree at 0-indexed step `k` (paper stage `k + 1`). -/
structure ArchTreeNode where
  exp : ℕ
  pInt : ℤ
  poly : Polynomial ℤ
  height : ℕ
  val : ℝ

/-- Helper: `2 ^ (Nat.clog 2 N)` lies in `[N, 2 * N)` and `1 ≤ Nat.clog 2 N` for `N ≥ 2`. -/
lemma clog2_bounds {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ Nat.clog 2 N ∧ N ≤ 2 ^ Nat.clog 2 N ∧ 2 ^ Nat.clog 2 N < 2 * N := by
  have hpos : 1 ≤ Nat.clog 2 N := Nat.clog_pos (by norm_num) (by omega)
  have hge : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by norm_num) N
  have hpred : 2 ^ (Nat.clog 2 N - 1) < N := by
    have hlt : Nat.clog 2 N - 1 < Nat.clog 2 N := by omega
    exact Nat.pow_lt_of_lt_clog hlt
  have hlt2 : 2 ^ Nat.clog 2 N < 2 * N := by
    have hmul : 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    omega
  exact ⟨hpos, hge, hlt2⟩

/-- Rational bisection helper for approximating `archEta d = (1 + 1 / archM d)^(1 / d)` on `[lo, hi]`. -/
def approxEtaAux (d : ℕ) : ℕ → ℚ → ℚ → ℚ
  | 0, lo, _ => lo
  | n + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if (archM d : ℚ) * mid ^ d ≤ (archM d : ℚ) + 1 then
      approxEtaAux d n mid hi
    else
      approxEtaAux d n lo mid

/-- Computable dyadic rational lower approximation to `archEta d` within `2^(-prec)`. -/
def approxEta (d prec : ℕ) : ℚ :=
  approxEtaAux d prec 1 2

lemma archEta_pow {d : ℕ} (hd : 2 ≤ d) :
    (archM d : ℝ) * (archEta d) ^ d = (archM d : ℝ) + 1 := by
  unfold archEta realBinomRoot
  have hm : (0 : ℝ) < (archM d : ℝ) := by exact_mod_cast (show 0 < archM d by have := archM_ge_two d; omega)
  have hbase : (0 : ℝ) ≤ 1 + 1 / (archM d : ℝ) := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [one_div_mul_cancel hdne, Real.rpow_one]
  field_simp

lemma approxEtaAux_bounds {d : ℕ} (hd : 2 ≤ d) :
    ∀ (n : ℕ) (lo hi : ℚ), 0 ≤ lo → (lo : ℝ) ≤ archEta d → archEta d < (hi : ℝ) →
      (approxEtaAux d n lo hi : ℝ) ≤ archEta d ∧
      archEta d < (approxEtaAux d n lo hi : ℝ) + ((hi : ℝ) - (lo : ℝ)) * (2 : ℝ)⁻¹ ^ n := by
  intro n
  induction n with
  | zero =>
    intro lo hi _ hlo hhi
    simp only [approxEtaAux, pow_zero, mul_one]
    exact ⟨hlo, by linarith⟩
  | succ n ih =>
    intro lo hi hlo0 hlo hhi
    simp only [approxEtaAux]
    set mid : ℚ := (lo + hi) / 2
    have hlo_lt_hi : (lo : ℝ) < (hi : ℝ) := lt_of_le_of_lt hlo hhi
    have hmid_nonneg : (0 : ℚ) ≤ mid := by
      have hlo_lt_hi_q : lo < hi := by exact_mod_cast hlo_lt_hi
      dsimp only [mid]; linarith
    have hmid_cast : (mid : ℝ) = ((lo : ℝ) + (hi : ℝ)) / 2 := by
      dsimp only [mid]; push_cast; ring
    have hη_pos : 0 < archEta d := lt_trans zero_lt_one (one_lt_archEta hd)
    have hη_pow := archEta_pow hd
    have hm_pos : (0 : ℝ) < (archM d : ℝ) := by
      exact_mod_cast (show 0 < archM d by have := archM_ge_two d; omega)
    have hd_pos : 0 < d := by omega
    split_ifs with hcond
    · have hcond_r : (archM d : ℝ) * (mid : ℝ) ^ d ≤ (archM d : ℝ) + 1 := by exact_mod_cast hcond
      have hpow_le : (mid : ℝ) ^ d ≤ (archEta d) ^ d := by nlinarith
      have hmid_le : (mid : ℝ) ≤ archEta d := by
        by_contra hgt
        push Not at hgt
        have : (archEta d) ^ d < (mid : ℝ) ^ d := pow_lt_pow_left₀ hgt hη_pos.le hd_pos.ne'
        linarith
      rcases ih mid hi hmid_nonneg hmid_le hhi with ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have hwidth : ((hi : ℝ) - (mid : ℝ)) * (2 : ℝ)⁻¹ ^ n =
          ((hi : ℝ) - (lo : ℝ)) * (2 : ℝ)⁻¹ ^ (n + 1) := by
        rw [hmid_cast, pow_succ]; ring
      linarith
    · push Not at hcond
      have hcond_r : (archM d : ℝ) + 1 < (archM d : ℝ) * (mid : ℝ) ^ d := by exact_mod_cast hcond
      have hpow_lt : (archEta d) ^ d < (mid : ℝ) ^ d := by nlinarith
      have hη_lt_mid : archEta d < (mid : ℝ) := by
        by_contra hle
        push Not at hle
        have hmid_nonneg_r : (0 : ℝ) ≤ (mid : ℝ) := by exact_mod_cast hmid_nonneg
        have : (mid : ℝ) ^ d ≤ (archEta d) ^ d := pow_le_pow_left₀ hmid_nonneg_r hle d
        linarith
      rcases ih lo mid hlo0 hlo hη_lt_mid with ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have hwidth : ((mid : ℝ) - (lo : ℝ)) * (2 : ℝ)⁻¹ ^ n =
          ((hi : ℝ) - (lo : ℝ)) * (2 : ℝ)⁻¹ ^ (n + 1) := by
        rw [hmid_cast, pow_succ]; ring
      linarith

lemma approxEta_bounds {d : ℕ} (hd : 2 ≤ d) (prec : ℕ) :
    (approxEta d prec : ℝ) ≤ archEta d ∧
    archEta d < (approxEta d prec : ℝ) + (2 : ℝ)⁻¹ ^ prec := by
  have h1 : (1 : ℝ) ≤ archEta d := (one_lt_archEta hd).le
  have h2 : archEta d < (2 : ℝ) := lt_trans (archEta_lt_three_halves hd) (by norm_num)
  have hb := approxEtaAux_bounds hd prec 1 2 (by norm_num) (by simpa using h1) (by simpa using h2)
  rcases hb with ⟨hb1, hb2⟩
  refine ⟨hb1, ?_⟩
  have hsub : ((2 : ℚ) : ℝ) - ((1 : ℚ) : ℝ) = 1 := by norm_num
  rw [hsub, one_mul] at hb2
  exact hb2

/-- Explicit `j`-th coefficient of `archTranslatePoly d m q p_int`. -/
def archTranslateCoeff (d m q : ℕ) (p_int : ℤ) (j : ℕ) : ℤ :=
  if j ≤ d then
    (m : ℤ) * (d.choose j : ℤ) * (q : ℤ) ^ j * (-p_int) ^ (d - j) - if j = 0 then (m : ℤ) + 1 else 0
  else 0

/-- Computable construction of `archTranslatePoly d m q p_int : Polynomial ℤ`. -/
def archTranslatePolyComp (d m q : ℕ) (p_int : ℤ) : Polynomial ℤ :=
  Polynomial.ofFinsupp <| ⟨Finsupp.mk
    ((Finset.range (d + 1)).filter (fun j => archTranslateCoeff d m q p_int j ≠ 0))
    (archTranslateCoeff d m q p_int)
    (by
      intro j
      simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
      intro hne
      by_contra h
      simp [archTranslateCoeff, show ¬ j ≤ d by omega] at hne)⟩

lemma archTranslatePolyComp_eq (d m q : ℕ) (p_int : ℤ) :
    archTranslatePolyComp d m q p_int = archTranslatePoly d m q p_int := by
  ext j
  change archTranslateCoeff d m q p_int j = (archTranslatePoly d m q p_int).coeff j
  unfold archTranslatePoly archTranslateCoeff
  rw [Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_C]
  have hsub : ((q : ℤ) • Polynomial.X - Polynomial.C p_int : Polynomial ℤ) =
      (q : ℤ) • Polynomial.X + Polynomial.C (-p_int) := by
    rw [sub_eq_add_neg, map_neg]
  rw [hsub, add_pow, Polynomial.finset_sum_coeff]
  have hterm : ∀ i ∈ Finset.range (d + 1),
      (((q : ℤ) • Polynomial.X) ^ i * (Polynomial.C (-p_int)) ^ (d - i) * (d.choose i : Polynomial ℤ)).coeff j =
        if j = i then (d.choose i : ℤ) * (q : ℤ) ^ i * (-p_int) ^ (d - i) else 0 := by
    intro i _
    have hqX : ((q : ℤ) • Polynomial.X : Polynomial ℤ) ^ i =
        Polynomial.C ((q : ℤ) ^ i) * Polynomial.X ^ i := by
      rw [Polynomial.smul_eq_C_mul, mul_pow, ← map_pow]
    have hCp : (Polynomial.C (-p_int) : Polynomial ℤ) ^ (d - i) = Polynomial.C ((-p_int) ^ (d - i)) := by
      rw [← map_pow]
    have hch : (d.choose i : Polynomial ℤ) = Polynomial.C (d.choose i : ℤ) := by
      simp
    rw [hqX, hCp, hch]
    have hrearr : Polynomial.C ((q : ℤ) ^ i) * Polynomial.X ^ i *
        Polynomial.C ((-p_int) ^ (d - i)) * Polynomial.C (d.choose i : ℤ) =
        Polynomial.C ((d.choose i : ℤ) * (q : ℤ) ^ i * (-p_int) ^ (d - i)) * Polynomial.X ^ i := by
      rw [map_mul, map_mul]; ring
    rw [hrearr, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  by_cases hj : j ≤ d
  · have hjlt : j < d + 1 := by omega
    simp only [hj, hjlt, ↓reduceIte]
    ring
  · have hjlt : ¬ j < d + 1 := by omega
    have hj0 : j ≠ 0 := by omega
    simp only [hj, hjlt, hj0, ↓reduceIte, mul_zero, sub_zero]

/-- Computable discrete data of a node in the archimedean dyadic tree at 0-indexed step `k`. -/
structure ArchTreeData where
  exp : ℕ
  pInt : ℤ
  poly : Polynomial ℤ
  height : ℕ

/-- Computable recursive construction of `(e_k, p_k, F_k, H_k)` in the archimedean dyadic tree. -/
def archTreeData (τ : ℕ → ℕ) (ε : ℕ → Bool) : ℕ → ArchTreeData
  | 0 =>
    let p0 : ℤ := 5 * (2 ^ (archE1 - 2) : ℤ)
    let F0 := archTranslatePolyComp 2 (archM 2) (2 ^ archE1) p0
    { exp := archE1
      pInt := p0
      poly := F0
      height := polyHeight F0 }
  | k + 1 =>
    let prev := archTreeData τ ε k
    let dPrev := (archEnv τ k).deg
    let dCur := (archEnv τ (k + 1)).deg
    let eCur := Nat.clog 2 (32 * prev.height ^ (τ dPrev))
    let prec := eCur + 2
    let etaPrevHi : ℚ := approxEta dPrev prec + (2 : ℚ)⁻¹ ^ prec
    let prevValHi : ℚ := ((prev.pInt : ℚ) + etaPrevHi) / (2 ^ prev.exp : ℚ)
    let bitQ : ℚ := if ε k then 1 else 0
    let targetHi : ℚ := prevValHi + ((1 + 2 * bitQ) / 8) * ((prev.height : ℚ) ^ (τ dPrev))⁻¹
    let etaCurLo : ℚ := approxEta dCur prec
    let pCur : ℤ := ⌊(2 ^ eCur : ℚ) * targetHi - etaCurLo⌋ + 1
    let FCur := archTranslatePolyComp dCur (archM dCur) (2 ^ eCur) pCur
    { exp := eCur
      pInt := pCur
      poly := FCur
      height := polyHeight FCur }

lemma archTreeData_congr_prefix (τ : ℕ → ℕ) {ε ε' : ℕ → Bool} {k : ℕ}
    (h : ∀ i < k, ε i = ε' i) :
    archTreeData τ ε k = archTreeData τ ε' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have hbit : ε k = ε' k := h k (Nat.lt_succ_self k)
    simp only [archTreeData, hprev, hbit]

/-- Recursive construction of the archimedean dyadic tree `(e_k, p_k, F_k, H_k, α_k)` (4.8)–(4.10). -/
noncomputable def archTreeNode (τ : ℕ → ℕ) (ε : ℕ → Bool) (k : ℕ) : ArchTreeNode :=
  let data := archTreeData τ ε k
  { exp := data.exp
    pInt := data.pInt
    poly := data.poly
    height := data.height
    val := ((data.pInt : ℝ) + archEta (archEnv τ k).deg) / (2 ^ data.exp : ℝ) }

/-- Prefix agreement: `archTreeNode τ ε k` depends only on `ε 0, ..., ε (k - 1)`. -/
lemma archTreeNode_height_eq (τ : ℕ → ℕ) (ε : ℕ → Bool) (k : ℕ) :
    (archTreeNode τ ε k).height = polyHeight (archTreeNode τ ε k).poly := by
  cases k <;> rfl

lemma archTreeNode_poly_eq (τ : ℕ → ℕ) (ε : ℕ → Bool) (k : ℕ) :
    (archTreeNode τ ε k).poly =
      archTranslatePoly (archEnv τ k).deg (archM (archEnv τ k).deg)
        (2 ^ (archTreeNode τ ε k).exp) (archTreeNode τ ε k).pInt := by
  cases k with
  | zero => exact archTranslatePolyComp_eq 2 (archM 2) (2 ^ archE1) _
  | succ k => exact archTranslatePolyComp_eq _ _ _ _

lemma archTreeNode_congr_prefix (τ : ℕ → ℕ) {ε ε' : ℕ → Bool} {k : ℕ}
    (h : ∀ i < k, ε i = ε' i) :
    archTreeNode τ ε k = archTreeNode τ ε' k := by
  simp only [archTreeNode, archTreeData_congr_prefix τ h]

/-- Joint inductive invariant for Lemma 4.1(i)–(ii). -/
structure ArchTreeInv (τ : ℕ → ℕ) (ε : ℕ → Bool) (k : ℕ) : Prop where
  val_gt : (5 : ℝ) / 4 < (archTreeNode τ ε k).val
  val_le_series :
    (archTreeNode τ ε k).val ≤
      (archTreeNode τ ε 0).val +
        (27 / 64 : ℝ) * (100 / 99 : ℝ) * ((archTreeNode τ ε 0).height : ℝ) ^ (-16 : ℤ) *
          (1 - (1 / 100 : ℝ) ^ k)
  val_lt : (archTreeNode τ ε k).val < (7 : ℝ) / 4
  exp_ge_one : 1 ≤ (archTreeNode τ ε k).exp
  p_pos : 0 < (archTreeNode τ ε k).pInt
  p_lt : (archTreeNode τ ε k).pInt < 2 * (2 ^ (archTreeNode τ ε k).exp : ℤ)
  deg_eq : (archTreeNode τ ε k).poly.natDegree = (archEnv τ k).deg
  minPoly : IsPrimitiveMinimalPolyC (archTreeNode τ ε k).poly ((archTreeNode τ ε k).val : ℂ)
  q_ge_low : (archEnv τ k).qLow ≤ 2 ^ (archTreeNode τ ε k).exp
  q_le_high : 2 ^ (archTreeNode τ ε k).exp ≤ (archEnv τ k).qHigh
  h_ge_low : (archEnv τ k).hLow ≤ archM (archEnv τ k).deg * (2 ^ (archTreeNode τ ε k).exp) ^ (archEnv τ k).deg
  h_ge_formula : archM (archEnv τ k).deg * (2 ^ (archTreeNode τ ε k).exp) ^ (archEnv τ k).deg ≤ (archTreeNode τ ε k).height
  h_le_formula : (archTreeNode τ ε k).height ≤ 2 * archM (archEnv τ k).deg * (4 * 2 ^ (archTreeNode τ ε k).exp) ^ (archEnv τ k).deg
  h_le_high : (archTreeNode τ ε k).height ≤ (archEnv τ k).hHigh
  decay : ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) ≤
    (1 / 100 : ℝ) ^ k * ((archTreeNode τ ε 0).height : ℝ) ^ (-16 : ℤ)

/-- Base case `k = 0` of `ArchTreeInv`. -/
lemma archTreeInv_zero {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (ε : ℕ → Bool) :
    ArchTreeInv τ ε 0 := by
  have he2 : 2 ≤ archE1 := archE1_ge_two
  have hq4 : 4 ≤ 2 ^ archE1 := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ archE1 := Nat.pow_le_pow_right (by norm_num) he2
  have hq_eq : (2 ^ archE1 : ℤ) = 4 * (2 ^ (archE1 - 2) : ℤ) := by
    have : 2 ^ archE1 = 4 * 2 ^ (archE1 - 2) := by
      calc 2 ^ archE1 = 2 ^ (2 + (archE1 - 2)) := by rw [Nat.add_sub_of_le he2]
        _ = 2 ^ 2 * 2 ^ (archE1 - 2) := pow_add 2 2 (archE1 - 2)
        _ = 4 * 2 ^ (archE1 - 2) := by norm_num
    exact_mod_cast this
  have hq_eq_r : (2 ^ archE1 : ℝ) = 4 * (2 ^ (archE1 - 2) : ℝ) := by
    have : 2 ^ archE1 = 4 * 2 ^ (archE1 - 2) := by
      calc 2 ^ archE1 = 2 ^ (2 + (archE1 - 2)) := by rw [Nat.add_sub_of_le he2]
        _ = 2 ^ 2 * 2 ^ (archE1 - 2) := pow_add 2 2 (archE1 - 2)
        _ = 4 * 2 ^ (archE1 - 2) := by norm_num
    exact_mod_cast this
  have hval_eq : (archTreeNode τ ε 0).val = 5 / 4 + archEta 2 / (2 ^ archE1 : ℝ) := by
    simp only [archTreeNode, archTreeData, archEnv, archEnvInit]
    rw [hq_eq_r]
    have hpos : (0 : ℝ) < (2 ^ (archE1 - 2) : ℝ) := by positivity
    push_cast
    field_simp
  have hη_lo : 1 < archEta 2 := one_lt_archEta (by norm_num)
  have hη_hi : archEta 2 < 3 / 2 := archEta_lt_three_halves (by norm_num)
  have hval_gt : (5 : ℝ) / 4 < (archTreeNode τ ε 0).val := by
    rw [hval_eq]
    have : (0 : ℝ) < archEta 2 / (2 ^ archE1 : ℝ) := div_pos (by linarith) (by positivity)
    linarith
  have hval_lt_13_8 : (archTreeNode τ ε 0).val < 13 / 8 := by
    rw [hval_eq]
    have hq4_r : (4 : ℝ) ≤ (2 ^ archE1 : ℝ) := by exact_mod_cast hq4
    have : archEta 2 / (2 ^ archE1 : ℝ) < (3 / 2) / 4 := by
      calc archEta 2 / (2 ^ archE1 : ℝ)
          ≤ archEta 2 / 4 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hq4_r
        _ < (3 / 2) / 4 := div_lt_div_of_pos_right hη_hi (by norm_num)
    linarith
  have hp_pos : (0 : ℤ) < (archTreeNode τ ε 0).pInt := by
    simp only [archTreeNode, archTreeData]
    positivity
  have hp_lt : (archTreeNode τ ε 0).pInt < 2 * (2 ^ (archTreeNode τ ε 0).exp : ℤ) := by
    simp only [archTreeNode, archTreeData]
    rw [hq_eq]
    have : (0 : ℤ) < (2 ^ (archE1 - 2) : ℤ) := by positivity
    linarith
  have hL23 := lemma_2_3 (d := 2) (m := archM 2) (e := archE1)
    (p_int := 5 * (2 ^ (archE1 - 2) : ℤ))
    (by norm_num) (archM_mod_four 2) (by omega) hp_pos.le hp_lt.le
  rcases hL23 with ⟨hdeg, _, _, _, _, hmin, hH_lo, hH_hi⟩
  have hpoly0_eq : (archTreeNode τ ε 0).poly =
      archTranslatePoly 2 (archM 2) (2 ^ archE1) (5 * (2 ^ (archE1 - 2) : ℤ)) :=
    archTranslatePolyComp_eq 2 (archM 2) (2 ^ archE1) _
  have hH0_eq : (archTreeNode τ ε 0).height =
      polyHeight (archTranslatePoly 2 (archM 2) (2 ^ archE1) (5 * (2 ^ (archE1 - 2) : ℤ))) := by
    rw [archTreeNode_height_eq, hpoly0_eq]
  have hH_ge16 : 16 ≤ (archTreeNode τ ε 0).height := by
    have h1 := archEnv_hLow_init_ge τ
    simp only [archEnv, archEnvInit] at h1
    rw [hH0_eq]
    exact le_trans h1 hH_lo
  have hτ2 : 16 ≤ τ 2 := by have := hτ 2 (by norm_num); omega
  have hdecay : ((archTreeNode τ ε 0).height : ℝ) ^ (-(τ 2 : ℤ)) ≤
      (1 / 100 : ℝ) ^ 0 * ((archTreeNode τ ε 0).height : ℝ) ^ (-16 : ℤ) := by
    rw [pow_zero, one_mul, zpow_neg, zpow_neg, zpow_natCast, zpow_ofNat]
    have hH1 : (1 : ℝ) ≤ ((archTreeNode τ ε 0).height : ℝ) := by exact_mod_cast (by omega : 1 ≤ _)
    have hpow : ((archTreeNode τ ε 0).height : ℝ) ^ 16 ≤ ((archTreeNode τ ε 0).height : ℝ) ^ (τ 2) :=
      pow_le_pow_right₀ hH1 hτ2
    exact inv_anti₀ (by positivity) hpow
  exact
    { val_gt := hval_gt
      val_le_series := by simp
      val_lt := by linarith
      exp_ge_one := by simp [archTreeNode, archTreeData]; omega
      p_pos := hp_pos
      p_lt := hp_lt
      deg_eq := by simpa [hpoly0_eq, archEnv, archEnvInit] using hdeg
      minPoly := by
        rw [hpoly0_eq]
        simpa [archTreeNode, archTreeData, archEnv, archEnvInit, archEta] using hmin
      q_ge_low := by simp [archTreeNode, archTreeData, archEnv, archEnvInit]
      q_le_high := by simp [archTreeNode, archTreeData, archEnv, archEnvInit]
      h_ge_low := by simp [archTreeNode, archTreeData, archEnv, archEnvInit]
      h_ge_formula := by rw [hH0_eq]; simpa [archTreeNode, archTreeData, archEnv, archEnvInit] using hH_lo
      h_le_formula := by rw [hH0_eq]; simpa [archTreeNode, archTreeData, archEnv, archEnvInit] using hH_hi
      h_le_high := by rw [hH0_eq]; simpa [archTreeNode, archTreeData, archEnv, archEnvInit] using hH_hi
      decay := by simpa [archEnv, archEnvInit] using hdecay }

/-- Step bound (4.12) of Lemma 4.1(ii) from `ArchTreeInv τ ε k`. -/
lemma archTree_step_diff {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (ε : ℕ → Bool) (k : ℕ)
    (hk : ArchTreeInv τ ε k) :
    let bit : ℝ := if ε k then 1 else 0
    let prev := archTreeNode τ ε k
    let cur := archTreeNode τ ε (k + 1)
    let dPrev := (archEnv τ k).deg
    32 * prev.height ^ (τ dPrev) ≤ 2 ^ cur.exp ∧
    2 ^ cur.exp < 64 * prev.height ^ (τ dPrev) ∧
    ((1 + 2 * bit) / 8) * (prev.height : ℝ) ^ (-(τ dPrev : ℤ)) < cur.val - prev.val ∧
    cur.val - prev.val ≤ ((11 + 16 * bit) / 64) * (prev.height : ℝ) ^ (-(τ dPrev : ℤ)) := by
  intro bit prev cur dPrev
  have hH_pos : 1 ≤ prev.height := by
    have := archEnv_hLow_pos τ k
    exact le_trans this (le_trans hk.h_ge_low hk.h_ge_formula)
  have hN2 : 2 ≤ 32 * prev.height ^ (τ dPrev) := by
    have : 1 ≤ prev.height ^ (τ dPrev) := one_le_pow₀ hH_pos
    omega
  rcases clog2_bounds hN2 with ⟨he1, hq_ge, hq_lt⟩
  have hq_ge' : 32 * prev.height ^ (τ dPrev) ≤ 2 ^ cur.exp := hq_ge
  have hq_lt' : 2 ^ cur.exp < 64 * prev.height ^ (τ dPrev) := by
    change 2 ^ Nat.clog 2 (32 * prev.height ^ (τ dPrev)) < 64 * prev.height ^ (τ dPrev)
    have : 2 * (32 * prev.height ^ (τ dPrev)) = 64 * prev.height ^ (τ dPrev) := by ring
    omega
  set dCur := (archEnv τ (k + 1)).deg
  have hdPrev : 2 ≤ dPrev := (archEnv_deg_bounds τ k).1
  have hdCur : 2 ≤ dCur := (archEnv_deg_bounds τ (k + 1)).1
  set prec := cur.exp + 2
  set etaPrevHi : ℚ := approxEta dPrev prec + (2 : ℚ)⁻¹ ^ prec
  set prevValHi : ℚ := ((prev.pInt : ℚ) + etaPrevHi) / (2 ^ prev.exp : ℚ)
  set bitQ : ℚ := if ε k then 1 else 0
  set targetHi : ℚ := prevValHi + ((1 + 2 * bitQ) / 8) * ((prev.height : ℚ) ^ (τ dPrev))⁻¹
  set etaCurLo : ℚ := approxEta dCur prec
  set xQ : ℚ := (2 ^ cur.exp : ℚ) * targetHi - etaCurLo
  set target : ℝ := prev.val + ((1 + 2 * bit) / 8) * (prev.height : ℝ) ^ (-(τ dPrev : ℤ))
  have hbit_cast : (bitQ : ℝ) = bit := by
    dsimp only [bitQ, bit]; split_ifs <;> norm_num
  rcases approxEta_bounds hdPrev prec with ⟨hηPrev_lo, hηPrev_hi⟩
  rcases approxEta_bounds hdCur prec with ⟨hηCur_lo, hηCur_hi⟩
  have hqPrev_ge1 : (1 : ℝ) ≤ (2 ^ prev.exp : ℝ) := by
    exact_mod_cast Nat.one_le_pow prev.exp 2 (by norm_num)
  have hqPrev_pos : (0 : ℝ) < (2 ^ prev.exp : ℝ) := by positivity
  have hprevValHi_gt : prev.val < (prevValHi : ℝ) := by
    have hval_def : prev.val = ((prev.pInt : ℝ) + archEta dPrev) / (2 ^ prev.exp : ℝ) := rfl
    rw [hval_def]
    dsimp only [prevValHi, etaPrevHi]
    push_cast
    exact div_lt_div_of_pos_right (by linarith) hqPrev_pos
  have hprevValHi_le : (prevValHi : ℝ) ≤ prev.val + (2 : ℝ)⁻¹ ^ prec := by
    have hval_def : prev.val = ((prev.pInt : ℝ) + archEta dPrev) / (2 ^ prev.exp : ℝ) := rfl
    rw [hval_def]
    dsimp only [prevValHi, etaPrevHi]
    push_cast
    have hnum : (prev.pInt : ℝ) + ((approxEta dPrev prec : ℝ) + (2 : ℝ)⁻¹ ^ prec) ≤
        (prev.pInt : ℝ) + archEta dPrev + (2 : ℝ)⁻¹ ^ prec := by linarith
    have hdiv : ((prev.pInt : ℝ) + ((approxEta dPrev prec : ℝ) + (2 : ℝ)⁻¹ ^ prec)) / (2 ^ prev.exp : ℝ) ≤
        ((prev.pInt : ℝ) + archEta dPrev) / (2 ^ prev.exp : ℝ) + (2 : ℝ)⁻¹ ^ prec / (2 ^ prev.exp : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hnum hqPrev_pos.le
    have herr : (2 : ℝ)⁻¹ ^ prec / (2 ^ prev.exp : ℝ) ≤ (2 : ℝ)⁻¹ ^ prec := by
      exact div_le_self (by positivity) hqPrev_ge1
    linarith
  have htargetHi_gt : target < (targetHi : ℝ) := by
    dsimp only [targetHi, target]
    push_cast
    rw [hbit_cast, zpow_neg, zpow_natCast]
    linarith
  have htargetHi_le : (targetHi : ℝ) ≤ target + (2 : ℝ)⁻¹ ^ prec := by
    dsimp only [targetHi, target]
    push_cast
    rw [hbit_cast, zpow_neg, zpow_natCast]
    linarith
  have hfloor_lt : (xQ : ℝ) < ((⌊xQ⌋ + 1 : ℤ) : ℝ) := by
    have hq : xQ < ((⌊xQ⌋ + 1 : ℤ) : ℚ) := by push_cast; exact Int.lt_floor_add_one xQ
    exact_mod_cast hq
  have hfloor_le : ((⌊xQ⌋ + 1 : ℤ) : ℝ) ≤ (xQ : ℝ) + 1 := by
    have hq : ((⌊xQ⌋ + 1 : ℤ) : ℚ) ≤ xQ + 1 := by push_cast; linarith [Int.floor_le xQ]
    exact_mod_cast hq
  have hxQ_cast : (xQ : ℝ) = (2 ^ cur.exp : ℝ) * (targetHi : ℝ) - (etaCurLo : ℝ) := by
    dsimp only [xQ]; push_cast; ring
  have hq_pos : (0 : ℝ) < (2 ^ cur.exp : ℝ) := by positivity
  have hcur_val : cur.val = (((⌊xQ⌋ + 1 : ℤ) : ℝ) + archEta dCur) / (2 ^ cur.exp : ℝ) := rfl
  have hdiff_gt : ((1 + 2 * bit) / 8) * (prev.height : ℝ) ^ (-(τ dPrev : ℤ)) < cur.val - prev.val := by
    rw [hcur_val]
    have h1 : (2 ^ cur.exp : ℝ) * target < ((⌊xQ⌋ + 1 : ℤ) : ℝ) + archEta dCur := by
      have hmul : (2 ^ cur.exp : ℝ) * target < (2 ^ cur.exp : ℝ) * (targetHi : ℝ) :=
        mul_lt_mul_of_pos_left htargetHi_gt hq_pos
      linarith
    have h2 : target < (((⌊xQ⌋ + 1 : ℤ) : ℝ) + archEta dCur) / (2 ^ cur.exp : ℝ) :=
      (lt_div_iff₀ hq_pos).mpr (by linarith)
    dsimp only [target] at h2
    linarith
  have hdiff_le : cur.val - prev.val ≤ ((11 + 16 * bit) / 64) * (prev.height : ℝ) ^ (-(τ dPrev : ℤ)) := by
    rw [hcur_val]
    have h2pow_prec : (2 ^ cur.exp : ℝ) * (2 : ℝ)⁻¹ ^ prec = 1 / 4 := by
      dsimp only [prec]
      rw [pow_add, inv_pow, inv_pow]
      have hne : (2 : ℝ) ^ cur.exp ≠ 0 := by positivity
      field_simp
      norm_num
    have hprec_le : (2 : ℝ)⁻¹ ^ prec ≤ 1 / 4 := by
      have h2le : (2 : ℕ) ≤ prec := by omega
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ prec := by
        exact_mod_cast (calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ prec := Nat.pow_le_pow_right (by norm_num) h2le)
      rw [inv_pow]
      calc ((2 : ℝ) ^ prec)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4
        _ = 1 / 4 := by norm_num
    have h1 : ((⌊xQ⌋ + 1 : ℤ) : ℝ) + archEta dCur ≤ (2 ^ cur.exp : ℝ) * target + 3 / 2 := by
      have hmul : (2 ^ cur.exp : ℝ) * (targetHi : ℝ) ≤ (2 ^ cur.exp : ℝ) * target + 1 / 4 := by
        have := mul_le_mul_of_nonneg_left htargetHi_le hq_pos.le
        linarith
      linarith
    have h2 : (((⌊xQ⌋ + 1 : ℤ) : ℝ) + archEta dCur) / (2 ^ cur.exp : ℝ) ≤
        target + (3 / 2 : ℝ) * (2 ^ cur.exp : ℝ)⁻¹ := by
      rw [div_le_iff₀ hq_pos]
      have : (target + (3 / 2 : ℝ) * (2 ^ cur.exp : ℝ)⁻¹) * (2 ^ cur.exp : ℝ) =
          (2 ^ cur.exp : ℝ) * target + 3 / 2 := by
        field_simp
      linarith
    have hinv : (2 ^ cur.exp : ℝ)⁻¹ ≤ (1 / 32 : ℝ) * (prev.height : ℝ) ^ (-(τ dPrev : ℤ)) := by
      have hge_r : (32 : ℝ) * (prev.height : ℝ) ^ (τ dPrev) ≤ (2 ^ cur.exp : ℝ) := by
        exact_mod_cast hq_ge'
      rw [zpow_neg, zpow_natCast]
      have hpos32 : (0 : ℝ) < (32 : ℝ) * (prev.height : ℝ) ^ (τ dPrev) := by positivity
      calc (2 ^ cur.exp : ℝ)⁻¹ ≤ ((32 : ℝ) * (prev.height : ℝ) ^ (τ dPrev))⁻¹ := inv_anti₀ hpos32 hge_r
        _ = (1 / 32 : ℝ) * ((prev.height : ℝ) ^ (τ dPrev))⁻¹ := by ring
    dsimp only [target] at h2
    linarith
  exact ⟨hq_ge', hq_lt', hdiff_gt, hdiff_le⟩

/-- Lemma 4.1(i): Joint inductive invariant holds for all `k : ℕ`. -/
lemma lemma_4_1_i {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (ε : ℕ → Bool) (k : ℕ) :
    ArchTreeInv τ ε k := by
  induction k with
  | zero => exact archTreeInv_zero hτ ε
  | succ k ih =>
    rcases archTree_step_diff hτ ε k ih with ⟨hq_ge, hq_lt, hdiff_gt, hdiff_le⟩
    set prev := archTreeNode τ ε k
    set cur := archTreeNode τ ε (k + 1)
    set dPrev := (archEnv τ k).deg
    set dCur := (archEnv τ (k + 1)).deg
    have hdPrev : 2 ≤ dPrev := (archEnv_deg_bounds τ k).1
    have hdCur : 2 ≤ dCur := (archEnv_deg_bounds τ (k + 1)).1
    have hτPrev : 16 ≤ τ dPrev := by have := hτ dPrev hdPrev; nlinarith
    have hτCur : 16 ≤ τ dCur := by have := hτ dCur hdCur; nlinarith
    have hHprev_ge16 : 16 ≤ prev.height := by
      have h1 := archEnv_hLow_ge_sixteen_pow hτ k
      have h2 : 16 ≤ 16 ^ (2 ^ k) := Nat.le_self_pow (by positivity) 16
      have h3 : (archEnv τ k).hLow ≤ prev.height := le_trans ih.h_ge_low ih.h_ge_formula
      omega
    have hbit_le : (if ε k then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have hbit_ge : (0 : ℝ) ≤ (if ε k then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have hHprev_pow_pos : (0 : ℝ) < (prev.height : ℝ) ^ (-(τ dPrev : ℤ)) := by positivity
    have hdiff_pos : 0 < cur.val - prev.val := by
      have : (0 : ℝ) < ((1 + 2 * (if ε k then (1 : ℝ) else 0)) / 8) * (prev.height : ℝ) ^ (-(τ dPrev : ℤ)) := by
        positivity
      linarith
    have hdiff_le_13 : cur.val - prev.val ≤ (27 / 64 : ℝ) * (prev.height : ℝ) ^ (-(τ dPrev : ℤ)) := by
      have : ((11 + 16 * (if ε k then (1 : ℝ) else 0)) / 64) ≤ 27 / 64 := by linarith
      exact le_trans hdiff_le (mul_le_mul_of_nonneg_right this hHprev_pow_pos.le)
    have hval_gt : (5 : ℝ) / 4 < cur.val := by linarith [ih.val_gt]
    have hval_le_series :
        cur.val ≤ (archTreeNode τ ε 0).val +
          (27 / 64 : ℝ) * (100 / 99 : ℝ) * ((archTreeNode τ ε 0).height : ℝ) ^ (-16 : ℤ) *
            (1 - (1 / 100 : ℝ) ^ (k + 1)) := by
      have hstep : cur.val ≤ prev.val + (27 / 64 : ℝ) * ((1 / 100 : ℝ) ^ k * ((archTreeNode τ ε 0).height : ℝ) ^ (-16 : ℤ)) := by
        linarith [mul_le_mul_of_nonneg_left ih.decay (by norm_num : (0 : ℝ) ≤ 27 / 64)]
      have halg :
          (27 / 64 : ℝ) * (100 / 99 : ℝ) * ((archTreeNode τ ε 0).height : ℝ) ^ (-16 : ℤ) *
            (1 - (1 / 100 : ℝ) ^ k) +
          (27 / 64 : ℝ) * ((1 / 100 : ℝ) ^ k * ((archTreeNode τ ε 0).height : ℝ) ^ (-16 : ℤ)) =
          (27 / 64 : ℝ) * (100 / 99 : ℝ) * ((archTreeNode τ ε 0).height : ℝ) ^ (-16 : ℤ) *
            (1 - (1 / 100 : ℝ) ^ (k + 1)) := by
        rw [pow_succ]; ring
      linarith [ih.val_le_series]
    have hval_lt : cur.val < (7 : ℝ) / 4 := by
      -- val 0 < 13/8 and (27/64)*(100/99)*H0^{-16} < 1/8
      have h0_lt : (archTreeNode τ ε 0).val < 13 / 8 := by
        have he2 : 2 ≤ archE1 := archE1_ge_two
        have hq4 : (4 : ℝ) ≤ (2 ^ archE1 : ℝ) := by
          exact_mod_cast (calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ archE1 := Nat.pow_le_pow_right (by norm_num) he2)
        have hq_eq_r : (2 ^ archE1 : ℝ) = 4 * (2 ^ (archE1 - 2) : ℝ) := by
          have : 2 ^ archE1 = 4 * 2 ^ (archE1 - 2) := by
            calc 2 ^ archE1 = 2 ^ (2 + (archE1 - 2)) := by rw [Nat.add_sub_of_le he2]
              _ = 2 ^ 2 * 2 ^ (archE1 - 2) := pow_add 2 2 (archE1 - 2)
              _ = 4 * 2 ^ (archE1 - 2) := by norm_num
          exact_mod_cast this
        have hval_eq : (archTreeNode τ ε 0).val = 5 / 4 + archEta 2 / (2 ^ archE1 : ℝ) := by
          simp only [archTreeNode, archTreeData, archEnv, archEnvInit]
          rw [hq_eq_r]
          have hpos : (0 : ℝ) < (2 ^ (archE1 - 2) : ℝ) := by positivity
          push_cast; field_simp
        rw [hval_eq]
        have hη_hi : archEta 2 < 3 / 2 := archEta_lt_three_halves (by norm_num)
        have hη_lo : 1 < archEta 2 := one_lt_archEta (by norm_num)
        have : archEta 2 / (2 ^ archE1 : ℝ) < (3 / 2) / 4 := by
          calc archEta 2 / (2 ^ archE1 : ℝ)
              ≤ archEta 2 / 4 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hq4
            _ < (3 / 2) / 4 := div_lt_div_of_pos_right hη_hi (by norm_num)
        linarith
      have hH0_ge16 : (16 : ℝ) ≤ ((archTreeNode τ ε 0).height : ℝ) := by
        have h0inv := archTreeInv_zero hτ ε
        have h1 := archEnv_hLow_init_ge τ
        exact_mod_cast le_trans h1 (le_trans h0inv.h_ge_low h0inv.h_ge_formula)
      have hH0_inv : ((archTreeNode τ ε 0).height : ℝ) ^ (-16 : ℤ) ≤ (16 : ℝ) ^ (-16 : ℤ) := by
        rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hH0_ge16 16)
      have h16_small : (27 / 64 : ℝ) * (100 / 99 : ℝ) * (16 : ℝ) ^ (-16 : ℤ) < 1 / 8 := by norm_num
      have h1sub_le : 1 - (1 / 100 : ℝ) ^ (k + 1) ≤ 1 := by
        have : (0 : ℝ) ≤ (1 / 100 : ℝ) ^ (k + 1) := by positivity
        linarith
      have hterm_le :
          (27 / 64 : ℝ) * (100 / 99 : ℝ) * ((archTreeNode τ ε 0).height : ℝ) ^ (-16 : ℤ) *
            (1 - (1 / 100 : ℝ) ^ (k + 1)) < 1 / 8 := by
        calc (27 / 64 : ℝ) * (100 / 99 : ℝ) * ((archTreeNode τ ε 0).height : ℝ) ^ (-16 : ℤ) *
              (1 - (1 / 100 : ℝ) ^ (k + 1))
            ≤ (27 / 64 : ℝ) * (100 / 99 : ℝ) * ((archTreeNode τ ε 0).height : ℝ) ^ (-16 : ℤ) * 1 := by
              exact mul_le_mul_of_nonneg_left h1sub_le (by positivity)
          _ ≤ (27 / 64 : ℝ) * (100 / 99 : ℝ) * (16 : ℝ) ^ (-16 : ℤ) := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left hH0_inv (by positivity)
          _ < 1 / 8 := h16_small
      linarith
    have hq_gt8 : 8 < 2 ^ cur.exp := by
      have : 1 ≤ prev.height ^ (τ dPrev) := one_le_pow₀ (by omega)
      omega
    have hη_lo : 1 < archEta dCur := one_lt_archEta hdCur
    have hη_hi : archEta dCur < 3 / 2 := archEta_lt_three_halves hdCur
    have hp_eq_r : (cur.pInt : ℝ) = (2 ^ cur.exp : ℝ) * cur.val - archEta dCur := by
      have hq_pos : (0 : ℝ) < (2 ^ cur.exp : ℝ) := by positivity
      have hval_def : cur.val = ((cur.pInt : ℝ) + archEta dCur) / (2 ^ cur.exp : ℝ) := rfl
      rw [hval_def]
      field_simp
      ring
    have hp_pos : 0 < cur.pInt := by
      have h1 : (0 : ℝ) < (cur.pInt : ℝ) := by
        rw [hp_eq_r]
        have hq8_r : (8 : ℝ) < (2 ^ cur.exp : ℝ) := by exact_mod_cast hq_gt8
        nlinarith
      exact_mod_cast h1
    have hp_lt : cur.pInt < 2 * (2 ^ cur.exp : ℤ) := by
      have h1 : (cur.pInt : ℝ) < 2 * (2 ^ cur.exp : ℝ) := by
        rw [hp_eq_r]
        have hq_pos : (0 : ℝ) < (2 ^ cur.exp : ℝ) := by positivity
        nlinarith
      exact_mod_cast h1
    have he1 : 1 ≤ cur.exp := by
      have hN2 : 2 ≤ 32 * prev.height ^ (τ dPrev) := by
        have : 1 ≤ prev.height ^ (τ dPrev) := one_le_pow₀ (by omega)
        omega
      exact (clog2_bounds hN2).1
    have hL23 := lemma_2_3 (d := dCur) (m := archM dCur) (e := cur.exp) (p_int := cur.pInt)
      hdCur (archM_mod_four dCur) he1 hp_pos.le hp_lt.le
    rcases hL23 with ⟨hdeg, _, _, _, _, hmin, hH_lo, hH_hi⟩
    have hpoly_cur_eq : cur.poly = archTranslatePoly dCur (archM dCur) (2 ^ cur.exp) cur.pInt :=
      archTranslatePolyComp_eq dCur (archM dCur) (2 ^ cur.exp) cur.pInt
    have hH_cur_eq : cur.height = polyHeight (archTranslatePoly dCur (archM dCur) (2 ^ cur.exp) cur.pInt) := by
      rw [archTreeNode_height_eq, hpoly_cur_eq]
    rw [← hpoly_cur_eq] at hdeg hmin
    rw [← hH_cur_eq] at hH_lo hH_hi
    have hq_ge_low : (archEnv τ (k + 1)).qLow ≤ 2 ^ cur.exp := by
      simp only [archEnv, archEnvStep]
      have hprev_low : (archEnv τ k).hLow ≤ prev.height := le_trans ih.h_ge_low ih.h_ge_formula
      exact le_trans (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hprev_low _)) hq_ge
    have hq_le_high : 2 ^ cur.exp ≤ (archEnv τ (k + 1)).qHigh := by
      simp only [archEnv, archEnvStep]
      exact le_trans hq_lt.le (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left ih.h_le_high _))
    have hh_ge_low : (archEnv τ (k + 1)).hLow ≤ archM dCur * (2 ^ cur.exp) ^ dCur := by
      simp only [archEnv, archEnvStep]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq_ge_low _)
    have hh_le_high : cur.height ≤ (archEnv τ (k + 1)).hHigh := by
      refine le_trans hH_hi ?_
      simp only [archEnv, archEnvStep]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hq_le_high) _)
    -- Decay bound (4.14): H_{k+1}^{-τ_{d_{k+1}}} ≤ (1/100) * H_k^{-τ_{d_k}}
    have hHcur_gt : 100 * prev.height ^ (τ dPrev) < cur.height := by
      have hm2 : 2 ≤ archM dCur := archM_ge_two dCur
      have h1 : 32 * prev.height ^ (τ dPrev) ≤ 2 ^ cur.exp := hq_ge
      have h2 : (32 * prev.height ^ (τ dPrev)) ^ 2 ≤ (2 ^ cur.exp) ^ dCur := by
        calc (32 * prev.height ^ (τ dPrev)) ^ 2
            ≤ (2 ^ cur.exp) ^ 2 := Nat.pow_le_pow_left h1 2
          _ ≤ (2 ^ cur.exp) ^ dCur := Nat.pow_le_pow_right (by omega) hdCur
      have h3 : 1 ≤ prev.height ^ (τ dPrev) := one_le_pow₀ (by omega)
      have h4 : 100 * prev.height ^ (τ dPrev) < 2 * (32 * prev.height ^ (τ dPrev)) ^ 2 := by nlinarith
      have h5 : 2 * (32 * prev.height ^ (τ dPrev)) ^ 2 ≤ archM dCur * (2 ^ cur.exp) ^ dCur :=
        Nat.mul_le_mul hm2 h2
      have h6 : archM dCur * (2 ^ cur.exp) ^ dCur ≤ cur.height := hH_lo
      omega
    have hdecay_step : (cur.height : ℝ) ^ (-(τ dCur : ℤ)) ≤
        (1 / 100 : ℝ) * (prev.height : ℝ) ^ (-(τ dPrev : ℤ)) := by
      have hHcur1 : (1 : ℝ) ≤ (cur.height : ℝ) := by exact_mod_cast (by omega : 1 ≤ cur.height)
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      have hpow1 : (cur.height : ℝ) ≤ (cur.height : ℝ) ^ (τ dCur) := by
        calc (cur.height : ℝ) = (cur.height : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (cur.height : ℝ) ^ (τ dCur) := pow_le_pow_right₀ hHcur1 (by omega)
      have hgt_r : (100 : ℝ) * (prev.height : ℝ) ^ (τ dPrev) ≤ (cur.height : ℝ) := by
        exact_mod_cast hHcur_gt.le
      calc ((cur.height : ℝ) ^ (τ dCur))⁻¹
          ≤ (cur.height : ℝ)⁻¹ := inv_anti₀ (by positivity) hpow1
        _ ≤ ((100 : ℝ) * (prev.height : ℝ) ^ (τ dPrev))⁻¹ := inv_anti₀ (by positivity) hgt_r
        _ = (1 / 100 : ℝ) * ((prev.height : ℝ) ^ (τ dPrev))⁻¹ := by ring
    have hdecay : (cur.height : ℝ) ^ (-(τ dCur : ℤ)) ≤
        (1 / 100 : ℝ) ^ (k + 1) * ((archTreeNode τ ε 0).height : ℝ) ^ (-16 : ℤ) := by
      calc (cur.height : ℝ) ^ (-(τ dCur : ℤ))
          ≤ (1 / 100 : ℝ) * (prev.height : ℝ) ^ (-(τ dPrev : ℤ)) := hdecay_step
        _ ≤ (1 / 100 : ℝ) * ((1 / 100 : ℝ) ^ k * ((archTreeNode τ ε 0).height : ℝ) ^ (-16 : ℤ)) :=
            mul_le_mul_of_nonneg_left ih.decay (by norm_num)
        _ = (1 / 100 : ℝ) ^ (k + 1) * ((archTreeNode τ ε 0).height : ℝ) ^ (-16 : ℤ) := by
            rw [pow_succ']; ring
    exact
      { val_gt := hval_gt
        val_le_series := hval_le_series
        val_lt := hval_lt
        exp_ge_one := he1
        p_pos := hp_pos
        p_lt := hp_lt
        deg_eq := hdeg
        minPoly := by simpa [cur, archTreeNode, archEta] using hmin
        q_ge_low := hq_ge_low
        q_le_high := hq_le_high
        h_ge_low := hh_ge_low
        h_ge_formula := hH_lo
        h_le_formula := hH_hi
        h_le_high := hh_le_high
        decay := hdecay }

/-- Inequality (4.14): `H_{k+1}^{-τ_{d_{k+1}}} < (1 / 100) * H_k^{-τ_{d_k}}`. -/
lemma archTree_height_decay {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (ε : ℕ → Bool) (k : ℕ) :
    ((archTreeNode τ ε (k + 1)).height : ℝ) ^ (-(τ (archEnv τ (k + 1)).deg : ℤ)) <
      (1 / 100 : ℝ) * ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) := by
  have hk := lemma_4_1_i hτ ε k
  have hk1 := lemma_4_1_i hτ ε (k + 1)
  rcases archTree_step_diff hτ ε k hk with ⟨hq_ge, _, _, _⟩
  set prev := archTreeNode τ ε k
  set cur := archTreeNode τ ε (k + 1)
  set dPrev := (archEnv τ k).deg
  set dCur := (archEnv τ (k + 1)).deg
  have hdCur : 2 ≤ dCur := (archEnv_deg_bounds τ (k + 1)).1
  have hτCur : 16 ≤ τ dCur := by have := hτ dCur hdCur; nlinarith
  have hHprev1 : 1 ≤ prev.height := by
    have := archEnv_hLow_pos τ k
    exact le_trans this (le_trans hk.h_ge_low hk.h_ge_formula)
  have hHcur_gt : 100 * prev.height ^ (τ dPrev) < cur.height := by
    have hm2 : 2 ≤ archM dCur := archM_ge_two dCur
    have h2 : (32 * prev.height ^ (τ dPrev)) ^ 2 ≤ (2 ^ cur.exp) ^ dCur := by
      calc (32 * prev.height ^ (τ dPrev)) ^ 2
          ≤ (2 ^ cur.exp) ^ 2 := Nat.pow_le_pow_left hq_ge 2
        _ ≤ (2 ^ cur.exp) ^ dCur := Nat.pow_le_pow_right (by have : 1 ≤ prev.height ^ (τ dPrev) := one_le_pow₀ hHprev1; omega) hdCur
    have h3 : 1 ≤ prev.height ^ (τ dPrev) := one_le_pow₀ hHprev1
    have h4 : 100 * prev.height ^ (τ dPrev) < 2 * (32 * prev.height ^ (τ dPrev)) ^ 2 := by nlinarith
    have h5 : 2 * (32 * prev.height ^ (τ dPrev)) ^ 2 ≤ archM dCur * (2 ^ cur.exp) ^ dCur :=
      Nat.mul_le_mul hm2 h2
    have h6 : archM dCur * (2 ^ cur.exp) ^ dCur ≤ cur.height := hk1.h_ge_formula
    omega
  have hHcur1 : (1 : ℝ) ≤ (cur.height : ℝ) := by exact_mod_cast (by omega : 1 ≤ cur.height)
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  have hpow1 : (cur.height : ℝ) ≤ (cur.height : ℝ) ^ (τ dCur) := by
    calc (cur.height : ℝ) = (cur.height : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (cur.height : ℝ) ^ (τ dCur) := pow_le_pow_right₀ hHcur1 (by omega)
  have hgt_r : (100 : ℝ) * (prev.height : ℝ) ^ (τ dPrev) < (cur.height : ℝ) := by
    exact_mod_cast hHcur_gt
  calc ((cur.height : ℝ) ^ (τ dCur))⁻¹
      ≤ (cur.height : ℝ)⁻¹ := inv_anti₀ (by positivity) hpow1
    _ < ((100 : ℝ) * (prev.height : ℝ) ^ (τ dPrev))⁻¹ := inv_strictAnti₀ (by positivity) hgt_r
    _ = (1 / 100 : ℝ) * ((prev.height : ℝ) ^ (τ dPrev))⁻¹ := by ring

lemma archTree_val_strictMono {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (ε : ℕ → Bool) :
    StrictMono (fun k => (archTreeNode τ ε k).val) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have hk := lemma_4_1_i hτ ε k
  rcases archTree_step_diff hτ ε k hk with ⟨_, _, hgt, _⟩
  have hHpos : (0 : ℝ) < ((archTreeNode τ ε k).height : ℝ) := by
    have := archEnv_hLow_pos τ k
    exact_mod_cast lt_of_lt_of_le (by omega) (le_trans hk.h_ge_low hk.h_ge_formula)
  have hbit : (0 : ℝ) ≤ (if ε k then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hpos : (0 : ℝ) < ((1 + 2 * (if ε k then (1 : ℝ) else 0)) / 8) *
      ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) := by positivity
  linarith

/-- The real Cantor map `Φ(ε) := lim_{k → ∞} α_k(ε)`. -/
noncomputable def archPhi (τ : ℕ → ℕ) (ε : ℕ → Bool) : ℝ :=
  ⨆ k : ℕ, (archTreeNode τ ε k).val

lemma archPhi_bddAbove {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (ε : ℕ → Bool) :
    BddAbove (Set.range fun k => (archTreeNode τ ε k).val) := by
  refine ⟨7 / 4, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (lemma_4_1_i hτ ε k).val_lt.le

lemma archPhi_tendsto {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (ε : ℕ → Bool) :
    Tendsto (fun k => (archTreeNode τ ε k).val) atTop (𝓝 (archPhi τ ε)) :=
  tendsto_atTop_ciSup (archTree_val_strictMono hτ ε).monotone (archPhi_bddAbove hτ ε)

/-- Lemma 4.1(iii): `Φ(ε) ∈ (5/4, 7/4)` and `(1/8) H_k^{-τ_{d_k}} < Φ(ε) - α_k(ε) < (1/2) H_k^{-τ_{d_k}}`. -/
lemma lemma_4_1_iii {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (ε : ℕ → Bool) :
    ((5 : ℝ) / 4 < archPhi τ ε ∧ archPhi τ ε < (7 : ℝ) / 4) ∧
    ∀ k : ℕ,
      (1 / 8 : ℝ) * ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) <
        archPhi τ ε - (archTreeNode τ ε k).val ∧
      archPhi τ ε - (archTreeNode τ ε k).val <
        (1 / 2 : ℝ) * ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) := by
  have hmono := archTree_val_strictMono hτ ε
  have hbdd := archPhi_bddAbove hτ ε
  have hlt_phi : ∀ k, (archTreeNode τ ε k).val < archPhi τ ε := by
    intro k
    have h1 : (archTreeNode τ ε k).val < (archTreeNode τ ε (k + 1)).val := hmono (Nat.lt_succ_self k)
    have h2 : (archTreeNode τ ε (k + 1)).val ≤ archPhi τ ε := le_ciSup hbdd (k + 1)
    linarith
  have hphi_gt : (5 : ℝ) / 4 < archPhi τ ε := lt_trans (lemma_4_1_i hτ ε 0).val_gt (hlt_phi 0)
  have hphi_lt : archPhi τ ε < (7 : ℝ) / 4 := by
    -- All terms are ≤ val 0 + (13/32)*(100/99)*H0^{-16} < 7/4
    have h0 := lemma_4_1_i hτ ε 0
    have hH0_ge16 : (16 : ℝ) ≤ ((archTreeNode τ ε 0).height : ℝ) := by
      have h1 := archEnv_hLow_init_ge τ
      exact_mod_cast le_trans h1 (le_trans h0.h_ge_low h0.h_ge_formula)
    have hH0_inv : ((archTreeNode τ ε 0).height : ℝ) ^ (-16 : ℤ) ≤ (16 : ℝ) ^ (-16 : ℤ) := by
      rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hH0_ge16 16)
    have h0_lt : (archTreeNode τ ε 0).val < 13 / 8 := by
      have he2 : 2 ≤ archE1 := archE1_ge_two
      have hq4 : (4 : ℝ) ≤ (2 ^ archE1 : ℝ) := by
        exact_mod_cast (calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ archE1 := Nat.pow_le_pow_right (by norm_num) he2)
      have hq_eq_r : (2 ^ archE1 : ℝ) = 4 * (2 ^ (archE1 - 2) : ℝ) := by
        have : 2 ^ archE1 = 4 * 2 ^ (archE1 - 2) := by
          calc 2 ^ archE1 = 2 ^ (2 + (archE1 - 2)) := by rw [Nat.add_sub_of_le he2]
            _ = 2 ^ 2 * 2 ^ (archE1 - 2) := pow_add 2 2 (archE1 - 2)
            _ = 4 * 2 ^ (archE1 - 2) := by norm_num
        exact_mod_cast this
      have hval_eq : (archTreeNode τ ε 0).val = 5 / 4 + archEta 2 / (2 ^ archE1 : ℝ) := by
        simp only [archTreeNode, archTreeData, archEnv, archEnvInit]; rw [hq_eq_r]
        have hpos : (0 : ℝ) < (2 ^ (archE1 - 2) : ℝ) := by positivity
        push_cast; field_simp
      rw [hval_eq]
      have hη_hi : archEta 2 < 3 / 2 := archEta_lt_three_halves (by norm_num)
      have hη_lo : 1 < archEta 2 := one_lt_archEta (by norm_num)
      have : archEta 2 / (2 ^ archE1 : ℝ) < (3 / 2) / 4 := by
        calc archEta 2 / (2 ^ archE1 : ℝ)
            ≤ archEta 2 / 4 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hq4
          _ < (3 / 2) / 4 := div_lt_div_of_pos_right hη_hi (by norm_num)
      linarith
    have hB : (archTreeNode τ ε 0).val + (27 / 64 : ℝ) * (100 / 99 : ℝ) * (16 : ℝ) ^ (-16 : ℤ) < 7 / 4 := by
      have : (27 / 64 : ℝ) * (100 / 99 : ℝ) * (16 : ℝ) ^ (-16 : ℤ) < 1 / 8 := by norm_num
      linarith
    have hle_B : archPhi τ ε ≤ (archTreeNode τ ε 0).val + (27 / 64 : ℝ) * (100 / 99 : ℝ) * (16 : ℝ) ^ (-16 : ℤ) := by
      apply ciSup_le
      intro k
      have hk := (lemma_4_1_i hτ ε k).val_le_series
      have h1sub : 1 - (1 / 100 : ℝ) ^ k ≤ 1 := by
        have : (0 : ℝ) ≤ (1 / 100 : ℝ) ^ k := by positivity
        linarith
      have hmul : (27 / 64 : ℝ) * (100 / 99 : ℝ) * ((archTreeNode τ ε 0).height : ℝ) ^ (-16 : ℤ) *
          (1 - (1 / 100 : ℝ) ^ k) ≤ (27 / 64 : ℝ) * (100 / 99 : ℝ) * (16 : ℝ) ^ (-16 : ℤ) := by
        calc _ ≤ (27 / 64 : ℝ) * (100 / 99 : ℝ) * ((archTreeNode τ ε 0).height : ℝ) ^ (-16 : ℤ) * 1 :=
                mul_le_mul_of_nonneg_left h1sub (by positivity)
          _ ≤ (27 / 64 : ℝ) * (100 / 99 : ℝ) * (16 : ℝ) ^ (-16 : ℤ) := by
                rw [mul_one]; exact mul_le_mul_of_nonneg_left hH0_inv (by positivity)
      linarith
    linarith
  refine ⟨⟨hphi_gt, hphi_lt⟩, fun k => ?_⟩
  have hk := lemma_4_1_i hτ ε k
  rcases archTree_step_diff hτ ε k hk with ⟨_, _, hdiff_gt, _⟩
  have hHpos : (0 : ℝ) < ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) := by
    have := archEnv_hLow_pos τ k
    have h1 : 1 ≤ (archTreeNode τ ε k).height := le_trans this (le_trans hk.h_ge_low hk.h_ge_formula)
    positivity
  have hlo : (1 / 8 : ℝ) * ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) <
      archPhi τ ε - (archTreeNode τ ε k).val := by
    have hbit : (0 : ℝ) ≤ (if ε k then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have h1 : (1 / 8 : ℝ) * ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) ≤
        ((1 + 2 * (if ε k then (1 : ℝ) else 0)) / 8) *
          ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) := by
      exact mul_le_mul_of_nonneg_right (by linarith) hHpos.le
    have h2 : (archTreeNode τ ε (k + 1)).val < archPhi τ ε := hlt_phi (k + 1)
    linarith
  -- Upper bound: α_{k+N} - α_k ≤ (13/32)*(100/99)*(1 - (1/100)^N)*H_k^{-τ_{d_k}}
  have hshift_decay : ∀ N : ℕ,
      ((archTreeNode τ ε (k + N)).height : ℝ) ^ (-(τ (archEnv τ (k + N)).deg : ℤ)) ≤
        (1 / 100 : ℝ) ^ N * ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show k + (N + 1) = (k + N) + 1 by omega]
      calc ((archTreeNode τ ε ((k + N) + 1)).height : ℝ) ^ (-(τ (archEnv τ ((k + N) + 1)).deg : ℤ))
          ≤ (1 / 100 : ℝ) * ((archTreeNode τ ε (k + N)).height : ℝ) ^ (-(τ (archEnv τ (k + N)).deg : ℤ)) :=
            (archTree_height_decay hτ ε (k + N)).le
        _ ≤ (1 / 100 : ℝ) * ((1 / 100 : ℝ) ^ N *
              ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ))) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 100 : ℝ) ^ (N + 1) *
              ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) := by
            rw [pow_succ']; ring
  have hshift_val : ∀ N : ℕ,
      (archTreeNode τ ε (k + N)).val - (archTreeNode τ ε k).val ≤
        (75 / 176 : ℝ) * ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) *
          (1 - (1 / 100 : ℝ) ^ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show k + (N + 1) = (k + N) + 1 by omega]
      rcases archTree_step_diff hτ ε (k + N) (lemma_4_1_i hτ ε (k + N)) with ⟨_, _, _, hstep_le⟩
      have hbit : (if ε (k + N) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      have hH_posN : (0 : ℝ) ≤ ((archTreeNode τ ε (k + N)).height : ℝ) ^ (-(τ (archEnv τ (k + N)).deg : ℤ)) := by
        positivity
      have hstep13 : (archTreeNode τ ε ((k + N) + 1)).val - (archTreeNode τ ε (k + N)).val ≤
          (27 / 64 : ℝ) * ((1 / 100 : ℝ) ^ N * ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ))) := by
        calc (archTreeNode τ ε ((k + N) + 1)).val - (archTreeNode τ ε (k + N)).val
            ≤ ((11 + 16 * (if ε (k + N) then (1 : ℝ) else 0)) / 64) *
                ((archTreeNode τ ε (k + N)).height : ℝ) ^ (-(τ (archEnv τ (k + N)).deg : ℤ)) := hstep_le
          _ ≤ (27 / 64 : ℝ) * ((archTreeNode τ ε (k + N)).height : ℝ) ^ (-(τ (archEnv τ (k + N)).deg : ℤ)) :=
                mul_le_mul_of_nonneg_right (by linarith) hH_posN
          _ ≤ (27 / 64 : ℝ) * ((1 / 100 : ℝ) ^ N *
                ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ))) :=
                mul_le_mul_of_nonneg_left (hshift_decay N) (by norm_num)
      have halg :
          (75 / 176 : ℝ) * ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) *
            (1 - (1 / 100 : ℝ) ^ N) +
          (27 / 64 : ℝ) * ((1 / 100 : ℝ) ^ N *
            ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ))) =
          (75 / 176 : ℝ) * ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) *
            (1 - (1 / 100 : ℝ) ^ (N + 1)) := by
        rw [pow_succ]; ring
      linarith
  have hhi_le : archPhi τ ε - (archTreeNode τ ε k).val ≤
      (75 / 176 : ℝ) * ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) := by
    have hphi_le : archPhi τ ε ≤ (archTreeNode τ ε k).val +
        (75 / 176 : ℝ) * ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) := by
      apply ciSup_le
      intro m
      by_cases hm : m ≤ k
      · have h1 := hmono.monotone hm
        linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 75 / 176) hHpos.le]
      · have hN := hshift_val (m - k)
        rw [show k + (m - k) = m by omega] at hN
        have h1sub : 1 - (1 / 100 : ℝ) ^ (m - k) ≤ 1 := by
          have : (0 : ℝ) ≤ (1 / 100 : ℝ) ^ (m - k) := by positivity
          linarith
        have hmul : (75 / 176 : ℝ) * ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) *
            (1 - (1 / 100 : ℝ) ^ (m - k)) ≤
            (75 / 176 : ℝ) * ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) := by
          simpa using mul_le_mul_of_nonneg_left h1sub (by positivity : (0 : ℝ) ≤ (75 / 176 : ℝ) * _)
        linarith
    linarith
  have hhi : archPhi τ ε - (archTreeNode τ ε k).val <
      (1 / 2 : ℝ) * ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) := by
    have : (75 / 176 : ℝ) * ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) <
        (1 / 2 : ℝ) * ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) :=
      mul_lt_mul_of_pos_right (by norm_num) hHpos
    linarith
  exact ⟨hlo, hhi⟩

/-- Lemma 4.1(iv): Cantor separation, injectivity, and continuity of `Φ : (ℕ → Bool) → ℝ`. -/
lemma lemma_4_1_iv {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) :
    (∀ (ε ε' : ℕ → Bool) (k : ℕ), (∀ i < k, ε i = ε' i) → ε k = false → ε' k = true →
      (3 / 16 : ℝ) * ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) <
        archPhi τ ε' - archPhi τ ε) ∧
    Function.Injective (archPhi τ) ∧
    Continuous (archPhi τ) := by
  have hsep : ∀ (ε ε' : ℕ → Bool) (k : ℕ), (∀ i < k, ε i = ε' i) → ε k = false → ε' k = true →
      (3 / 16 : ℝ) * ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) <
        archPhi τ ε' - archPhi τ ε := by
    intro ε ε' k hpre hf ht
    have hnode_eq : archTreeNode τ ε' k = archTreeNode τ ε k :=
      archTreeNode_congr_prefix τ fun i hi => (hpre i hi).symm
    have hk := lemma_4_1_i hτ ε k
    have hk' := lemma_4_1_i hτ ε' k
    rcases archTree_step_diff hτ ε k hk with ⟨_, _, _, hle_ε⟩
    rcases archTree_step_diff hτ ε' k hk' with ⟨_, _, hgt_ε', _⟩
    have hphi_ε_hi := ((lemma_4_1_iii hτ ε).2 (k + 1)).2
    have hdecay_ε := archTree_height_decay hτ ε k
    have hphi_ε'_lo := ((lemma_4_1_iii hτ ε').2 (k + 1)).1
    have hHpos : (0 : ℝ) < ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) := by
      have := archEnv_hLow_pos τ k
      have h1 : 1 ≤ (archTreeNode τ ε k).height := le_trans this (le_trans hk.h_ge_low hk.h_ge_formula)
      positivity
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hle_ε
    simp only [ht, ↓reduceIte, hnode_eq] at hgt_ε'
    have hphi_ε'_gt : (archTreeNode τ ε' (k + 1)).val < archPhi τ ε' := by
      have h1 : (0 : ℝ) < (1 / 8 : ℝ) *
          ((archTreeNode τ ε' (k + 1)).height : ℝ) ^ (-(τ (archEnv τ (k + 1)).deg : ℤ)) := by
        have hk1' := lemma_4_1_i hτ ε' (k + 1)
        have := archEnv_hLow_pos τ (k + 1)
        have h1 : 1 ≤ (archTreeNode τ ε' (k + 1)).height := le_trans this (le_trans hk1'.h_ge_low hk1'.h_ge_formula)
        positivity
      linarith
    linarith
  have hinj : Function.Injective (archPhi τ) := by
    intro ε ε' heq
    by_contra hne
    have hex : ∃ i, ε i ≠ ε' i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    classical
    set k := Nat.find hex
    have hpre : ∀ i < k, ε i = ε' i := fun i hi => by
      by_contra h
      exact Nat.find_min hex hi h
    have hdiff : ε k ≠ ε' k := Nat.find_spec hex
    cases hεk : ε k <;> cases hε'k : ε' k
    · exact hdiff (hεk.trans hε'k.symm)
    · have h1 := hsep ε ε' k hpre hεk hε'k
      have hk := lemma_4_1_i hτ ε k
      have hHpos : (0 : ℝ) < ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) := by
        have := archEnv_hLow_pos τ k
        have h1 : 1 ≤ (archTreeNode τ ε k).height := le_trans this (le_trans hk.h_ge_low hk.h_ge_formula)
        positivity
      linarith
    · have h1 := hsep ε' ε k (fun i hi => (hpre i hi).symm) hε'k hεk
      have hk' := lemma_4_1_i hτ ε' k
      have hHpos : (0 : ℝ) < ((archTreeNode τ ε' k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) := by
        have := archEnv_hLow_pos τ k
        have h1 : 1 ≤ (archTreeNode τ ε' k).height := le_trans this (le_trans hk'.h_ge_low hk'.h_ge_formula)
        positivity
      linarith
    · exact hdiff (hεk.trans hε'k.symm)
  have hcont : Continuous (archPhi τ) := by
    rw [continuous_iff_continuousAt]
    intro ε
    rw [Metric.continuousAt_iff']
    intro δ hδ
    rcases exists_nat_gt δ⁻¹ with ⟨k, hk_gt⟩
    -- Neighborhood U = { ε' | ∀ i < k, ε' i = ε i }
    let U : Set (ℕ → Bool) := ⋂ i ∈ Finset.range k, (fun f : ℕ → Bool => f i) ⁻¹' {ε i}
    have hU_open : IsOpen U := by
      refine isOpen_biInter_finset fun i _ => ?_
      exact (isOpen_discrete _).preimage (continuous_apply i)
    have hU_mem : ε ∈ U := by
      simp only [U, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      intro i _; trivial
    refine Filter.mem_of_superset (hU_open.mem_nhds hU_mem) ?_
    intro ε' hε'
    have hpre : ∀ i < k, ε' i = ε i := by
      intro i hi
      simp only [U, Set.mem_iInter, Finset.mem_range, Set.mem_preimage, Set.mem_singleton_iff] at hε'
      exact hε' i hi
    have hnode_eq : archTreeNode τ ε' k = archTreeNode τ ε k := archTreeNode_congr_prefix τ hpre
    have hε_bds := (lemma_4_1_iii hτ ε).2 k
    have hε'_bds := (lemma_4_1_iii hτ ε').2 k
    rw [hnode_eq] at hε'_bds
    have hH_ge_k : (k : ℝ) < ((archTreeNode τ ε k).height : ℝ) := by
      have hk_inv := lemma_4_1_i hτ ε k
      have h1 : k < 2 ^ k := Nat.lt_two_pow_self
      have h2 : 2 ^ k ≤ 2 ^ (2 ^ k) := Nat.lt_two_pow_self.le
      have h3 : 2 ^ (2 ^ k) ≤ 16 ^ (2 ^ k) := Nat.pow_le_pow_left (by norm_num) _
      have h4 := archEnv_hLow_ge_sixteen_pow hτ k
      have h5 := le_trans hk_inv.h_ge_low hk_inv.h_ge_formula
      exact_mod_cast (by omega : k < (archTreeNode τ ε k).height)
    have hH_pow_lt : ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) < δ := by
      have hk_inv := lemma_4_1_i hτ ε k
      have hd : 2 ≤ (archEnv τ k).deg := (archEnv_deg_bounds τ k).1
      have hτ16 : 16 ≤ τ (archEnv τ k).deg := by have := hτ _ hd; nlinarith
      have hH1 : (1 : ℝ) ≤ ((archTreeNode τ ε k).height : ℝ) := by
        have := archEnv_hLow_pos τ k
        exact_mod_cast le_trans this (le_trans hk_inv.h_ge_low hk_inv.h_ge_formula)
      rw [zpow_neg, zpow_natCast]
      have hpow1 : ((archTreeNode τ ε k).height : ℝ) ≤ ((archTreeNode τ ε k).height : ℝ) ^ (τ (archEnv τ k).deg) := by
        calc _ = ((archTreeNode τ ε k).height : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ _ := pow_le_pow_right₀ hH1 (by omega)
      have hinv_lt : ((archTreeNode τ ε k).height : ℝ)⁻¹ < δ := by
        rw [inv_lt_comm₀ (by positivity) hδ]
        linarith
      exact lt_of_le_of_lt (inv_anti₀ (by positivity) hpow1) hinv_lt
    change dist (archPhi τ ε') (archPhi τ ε) < δ
    rw [Real.dist_eq, abs_lt]
    have hHpos : (0 : ℝ) < ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) := by
      have hk_inv := lemma_4_1_i hτ ε k
      have := archEnv_hLow_pos τ k
      have h1 : 1 ≤ (archTreeNode τ ε k).height := le_trans this (le_trans hk_inv.h_ge_low hk_inv.h_ge_formula)
      positivity
    constructor <;> linarith
  exact ⟨hsep, hinj, hcont⟩

/-- Explicit computable rational approximants `r_M(ε) ∈ ℚ` from Lemma 4.3(ii). -/
def archRatApprox (τ : ℕ → ℕ) (ε : ℕ → Bool) (M : ℕ) : ℚ :=
  let node := archTreeData τ ε M
  ((node.pInt : ℚ) + 1) / (2 ^ node.exp : ℚ)

/-- Lemma 4.3(ii): `|Φ(ε) - r_M(ε)| < 2^{-M}` for every `M ≥ 1`. -/
lemma lemma_4_3_ii {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (ε : ℕ → Bool) {M : ℕ}
    (hM : 1 ≤ M) :
    |archPhi τ ε - (archRatApprox τ ε M : ℝ)| < (2 : ℝ)⁻¹ ^ M := by
  have h1 := ((lemma_4_1_iii hτ ε).2 M).2
  have h1_pos := ((lemma_4_1_iii hτ ε).2 M).1
  have hM_inv := lemma_4_1_i hτ ε M
  have hd : 2 ≤ (archEnv τ M).deg := (archEnv_deg_bounds τ M).1
  have hτ16 : 16 ≤ τ (archEnv τ M).deg := by have := hτ _ hd; nlinarith
  have hHM_ge : 2 ^ M ≤ (archTreeNode τ ε M).height := by
    have h2m : 2 ^ M ≤ 16 ^ (2 ^ M) := by
      calc 2 ^ M ≤ 2 ^ (2 ^ M) := Nat.lt_two_pow_self.le
        _ ≤ 16 ^ (2 ^ M) := Nat.pow_le_pow_left (by norm_num) _
    exact le_trans h2m (le_trans (archEnv_hLow_ge_sixteen_pow hτ M) (le_trans hM_inv.h_ge_low hM_inv.h_ge_formula))
  have hpow_ge : (2 : ℝ) ^ M ≤ ((archTreeNode τ ε M).height : ℝ) ^ (τ (archEnv τ M).deg) := by
    have hHM1 : (1 : ℝ) ≤ ((archTreeNode τ ε M).height : ℝ) := by
      exact_mod_cast le_trans (Nat.one_le_pow M 2 (by norm_num)) hHM_ge
    calc (2 : ℝ) ^ M ≤ ((archTreeNode τ ε M).height : ℝ) := by exact_mod_cast hHM_ge
      _ = ((archTreeNode τ ε M).height : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ ((archTreeNode τ ε M).height : ℝ) ^ (τ (archEnv τ M).deg) := pow_le_pow_right₀ hHM1 (by omega)
  have hphi_close : archPhi τ ε - (archTreeNode τ ε M).val < (2 : ℝ)⁻¹ ^ (M + 1) := by
    calc archPhi τ ε - (archTreeNode τ ε M).val
        < (1 / 2 : ℝ) * ((archTreeNode τ ε M).height : ℝ) ^ (-(τ (archEnv τ M).deg : ℤ)) := h1
      _ = (2 : ℝ)⁻¹ * (((archTreeNode τ ε M).height : ℝ) ^ (τ (archEnv τ M).deg))⁻¹ := by
          rw [zpow_neg, zpow_natCast]; ring
      _ ≤ (2 : ℝ)⁻¹ * ((2 : ℝ) ^ M)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow_ge) (by positivity)
      _ = (2 : ℝ)⁻¹ ^ (M + 1) := by rw [pow_succ', inv_pow]
  have hqM_ge : 2 ^ M ≤ 2 ^ (archTreeNode τ ε M).exp := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
    have hq_low : (archEnv τ (m + 1)).qLow ≤ 2 ^ (archTreeNode τ ε (m + 1)).exp := hM_inv.q_ge_low
    have hlow_m : 16 ^ (2 ^ m) ≤ (archEnv τ m).hLow := archEnv_hLow_ge_sixteen_pow hτ m
    have hd_m : 2 ≤ (archEnv τ m).deg := (archEnv_deg_bounds τ m).1
    have hτ_m : 16 ≤ τ (archEnv τ m).deg := by have := hτ _ hd_m; nlinarith
    have hm_le : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    have h2m_le : 2 ^ (m + 1) ≤ 16 ^ (2 ^ m) := by
      calc 2 ^ (m + 1) ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by norm_num) hm_le
        _ ≤ 16 ^ (2 ^ m) := Nat.pow_le_pow_left (by norm_num) _
    have hpow_m : (archEnv τ m).hLow ≤ (archEnv τ m).hLow ^ (τ (archEnv τ m).deg) :=
      Nat.le_self_pow (by omega) _
    have hq_step : (archEnv τ m).hLow ^ (τ (archEnv τ m).deg) ≤ (archEnv τ (m + 1)).qLow := by
      simp only [archEnv, archEnvStep]
      exact Nat.le_mul_of_pos_left _ (by norm_num)
    exact le_trans h2m_le (le_trans hlow_m (le_trans hpow_m (le_trans hq_step hq_low)))
  have hrat_diff :
      (archTreeNode τ ε M).val - (archRatApprox τ ε M : ℝ) =
        (archEta (archEnv τ M).deg - 1) / (2 ^ (archTreeNode τ ε M).exp : ℝ) := by
    have hval_def : (archTreeNode τ ε M).val =
        (((archTreeData τ ε M).pInt : ℝ) + archEta (archEnv τ M).deg) /
          (2 ^ (archTreeData τ ε M).exp : ℝ) := rfl
    have hrat_def : (archRatApprox τ ε M : ℝ) =
        (((archTreeData τ ε M).pInt : ℝ) + 1) / (2 ^ (archTreeData τ ε M).exp : ℝ) := by
      unfold archRatApprox
      push_cast
      rfl
    rw [hval_def, hrat_def, ← sub_div]
    change (((archTreeData τ ε M).pInt : ℝ) + archEta (archEnv τ M).deg -
        (((archTreeData τ ε M).pInt : ℝ) + 1)) / (2 ^ (archTreeData τ ε M).exp : ℝ) =
      (archEta (archEnv τ M).deg - 1) / (2 ^ (archTreeData τ ε M).exp : ℝ)
    ring
  have hη_lo : 1 < archEta (archEnv τ M).deg := one_lt_archEta hd
  have hη_hi : archEta (archEnv τ M).deg < 3 / 2 := archEta_lt_three_halves hd
  have hqM_pos : (0 : ℝ) < (2 ^ (archTreeNode τ ε M).exp : ℝ) := by positivity
  have hrat_lt_val : (archRatApprox τ ε M : ℝ) < (archTreeNode τ ε M).val := by
    have : 0 < (archTreeNode τ ε M).val - (archRatApprox τ ε M : ℝ) := by
      rw [hrat_diff]
      exact div_pos (by linarith) hqM_pos
    linarith
  have hval_sub_rat : (archTreeNode τ ε M).val - (archRatApprox τ ε M : ℝ) < (2 : ℝ)⁻¹ ^ (M + 1) := by
    rw [hrat_diff]
    have hqM_ge_r : (2 : ℝ) ^ M ≤ (2 ^ (archTreeNode τ ε M).exp : ℝ) := by exact_mod_cast hqM_ge
    calc (archEta (archEnv τ M).deg - 1) / (2 ^ (archTreeNode τ ε M).exp : ℝ)
        < (1 / 2 : ℝ) / (2 ^ (archTreeNode τ ε M).exp : ℝ) :=
          div_lt_div_of_pos_right (by linarith) hqM_pos
      _ = (2 : ℝ)⁻¹ * (2 ^ (archTreeNode τ ε M).exp : ℝ)⁻¹ := by rw [div_eq_mul_inv]; ring
      _ ≤ (2 : ℝ)⁻¹ * ((2 : ℝ) ^ M)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hqM_ge_r) (by positivity)
      _ = (2 : ℝ)⁻¹ ^ (M + 1) := by rw [pow_succ', inv_pow]
  have hHpos : (0 : ℝ) < ((archTreeNode τ ε M).height : ℝ) ^ (-(τ (archEnv τ M).deg : ℤ)) := by
    have := Nat.one_le_pow M 2 (by norm_num)
    have : 1 ≤ (archTreeNode τ ε M).height := le_trans this hHM_ge
    positivity
  have hphi_gt : (archTreeNode τ ε M).val < archPhi τ ε := by linarith
  have hhalf : (2 : ℝ)⁻¹ ^ (M + 1) + (2 : ℝ)⁻¹ ^ (M + 1) = (2 : ℝ)⁻¹ ^ M := by
    rw [pow_succ']; ring
  rw [abs_of_pos (by linarith)]
  linarith

/-! ## Part 4: Subsections 5.1–5.3 — Height Cutoffs, Bounded Gaps, and Transcendence Measures -/

/-- Elementary Lipschitz bound for integer polynomials on `[0, 2]`:
`|P(x) - P(y)| ≤ n^2 * 2^n * H(P) * |x - y|` for `P.natDegree ≤ n` (`n ≥ 1`) and `x, y ∈ [0, 2]`. -/
lemma poly_eval_sub_abs_le_on_Icc (P : Polynomial ℤ) {n : ℕ} (hn : 1 ≤ n) (hdeg : P.natDegree ≤ n)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (hy0 : 0 ≤ y) (hy2 : y ≤ 2) :
    |Polynomial.aeval x P - Polynomial.aeval y P| ≤
      (n : ℝ) ^ 2 * (2 : ℝ) ^ n * (polyHeight P : ℝ) * |x - y| := by
  have hdiff : Polynomial.aeval x P - Polynomial.aeval y P =
      ∑ j ∈ Finset.range (n + 1), (P.coeff j : ℝ) * (x ^ j - y ^ j) := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
        Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
        ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_sub]
  rw [hdiff, Finset.sum_range_succ']
  simp only [pow_zero, sub_self, mul_zero, add_zero]
  calc |∑ j ∈ Finset.range n, (P.coeff (j + 1) : ℝ) * (x ^ (j + 1) - y ^ (j + 1))|
      ≤ ∑ j ∈ Finset.range n, |(P.coeff (j + 1) : ℝ) * (x ^ (j + 1) - y ^ (j + 1))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range n, (polyHeight P : ℝ) * ((n : ℝ) * (2 : ℝ) ^ n * |x - y|) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_lt : j < n := Finset.mem_range.mp hj
        rw [abs_mul]
        have hc : |(P.coeff (j + 1) : ℝ)| ≤ (polyHeight P : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          exact_mod_cast coeff_natAbs_le_polyHeight P (j + 1)
        have hpow : |x ^ (j + 1) - y ^ (j + 1)| ≤ (n : ℝ) * (2 : ℝ) ^ n * |x - y| := by
          have hfac : x ^ (j + 1) - y ^ (j + 1) =
              (x - y) * ∑ i ∈ Finset.range (j + 1), x ^ i * y ^ (j - i) := by
            rw [mul_comm]
            simpa [Nat.add_sub_cancel] using (geom_sum₂_mul x y (j + 1)).symm
          rw [hfac, abs_mul, mul_comm |x - y|]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          calc |∑ i ∈ Finset.range (j + 1), x ^ i * y ^ (j - i)|
              ≤ ∑ i ∈ Finset.range (j + 1), |x ^ i * y ^ (j - i)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i ∈ Finset.range (j + 1), (2 : ℝ) ^ n := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                rw [abs_of_nonneg (mul_nonneg (pow_nonneg hx0 i) (pow_nonneg hy0 (j - i)))]
                calc x ^ i * y ^ (j - i)
                    ≤ 2 ^ i * 2 ^ (j - i) := mul_le_mul (pow_le_pow_left₀ hx0 hx2 i)
                      (pow_le_pow_left₀ hy0 hy2 (j - i)) (pow_nonneg hy0 _) (by positivity)
                  _ = (2 : ℝ) ^ (i + (j - i)) := (pow_add 2 i (j - i)).symm
                  _ = (2 : ℝ) ^ j := by rw [Nat.add_sub_of_le hi_le]
                  _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hj_lt.le
            _ = ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n := by simp
            _ ≤ (n : ℝ) * (2 : ℝ) ^ n := by
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j + 1 ≤ n)) (by positivity)
        exact mul_le_mul hc hpow (abs_nonneg _) (Nat.cast_nonneg _)
    _ = (n : ℝ) ^ 2 * (2 : ℝ) ^ n * (polyHeight P : ℝ) * |x - y| := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- Helper: coefficient of `(C p + X)^j`. -/
private lemma coeff_C_add_X_pow (p_int : ℤ) (j m : ℕ) :
    ((Polynomial.C p_int + Polynomial.X) ^ j).coeff m =
      if m ≤ j then (j.choose m : ℤ) * p_int ^ (j - m) else 0 := by
  have hexp : (Polynomial.C p_int + Polynomial.X) ^ j =
      ∑ i ∈ Finset.range (j + 1),
        Polynomial.C ((j.choose i : ℤ) * p_int ^ (j - i)) * Polynomial.X ^ i := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_mul, map_pow, map_natCast]
    ring
  rw [hexp, Polynomial.finsetSum_coeff]
  by_cases hm : m ≤ j
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_single m]
    · rw [Polynomial.coeff_C_mul_X_pow]; simp
    · intro i _ him; rw [Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm him]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot
  · simp only [hm, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    have him : m ≠ i := by
      intro heq; subst heq
      exact hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    rw [Polynomial.coeff_C_mul_X_pow]; simp [him]

/-- Helper: `∑_{j=0}^n 4^j ≤ 4^{n+1}`. -/
private lemma sum_four_pow_le (n : ℕ) : ∑ j ∈ Finset.range (n + 1), 4 ^ j ≤ 4 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hpow : 4 ^ (n + 1 + 1) = 4 * 4 ^ (n + 1) := by rw [pow_succ']
    omega

/-- Height cutoff `B_k(n)` from (5.1). -/
noncomputable def archB (τ : ℕ → ℕ) (ε : ℕ → Bool) (n k : ℕ) : ℝ :=
  (c2Arch n (archEnv τ k).deg / (2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) *
    ((2 ^ (archTreeNode τ ε k).exp : ℕ) : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
    ((archTreeNode τ ε k).height : ℝ) ^ (τ (archEnv τ k).deg : ℝ)) ^
      (((n : ℝ) + 3 / 2)⁻¹)

/-- Lemma 5.1(i): Polynomial lower bound at `α_k(ε)` for `n < d_k`. -/
lemma lemma_5_1_i {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (ε : ℕ → Bool)
    {n k : ℕ} (hn : 1 ≤ n) (hnd : n < (archEnv τ k).deg)
    (P : Polynomial ℤ) (hP0 : P ≠ 0) (hPdeg : P.natDegree ≤ n) :
    c2Arch n (archEnv τ k).deg *
      ((2 ^ (archTreeNode τ ε k).exp : ℕ) : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
      (polyHeight P : ℝ) ^ (-((n : ℝ) + 1 / 2)) ≤
        |Polynomial.aeval (archTreeNode τ ε k).val P| := by
  have hk := lemma_4_1_i hτ ε k
  set d := (archEnv τ k).deg
  set q : ℕ := 2 ^ (archTreeNode τ ε k).exp
  set p_int : ℤ := (archTreeNode τ ε k).pInt
  set η : ℝ := archEta d
  have hd : 2 ≤ d := (archEnv_deg_bounds τ k).1
  have hq_pos : 0 < q := pow_pos (by norm_num) _
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hp_pos : 0 ≤ p_int := hk.p_pos.le
  have hp_le : p_int.natAbs ≤ 2 * q := by
    have h1 : p_int ≤ 2 * (q : ℤ) := hk.p_lt.le
    omega
  -- Define Q(Y) = q^n P((p + Y)/q) ∈ ℤ[Y]
  let Q : Polynomial ℤ :=
    ∑ j ∈ Finset.range (n + 1),
      Polynomial.C (P.coeff j * (q : ℤ) ^ (n - j)) * (Polynomial.C p_int + Polynomial.X) ^ j
  -- Degree of Q is ≤ n
  have hQdeg : Q.natDegree ≤ n := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
    intro j hj
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine le_trans (Polynomial.natDegree_pow_le) ?_
    have hlin : (Polynomial.C p_int + Polynomial.X).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · rw [Polynomial.natDegree_C]; omega
      · rw [Polynomial.natDegree_X]
    nlinarith
  -- Q ≠ 0 because Q(q * X - p) = q^n * P(X)
  have hQ0 : Q ≠ 0 := by
    intro h0
    have hcomp : Q.comp (Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p_int) =
        Polynomial.C ((q : ℤ) ^ n) * P := by
      dsimp only [Q]
      rw [Polynomial.sum_comp]
      have hterm : ∀ j ∈ Finset.range (n + 1),
          (Polynomial.C (P.coeff j * (q : ℤ) ^ (n - j)) * (Polynomial.C p_int + Polynomial.X) ^ j).comp
            (Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p_int) =
          Polynomial.C ((q : ℤ) ^ n) * (Polynomial.C (P.coeff j) * Polynomial.X ^ j) := by
        intro j hj
        have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
          Polynomial.add_comp, Polynomial.X_comp]
        have hcancel : Polynomial.C p_int + (Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p_int) =
            Polynomial.C (q : ℤ) * Polynomial.X := by ring
        rw [hcancel, mul_pow, ← map_pow]
        have hqpow : (q : ℤ) ^ (n - j) * (q : ℤ) ^ j = (q : ℤ) ^ n := by
          rw [← pow_add, Nat.sub_add_cancel hj_le]
        calc Polynomial.C (P.coeff j * (q : ℤ) ^ (n - j)) * (Polynomial.C ((q : ℤ) ^ j) * Polynomial.X ^ j)
            = Polynomial.C (P.coeff j * ((q : ℤ) ^ (n - j) * (q : ℤ) ^ j)) * Polynomial.X ^ j := by
                simp only [map_mul]; ring
          _ = Polynomial.C ((q : ℤ) ^ n) * (Polynomial.C (P.coeff j) * Polynomial.X ^ j) := by
                rw [hqpow]; simp only [map_mul]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
          ← Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hPdeg)]
    rw [h0, Polynomial.zero_comp] at hcomp
    have hqn_ne : Polynomial.C ((q : ℤ) ^ n) ≠ 0 := by
      rw [Ne, Polynomial.C_eq_zero]
      exact pow_ne_zero n (by exact_mod_cast hq_pos.ne')
    exact hP0 ((mul_eq_zero.mp hcomp.symm).resolve_left hqn_ne)
  -- Evaluation identity: Q(η) = q^n * P(α_k)
  have hQ_eval : Polynomial.aeval η Q = (q : ℝ) ^ n * Polynomial.aeval (archTreeNode τ ε k).val P := by
    have hval_eq : (archTreeNode τ ε k).val = ((p_int : ℝ) + η) / (q : ℝ) := by
      cases k <;> simp [archTreeNode, p_int, q, η, d, archEnv, archEnvInit]
    rw [hval_eq, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hPdeg), Finset.mul_sum]
    dsimp only [Q]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [map_mul, map_pow, map_add, Polynomial.aeval_C, Polynomial.aeval_X,
      eq_intCast, map_intCast, map_natCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast, zsmul_eq_mul]
    rw [div_pow]
    have hq_split : (q : ℝ) ^ n = (q : ℝ) ^ (n - j) * (q : ℝ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj_le]
    rw [hq_split]
    field_simp [hq_pos_r.ne']
  -- Height bound: polyHeight Q ≤ 4^(n + 1) * polyHeight P * q^n
  have hQH : polyHeight Q ≤ 4 ^ (n + 1) * polyHeight P * q ^ n := by
    rw [polyHeight_le_iff]
    intro m
    dsimp only [Q]
    rw [Polynomial.finsetSum_coeff]
    calc (∑ j ∈ Finset.range (n + 1),
            (Polynomial.C (P.coeff j * (q : ℤ) ^ (n - j)) * (Polynomial.C p_int + Polynomial.X) ^ j).coeff m).natAbs
        ≤ ∑ j ∈ Finset.range (n + 1),
            ((Polynomial.C (P.coeff j * (q : ℤ) ^ (n - j)) * (Polynomial.C p_int + Polynomial.X) ^ j).coeff m).natAbs :=
          (by
            clear hQdeg hQ0 hQ_eval
            induction Finset.range (n + 1) using Finset.induction_on with
            | empty => simp
            | @insert a s has ih =>
              rw [Finset.sum_insert has, Finset.sum_insert has]
              exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _))
      _ ≤ ∑ j ∈ Finset.range (n + 1), polyHeight P * q ^ n * 4 ^ j := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [Polynomial.coeff_C_mul, coeff_C_add_X_pow]
          split_ifs with hmj
          · rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
                Int.natAbs_natCast, Int.natAbs_natCast]
            have hc1 : (P.coeff j).natAbs ≤ polyHeight P := coeff_natAbs_le_polyHeight P j
            have hc2 : j.choose m ≤ 2 ^ j := by
              rw [← Nat.sum_range_choose j]
              exact Finset.single_le_sum (f := fun k => j.choose k) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hmj))
            have hc3 : p_int.natAbs ^ (j - m) ≤ (2 * q) ^ j := by
              calc p_int.natAbs ^ (j - m) ≤ (2 * q) ^ (j - m) := Nat.pow_le_pow_left hp_le _
                _ ≤ (2 * q) ^ j := Nat.pow_le_pow_right (by omega) (Nat.sub_le j m)
            have hc4 : q ^ (n - j) * (2 ^ j * (2 * q) ^ j) = q ^ n * 4 ^ j := by
              have h24 : 2 ^ j * 2 ^ j = 4 ^ j := by rw [← mul_pow]; norm_num
              have hqn : q ^ (n - j) * q ^ j = q ^ n := by rw [← pow_add, Nat.sub_add_cancel hj_le]
              calc q ^ (n - j) * (2 ^ j * (2 * q) ^ j)
                  = (q ^ (n - j) * q ^ j) * (2 ^ j * 2 ^ j) := by rw [mul_pow]; ring
                _ = q ^ n * 4 ^ j := by rw [hqn, h24]
            calc (P.coeff j).natAbs * q ^ (n - j) * (j.choose m * p_int.natAbs ^ (j - m))
                ≤ polyHeight P * q ^ (n - j) * (2 ^ j * (2 * q) ^ j) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_right _ hc1) (Nat.mul_le_mul hc2 hc3)
              _ = polyHeight P * (q ^ (n - j) * (2 ^ j * (2 * q) ^ j)) := by ring
              _ = polyHeight P * q ^ n * 4 ^ j := by rw [hc4]; ring
          · simp
      _ = polyHeight P * q ^ n * ∑ j ∈ Finset.range (n + 1), 4 ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ polyHeight P * q ^ n * 4 ^ (n + 1) := Nat.mul_le_mul_left _ (sum_four_pow_le n)
      _ = 4 ^ (n + 1) * polyHeight P * q ^ n := by ring
  -- Apply Theorem 1.4(i) to Q at η = (1 + 1 / archM d)^(1 / d)
  have h14 := theorem_1_4_arch d n (archM d) hd hn hnd (padeC_pow_le_archM hd hnd) Q hQ0 hQdeg
  have hη_def : η = (1 + (1 : ℝ) / (archM d : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) := rfl
  rw [← hη_def, hQ_eval, abs_mul, abs_of_pos (pow_pos hq_pos_r n)] at h14
  have hH_pos : (0 : ℝ) < (polyHeight P : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (polyHeight_pos_of_ne_zero hP0)
  have hQH_pos : (0 : ℝ) < (polyHeight Q : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (polyHeight_pos_of_ne_zero hQ0)
  have hQH_r : (polyHeight Q : ℝ) ≤ (4 : ℝ) ^ (n + 1) * (polyHeight P : ℝ) * (q : ℝ) ^ n := by
    exact_mod_cast hQH
  have hrpow_anti : ((4 : ℝ) ^ (n + 1) * (polyHeight P : ℝ) * (q : ℝ) ^ n) ^ (-((n : ℝ) + 1 / 2)) ≤
      (polyHeight Q : ℝ) ^ (-((n : ℝ) + 1 / 2)) :=
    Real.rpow_le_rpow_of_nonpos hQH_pos hQH_r (by linarith)
  have hc1_pos : 0 < c1Arch n (archM d) := c1Arch_pos n (archM d) hn (by have := archM_ge_two d; omega)
  have hQ_lb : c1Arch n (archM d) *
      ((4 : ℝ) ^ (n + 1) * (polyHeight P : ℝ) * (q : ℝ) ^ n) ^ (-((n : ℝ) + 1 / 2)) ≤
      (q : ℝ) ^ n * |Polynomial.aeval (archTreeNode τ ε k).val P| :=
    le_trans (mul_le_mul_of_nonneg_left hrpow_anti hc1_pos.le) h14
  have hsplit : ((4 : ℝ) ^ (n + 1) * (polyHeight P : ℝ) * (q : ℝ) ^ n) ^ (-((n : ℝ) + 1 / 2)) =
      (4 : ℝ) ^ (-(((n : ℝ) + 1) * ((n : ℝ) + 1 / 2))) *
      (polyHeight P : ℝ) ^ (-((n : ℝ) + 1 / 2)) *
      (q : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 1 / 2))) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (4 : ℝ) (n + 1), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (q : ℝ) n, ← Real.rpow_mul hq_pos_r.le]
    push_cast
    ring_nf
  rw [hsplit] at hQ_lb
  have hdiv : c2Arch n d * (q : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
      (polyHeight P : ℝ) ^ (-((n : ℝ) + 1 / 2)) =
      ((q : ℝ) ^ n)⁻¹ * (c1Arch n (archM d) *
        ((4 : ℝ) ^ (-(((n : ℝ) + 1) * ((n : ℝ) + 1 / 2))) *
        (polyHeight P : ℝ) ^ (-((n : ℝ) + 1 / 2)) *
        (q : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 1 / 2))))) := by
    unfold c2Arch
    have hqcomb : ((q : ℝ) ^ n)⁻¹ * (q : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 1 / 2))) =
        (q : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) := by
      rw [← Real.rpow_natCast (q : ℝ) n, ← Real.rpow_neg hq_pos_r.le,
          ← Real.rpow_add hq_pos_r]
      congr 1; ring
    calc c1Arch n (archM d) * (4 : ℝ) ^ (-(((n : ℝ) + 1) * ((n : ℝ) + 1 / 2))) *
          (q : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) * (polyHeight P : ℝ) ^ (-((n : ℝ) + 1 / 2))
        = c1Arch n (archM d) * (4 : ℝ) ^ (-(((n : ℝ) + 1) * ((n : ℝ) + 1 / 2))) *
          (((q : ℝ) ^ n)⁻¹ * (q : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 1 / 2)))) *
          (polyHeight P : ℝ) ^ (-((n : ℝ) + 1 / 2)) := by rw [hqcomb]
      _ = _ := by ring
  rw [hdiv]
  have := mul_le_mul_of_nonneg_left hQ_lb (inv_nonneg.mpr (pow_nonneg hq_pos_r.le n))
  simpa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hq_pos_r.ne')] using this

/-- Lemma 5.1(ii): Transfer from `α_k(ε)` to `Φ(ε)` when `H(P) ≤ B_k(n)`. -/
lemma lemma_5_1_ii {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (ε : ℕ → Bool)
    {n k : ℕ} (hn : 1 ≤ n) (hnd : n < (archEnv τ k).deg)
    (P : Polynomial ℤ) (hP0 : P ≠ 0) (hPdeg : P.natDegree ≤ n)
    (hH_le : (polyHeight P : ℝ) ≤ archB τ ε n k) :
    (1 / 2 : ℝ) * |Polynomial.aeval (archTreeNode τ ε k).val P| ≤
      |Polynomial.aeval (archPhi τ ε) P| := by
  have hk := lemma_4_1_i hτ ε k
  have hphi := lemma_4_1_iii hτ ε
  have h51i := lemma_5_1_i hτ ε hn hnd P hP0 hPdeg
  have hH_pos : (0 : ℝ) < (polyHeight P : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (polyHeight_pos_of_ne_zero hP0)
  have hHk_pos : (0 : ℝ) < ((archTreeNode τ ε k).height : ℝ) := by
    have := archEnv_hLow_pos τ k
    exact_mod_cast lt_of_lt_of_le (by omega) (le_trans hk.h_ge_low hk.h_ge_formula)
  have hlip := poly_eval_sub_abs_le_on_Icc P hn hPdeg (x := archPhi τ ε) (y := (archTreeNode τ ε k).val)
    (by linarith [hphi.1.1]) (by linarith [hphi.1.2])
    (by linarith [hk.val_gt]) (by linarith [hk.val_lt])
  have hdist_lt : |archPhi τ ε - (archTreeNode τ ε k).val| <
      ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℝ)) := by
    have hpos : 0 < archPhi τ ε - (archTreeNode τ ε k).val := by
      have h1 := (hphi.2 k).1
      have : (0 : ℝ) < (1 / 8 : ℝ) * ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) := by
        positivity
      linarith
    rw [abs_of_pos hpos]
    have hhi := (hphi.2 k).2
    have hz : ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℤ)) =
        ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℝ)) := by
      rw [← Real.rpow_intCast]; simp
    rw [hz] at hhi
    have : (0 : ℝ) < ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℝ)) := by positivity
    linarith
  have hdiff_le : |Polynomial.aeval (archPhi τ ε) P - Polynomial.aeval (archTreeNode τ ε k).val P| ≤
      (n : ℝ) ^ 2 * (2 : ℝ) ^ n * (polyHeight P : ℝ) *
        ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℝ)) :=
    le_trans hlip (mul_le_mul_of_nonneg_left hdist_lt.le (by positivity))
  -- From H ≤ B_k(n), raise to power (n + 3/2)
  have hpow_le : (polyHeight P : ℝ) ^ ((n : ℝ) + 3 / 2) ≤
      c2Arch n (archEnv τ k).deg / (2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) *
        ((2 ^ (archTreeNode τ ε k).exp : ℕ) : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
        ((archTreeNode τ ε k).height : ℝ) ^ (τ (archEnv τ k).deg : ℝ) := by
    have hbase_pos : 0 < c2Arch n (archEnv τ k).deg / (2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) *
        ((2 ^ (archTreeNode τ ε k).exp : ℕ) : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
        ((archTreeNode τ ε k).height : ℝ) ^ (τ (archEnv τ k).deg : ℝ) := by
      have := c2Arch_pos n (archEnv τ k).deg hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity
    have hr := Real.rpow_le_rpow hH_pos.le hH_le (by positivity : (0 : ℝ) ≤ (n : ℝ) + 3 / 2)
    unfold archB at hr
    rw [← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ (by positivity), Real.rpow_one] at hr
    exact hr
  have herr_le : (n : ℝ) ^ 2 * (2 : ℝ) ^ n * (polyHeight P : ℝ) *
      ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℝ)) ≤
      (1 / 2 : ℝ) * (c2Arch n (archEnv τ k).deg *
        ((2 ^ (archTreeNode τ ε k).exp : ℕ) : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
        (polyHeight P : ℝ) ^ (-((n : ℝ) + 1 / 2))) := by
    have h1 : (2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) * (polyHeight P : ℝ) ^ ((n : ℝ) + 3 / 2) ≤
        c2Arch n (archEnv τ k).deg *
          ((2 ^ (archTreeNode τ ε k).exp : ℕ) : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
          ((archTreeNode τ ε k).height : ℝ) ^ (τ (archEnv τ k).deg : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hden_pos : (0 : ℝ) < 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by positivity
      have := mul_le_mul_of_nonneg_left hpow_le hden_pos.le
      have hcancel : (2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) *
          (c2Arch n (archEnv τ k).deg / (2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) *
            ((2 ^ (archTreeNode τ ε k).exp : ℕ) : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
            ((archTreeNode τ ε k).height : ℝ) ^ (τ (archEnv τ k).deg : ℝ)) =
          c2Arch n (archEnv τ k).deg *
            ((2 ^ (archTreeNode τ ε k).exp : ℕ) : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
            ((archTreeNode τ ε k).height : ℝ) ^ (τ (archEnv τ k).deg : ℝ) := by
        field_simp
      linarith
    have hmul := mul_le_mul_of_nonneg_right h1
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (Real.rpow_nonneg hH_pos.le (-((n : ℝ) + 1 / 2))))
        (Real.rpow_nonneg hHk_pos.le (-(τ (archEnv τ k).deg : ℝ))))
    have hH_comb : (polyHeight P : ℝ) ^ ((n : ℝ) + 3 / 2) * (polyHeight P : ℝ) ^ (-((n : ℝ) + 1 / 2)) =
        (polyHeight P : ℝ) := by
      rw [← Real.rpow_add hH_pos]
      have : (n : ℝ) + 3 / 2 + -((n : ℝ) + 1 / 2) = 1 := by ring
      rw [this, Real.rpow_one]
    have hHk_comb : ((archTreeNode τ ε k).height : ℝ) ^ (τ (archEnv τ k).deg : ℝ) *
        ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℝ)) = 1 := by
      rw [← Real.rpow_add hHk_pos, add_neg_cancel, Real.rpow_zero]
    calc (n : ℝ) ^ 2 * (2 : ℝ) ^ n * (polyHeight P : ℝ) *
          ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℝ))
        = (2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) *
          ((polyHeight P : ℝ) ^ ((n : ℝ) + 3 / 2) * (polyHeight P : ℝ) ^ (-((n : ℝ) + 1 / 2))) *
          ((1 / 2 : ℝ) * ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℝ))) := by
            rw [hH_comb]; ring
      _ = (2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) * (polyHeight P : ℝ) ^ ((n : ℝ) + 3 / 2) *
          (1 / 2 * (polyHeight P : ℝ) ^ (-((n : ℝ) + 1 / 2)) *
            ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℝ))) := by ring
      _ ≤ c2Arch n (archEnv τ k).deg *
          ((2 ^ (archTreeNode τ ε k).exp : ℕ) : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
          ((archTreeNode τ ε k).height : ℝ) ^ (τ (archEnv τ k).deg : ℝ) *
          (1 / 2 * (polyHeight P : ℝ) ^ (-((n : ℝ) + 1 / 2)) *
            ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℝ))) := hmul
      _ = (1 / 2 : ℝ) * (c2Arch n (archEnv τ k).deg *
          ((2 ^ (archTreeNode τ ε k).exp : ℕ) : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
          (polyHeight P : ℝ) ^ (-((n : ℝ) + 1 / 2))) *
          (((archTreeNode τ ε k).height : ℝ) ^ (τ (archEnv τ k).deg : ℝ) *
            ((archTreeNode τ ε k).height : ℝ) ^ (-(τ (archEnv τ k).deg : ℝ))) := by ring
      _ = _ := by rw [hHk_comb, mul_one]
  have htri : |Polynomial.aeval (archTreeNode τ ε k).val P| -
      |Polynomial.aeval (archPhi τ ε) P - Polynomial.aeval (archTreeNode τ ε k).val P| ≤
      |Polynomial.aeval (archPhi τ ε) P| := by
    have := abs_sub_abs_le_abs_sub (Polynomial.aeval (archTreeNode τ ε k).val P) (Polynomial.aeval (archPhi τ ε) P)
    rw [abs_sub_comm] at this
    linarith
  linarith

/-- Lemma 5.1(iii): Bounds (5.3) on `B_k(n)`, strict monotonicity, and divergence to `+∞`. -/
lemma lemma_5_1_iii {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (hτ_mono : ∀ d₁ d₂, 2 ≤ d₁ → d₁ ≤ d₂ → τ d₁ ≤ τ d₂) (ε : ℕ → Bool)
    {n k : ℕ} (hn : 1 ≤ n) (hnd : n < (archEnv τ k).deg) :
    ((archTreeNode τ ε k).height : ℝ) ^ ((τ (archEnv τ k).deg : ℝ) / (2 * ((n : ℝ) + 3 / 2))) ≤
      archB τ ε n k ∧
    archB τ ε n k ≤
      ((archTreeNode τ ε k).height : ℝ) ^ ((τ (archEnv τ k).deg : ℝ) / ((n : ℝ) + 3 / 2)) := by
  have hk := lemma_4_1_i hτ ε k
  set d := (archEnv τ k).deg
  set Hk : ℝ := ((archTreeNode τ ε k).height : ℝ)
  set qk : ℝ := ((2 ^ (archTreeNode τ ε k).exp : ℕ) : ℝ)
  have hd : 2 ≤ d := (archEnv_deg_bounds τ k).1
  have hτ2 : 16 ≤ τ 2 := by have := hτ 2 (by norm_num); omega
  have hτd : 4 * d ^ 2 ≤ τ d := hτ d hd
  have hHk1 : (1 : ℝ) ≤ Hk := by
    dsimp only [Hk]
    have := archEnv_hLow_pos τ k
    exact_mod_cast le_trans this (le_trans hk.h_ge_low hk.h_ge_formula)
  have hHk_pos : 0 < Hk := by linarith
  have hqk1 : (1 : ℝ) ≤ qk := by dsimp only [qk]; exact_mod_cast Nat.one_le_pow _ 2 (by norm_num)
  have hqk_pos : 0 < qk := by linarith
  have hn32_pos : (0 : ℝ) < (n : ℝ) + 3 / 2 := by positivity
  -- Upper bound: c2 / (2 n^2 2^n) * qk^{-n(n+3/2)} ≤ 1
  have hupper : archB τ ε n k ≤ Hk ^ ((τ d : ℝ) / ((n : ℝ) + 3 / 2)) := by
    unfold archB
    have hfac1 : c2Arch n d / (2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) ≤ 1 := by
      have hc2_lt := c2Arch_lt_one n d hn
      have hden_ge : (1 : ℝ) ≤ 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        nlinarith
      rw [div_le_one (by linarith)]
      linarith
    have hfac2 : qk ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) ≤ 1 := by
      calc qk ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2)))
          ≤ qk ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hqk1 (by nlinarith)
        _ = 1 := Real.rpow_zero _
    have hinner : c2Arch n d / (2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) *
        qk ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) * Hk ^ (τ d : ℝ) ≤ Hk ^ (τ d : ℝ) := by
      have hprod1 : c2Arch n d / (2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) *
          qk ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) ≤ 1 := by
        have hc2_pos := c2Arch_pos n d hn
        have h1pos : 0 ≤ c2Arch n d / (2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) := by positivity
        nlinarith
      simpa using mul_le_mul_of_nonneg_right hprod1 (Real.rpow_nonneg hHk_pos.le (τ d : ℝ))
    have hr := Real.rpow_le_rpow (by
      have := c2Arch_pos n d hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity) hinner (inv_nonneg.mpr hn32_pos.le)
    rw [← Real.rpow_mul hHk_pos.le, ← div_eq_mul_inv] at hr
    exact hr
  -- Lower bound: qk ≤ Hk^(1/d), so qk^{-n(n+3/2)} ≥ Hk^{-(1/4) τ d}, and Hk^{(1/4) τ d} ≥ 2 n^2 2^n / c2
  have hqk_le_Hk : qk ≤ Hk ^ ((1 : ℝ) / (d : ℝ)) := by
    have h1 : (2 ^ (archTreeNode τ ε k).exp) ^ d ≤ (archTreeNode τ ε k).height := by
      have hm2 : 2 ≤ archM d := archM_ge_two d
      have h2 := hk.h_ge_formula
      have h3 : (2 ^ (archTreeNode τ ε k).exp) ^ d ≤ archM d * (2 ^ (archTreeNode τ ε k).exp) ^ d :=
        Nat.le_mul_of_pos_left _ (by omega)
      exact le_trans h3 h2
    have h1_r : qk ^ (d : ℝ) ≤ Hk := by
      dsimp only [qk, Hk]; rw [Real.rpow_natCast]; exact_mod_cast h1
    have hr := Real.rpow_le_rpow (by positivity) h1_r (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    rw [← Real.rpow_mul hqk_pos.le, mul_one_div_cancel (by exact_mod_cast (by omega : d ≠ 0)),
        Real.rpow_one] at hr
    exact hr
  have hqk_neg_ge : Hk ^ (-((1 / 4 : ℝ) * (τ d : ℝ))) ≤ qk ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) := by
    have h1 : (Hk ^ ((1 : ℝ) / (d : ℝ))) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) ≤
        qk ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) :=
      Real.rpow_le_rpow_of_nonpos hqk_pos hqk_le_Hk (by nlinarith)
    rw [← Real.rpow_mul hHk_pos.le] at h1
    have hexp_le : -((1 / 4 : ℝ) * (τ d : ℝ)) ≤ (1 : ℝ) / (d : ℝ) * -((n : ℝ) * ((n : ℝ) + 3 / 2)) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hnd_r : (n : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hnd
      have hτd_r : 4 * (d : ℝ) ^ 2 ≤ (τ d : ℝ) := by exact_mod_cast hτd
      have hmul : (n : ℝ) * ((n : ℝ) + 3 / 2) ≤ (d : ℝ) * ((1 / 4 : ℝ) * (τ d : ℝ)) := by nlinarith
      have hdiv : (n : ℝ) * ((n : ℝ) + 3 / 2) / (d : ℝ) ≤ (1 / 4 : ℝ) * (τ d : ℝ) :=
        (div_le_iff₀ hd_pos).mpr (by linarith)
      linarith [show (1 : ℝ) / (d : ℝ) * -((n : ℝ) * ((n : ℝ) + 3 / 2)) =
        -((n : ℝ) * ((n : ℝ) + 3 / 2) / (d : ℝ)) by ring]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hHk1 hexp_le) h1
  have hgate_Hk : 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n / c2Arch n d ≤ Hk ^ ((1 / 4 : ℝ) * (τ d : ℝ)) := by
    by_cases hd2 : d = 2
    · have hn1_eq : n = 1 := by omega
      subst hn1_eq
      have hτd16 : (16 : ℝ) ≤ (τ d : ℝ) := by exact_mod_cast (by nlinarith : 16 ≤ τ d)
      have hHk_ge0 : ((archM 2 * (2 ^ archE1) ^ 2 : ℕ) : ℝ) ≤ Hk := by
        dsimp only [Hk]
        have h0 : archM 2 * (2 ^ archE1) ^ 2 ≤ (archEnv τ k).hLow := (archEnv_hLow_strictMono hτ).monotone (Nat.zero_le k)
        have h1 : (archEnv τ k).hLow ≤ (archTreeNode τ ε k).height := le_trans hk.h_ge_low hk.h_ge_formula
        exact_mod_cast le_trans h0 h1
      have h4 : (4 : ℝ) / c2Arch 1 2 ≤ Hk ^ (4 : ℝ) := by
        calc (4 : ℝ) / c2Arch 1 2
            ≤ ((archM 2 * (2 ^ archE1) ^ 2 : ℕ) : ℝ) ^ 4 := archE1_spec
          _ ≤ Hk ^ 4 := pow_le_pow_left₀ (by positivity) hHk_ge0 4
          _ = Hk ^ (4 : ℝ) := (Real.rpow_natCast Hk 4).symm
      rw [hd2]
      calc 2 * ((1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ 1 / c2Arch 1 2
          = 4 / c2Arch 1 2 := by norm_num
        _ ≤ Hk ^ (4 : ℝ) := h4
        _ ≤ Hk ^ ((1 / 4 : ℝ) * (τ 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hHk1 (by rw [hd2] at hτd16; linarith)
    · have hd3 : 3 ≤ d := by omega
      rcases lemma_4_2_iii_env hτ hd3 with ⟨hk1, hT_le⟩
      have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
      have hprev_inv := lemma_4_1_i hτ ε (k - 1)
      have hT_le_Hprev : (archT τ d : ℝ) ≤ ((archTreeNode τ ε (k - 1)).height : ℝ) := by
        have h1 : (archEnv τ (k - 1)).hLow ≤ (archTreeNode τ ε (k - 1)).height :=
          le_trans hprev_inv.h_ge_low hprev_inv.h_ge_formula
        exact_mod_cast le_trans hT_le h1
      have hstep := archTree_step_diff hτ ε (k - 1) hprev_inv
      have hq_ge : 32 * (archTreeNode τ ε (k - 1)).height ^ (τ (archEnv τ (k - 1)).deg) ≤
          2 ^ (archTreeNode τ ε k).exp := by
        rw [hk_eq]; exact hstep.1
      have hHk_ge_pow : ((archTreeNode τ ε (k - 1)).height : ℝ) ^ (d * τ (archEnv τ (k - 1)).deg) ≤ Hk := by
        have h1 : (archTreeNode τ ε (k - 1)).height ^ (d * τ (archEnv τ (k - 1)).deg) ≤
            (2 ^ (archTreeNode τ ε k).exp) ^ d := by
          rw [mul_comm, pow_mul]
          refine Nat.pow_le_pow_left (le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) hq_ge) d
        have h2 : (2 ^ (archTreeNode τ ε k).exp) ^ d ≤ (archTreeNode τ ε k).height :=
          le_trans (Nat.le_mul_of_pos_left _ (show 0 < archM d by have := archM_ge_two d; omega)) hk.h_ge_formula
        dsimp only [Hk]
        exact_mod_cast le_trans h1 h2
      have hHprev1 : (1 : ℝ) ≤ ((archTreeNode τ ε (k - 1)).height : ℝ) := by
        have := two_le_archT τ d; linarith [show (2 : ℝ) ≤ (archT τ d : ℝ) by exact_mod_cast this]
      have hτprev_ge : τ 2 ≤ τ (archEnv τ (k - 1)).deg :=
        hτ_mono 2 _ (by norm_num) (archEnv_deg_bounds τ (k - 1)).1
      have hT_spec := (archT_spec hτ2 hd3 hn hnd).1
      have hT1 : (1 : ℝ) ≤ (archT τ d : ℝ) := by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) (two_le_archT τ d)
      have hexp1 : (τ 2 : ℝ) / (2 * ((d : ℝ) + 2)) ≤ (τ 2 : ℝ) := by
        have h1 : (1 : ℝ) ≤ 2 * ((d : ℝ) + 2) := by linarith [show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d]
        exact div_le_self (by positivity) h1
      have hexp2 : (τ 2 : ℝ) ≤ (1 / 4 : ℝ) * (τ d : ℝ) * ((d * τ (archEnv τ (k - 1)).deg : ℕ) : ℝ) := by
        have hτd36 : (36 : ℝ) ≤ (τ d : ℝ) := by
          have : 36 ≤ 4 * d ^ 2 := by nlinarith
          exact_mod_cast le_trans this hτd
        have hτp_r : (τ 2 : ℝ) ≤ (τ (archEnv τ (k - 1)).deg : ℝ) := by exact_mod_cast hτprev_ge
        have hd3_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
        push_cast
        have hmul1 : (1 : ℝ) ≤ (1 / 4 : ℝ) * (τ d : ℝ) * (d : ℝ) := by nlinarith
        nlinarith
      calc 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n / c2Arch n d
          ≤ (archT τ d : ℝ) ^ ((τ 2 : ℝ) / (2 * ((d : ℝ) + 2))) := hT_spec
        _ ≤ (archT τ d : ℝ) ^ (τ 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 hexp1
        _ ≤ ((archTreeNode τ ε (k - 1)).height : ℝ) ^ (τ 2 : ℝ) :=
            Real.rpow_le_rpow (by linarith) hT_le_Hprev (by positivity)
        _ ≤ ((archTreeNode τ ε (k - 1)).height : ℝ) ^
              ((1 / 4 : ℝ) * (τ d : ℝ) * ((d * τ (archEnv τ (k - 1)).deg : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hHprev1 hexp2
        _ = (((archTreeNode τ ε (k - 1)).height : ℝ) ^ (d * τ (archEnv τ (k - 1)).deg)) ^
              ((1 / 4 : ℝ) * (τ d : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_comm]
        _ ≤ Hk ^ ((1 / 4 : ℝ) * (τ d : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hHk_ge_pow (by positivity)
  have hlower : Hk ^ ((τ d : ℝ) / (2 * ((n : ℝ) + 3 / 2))) ≤ archB τ ε n k := by
    unfold archB
    have hc2_pos := c2Arch_pos n d hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hden_pos : (0 : ℝ) < 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by positivity
    have h1 : 1 ≤ c2Arch n d / (2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) * Hk ^ ((1 / 4 : ℝ) * (τ d : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hgate_Hk (div_pos hc2_pos hden_pos).le
      have hcancel : c2Arch n d / (2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) *
          (2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n / c2Arch n d) = 1 := by field_simp
      linarith
    have hinner : Hk ^ ((1 / 2 : ℝ) * (τ d : ℝ)) ≤
        c2Arch n d / (2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) *
        qk ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) * Hk ^ (τ d : ℝ) := by
      have hsplit : Hk ^ (τ d : ℝ) = Hk ^ ((1 / 4 : ℝ) * (τ d : ℝ)) *
          (Hk ^ ((1 / 4 : ℝ) * (τ d : ℝ)) * Hk ^ ((1 / 2 : ℝ) * (τ d : ℝ))) := by
        rw [← Real.rpow_add hHk_pos, ← Real.rpow_add hHk_pos]; congr 1; ring
      have hcancel_q : Hk ^ (-((1 / 4 : ℝ) * (τ d : ℝ))) * Hk ^ ((1 / 4 : ℝ) * (τ d : ℝ)) = 1 := by
        rw [← Real.rpow_add hHk_pos, neg_add_cancel, Real.rpow_zero]
      calc Hk ^ ((1 / 2 : ℝ) * (τ d : ℝ))
          = 1 * (1 * Hk ^ ((1 / 2 : ℝ) * (τ d : ℝ))) := by ring
        _ ≤ (c2Arch n d / (2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) * Hk ^ ((1 / 4 : ℝ) * (τ d : ℝ))) *
              (Hk ^ (-((1 / 4 : ℝ) * (τ d : ℝ))) * Hk ^ ((1 / 4 : ℝ) * (τ d : ℝ)) *
                Hk ^ ((1 / 2 : ℝ) * (τ d : ℝ))) := by
            rw [hcancel_q, one_mul]
            have := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hHk_pos.le ((1 / 2 : ℝ) * (τ d : ℝ)))
            simpa [one_mul] using this
        _ ≤ (c2Arch n d / (2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) * Hk ^ ((1 / 4 : ℝ) * (τ d : ℝ))) *
              (qk ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) * Hk ^ ((1 / 4 : ℝ) * (τ d : ℝ)) *
                Hk ^ ((1 / 2 : ℝ) * (τ d : ℝ))) := by
            gcongr
        _ = c2Arch n d / (2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) *
              qk ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
              (Hk ^ ((1 / 4 : ℝ) * (τ d : ℝ)) * (Hk ^ ((1 / 4 : ℝ) * (τ d : ℝ)) * Hk ^ ((1 / 2 : ℝ) * (τ d : ℝ)))) := by
            ring
        _ = _ := by rw [← hsplit]
    have hr := Real.rpow_le_rpow (by positivity) hinner (inv_nonneg.mpr hn32_pos.le)
    rw [← Real.rpow_mul hHk_pos.le] at hr
    have hexp : (1 / 2 : ℝ) * (τ d : ℝ) * ((n : ℝ) + 3 / 2)⁻¹ = (τ d : ℝ) / (2 * ((n : ℝ) + 3 / 2)) := by
      field_simp
    rwa [hexp] at hr
  exact ⟨hlower, hupper⟩

/-- Strict monotonicity of `q_k(ε) = 2 ^ (archTreeNode τ ε k).exp`. -/
lemma archTree_q_strictMono {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (ε : ℕ → Bool) :
    StrictMono (fun k => 2 ^ (archTreeNode τ ε k).exp) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have hk := lemma_4_1_i hτ ε k
  have hstep := archTree_step_diff hτ ε k hk
  have hd : 2 ≤ (archEnv τ k).deg := (archEnv_deg_bounds τ k).1
  have hτ16 : 16 ≤ τ (archEnv τ k).deg := by have := hτ _ hd; nlinarith
  have hq_le_H : 2 ^ (archTreeNode τ ε k).exp ≤ (archTreeNode τ ε k).height := by
    have h1 : 2 ^ (archTreeNode τ ε k).exp ≤ (2 ^ (archTreeNode τ ε k).exp) ^ (archEnv τ k).deg :=
      Nat.le_self_pow (by omega) _
    have h2 : (2 ^ (archTreeNode τ ε k).exp) ^ (archEnv τ k).deg ≤
        archM (archEnv τ k).deg * (2 ^ (archTreeNode τ ε k).exp) ^ (archEnv τ k).deg :=
      Nat.le_mul_of_pos_left _ (by have := archM_ge_two (archEnv τ k).deg; omega)
    exact le_trans (le_trans h1 h2) hk.h_ge_formula
  have hH_le_pow : (archTreeNode τ ε k).height ≤ (archTreeNode τ ε k).height ^ (τ (archEnv τ k).deg) :=
    Nat.le_self_pow (by omega) _
  have hq_pos : 0 < 2 ^ (archTreeNode τ ε k).exp := pow_pos (by norm_num) _
  have := hstep.1
  omega

/-- Exponent `E(n) := ∏_{d=2}^n (d * τ_d)` from (5.4). -/
def archE (τ : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∏ d ∈ Finset.Icc 2 n, (d * τ d)

lemma archE_pos {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (n : ℕ) : 1 ≤ archE τ n := by
  unfold archE
  exact Nat.succ_le_of_lt (Finset.prod_pos fun d hd => by
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
    have := hτ d hd2
    nlinarith)

/-- Constant `M^*(n) := max(64, max_{2 ≤ d ≤ n} 64 * (2 * m_d * 4^d)^{τ_d})` from (5.4). -/
def archMStar (τ : ℕ → ℕ) (n : ℕ) : ℕ :=
  max 64 ((Finset.Icc 2 n).sup fun d => 64 * (2 * archM d * 4 ^ d) ^ (τ d))

lemma archMStar_ge_64 (τ : ℕ → ℕ) (n : ℕ) : 64 ≤ archMStar τ n := le_max_left _ _

/-- Constant `K_1(n) := 64^{E(n)} * M^*(n)^{n * E(n)}` from Proposition 5.2. -/
def archK1 (τ : ℕ → ℕ) (n : ℕ) : ℕ :=
  64 ^ (archE τ n) * (archMStar τ n) ^ (n * archE τ n)

lemma archK1_pos {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (n : ℕ) : 1 ≤ archK1 τ n := by
  unfold archK1
  have h1 : 1 ≤ 64 ^ archE τ n := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 1 ≤ archMStar τ n ^ (n * archE τ n) := Nat.one_le_pow _ _ (by have := archMStar_ge_64 τ n; omega)
  exact Nat.mul_pos h1 h2

/-- Proposition 5.2: Bounded-gap denominator growth between consecutive indices `k₁ < k₂` with
`k₁ ≥ K_0(n)` and `d_{k₁}, d_{k₂} > n`. -/
lemma proposition_5_2 {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (ε : ℕ → Bool)
    {n k₁ k₂ : ℕ} (hn : 1 ≤ n) (hk₁_ge : archK0 τ hτ n ≤ k₁) (hk₁₂ : k₁ < k₂)
    (hd₁ : n < (archEnv τ k₁).deg) (hd₂ : n < (archEnv τ k₂).deg)
    (hconsec : ∀ j, k₁ < j → j < k₂ → (archEnv τ j).deg ≤ n) :
    2 ^ (archTreeNode τ ε k₂).exp ≤
      archK1 τ n * ((archTreeNode τ ε k₁).height ^ (τ (archEnv τ k₁).deg)) ^ (archE τ n) := by
  have hk₁_inv := lemma_4_1_i hτ ε k₁
  have hq_k1_succ : 2 ^ (archTreeNode τ ε (k₁ + 1)).exp ≤
      64 * (archTreeNode τ ε k₁).height ^ (τ (archEnv τ k₁).deg) :=
    (archTree_step_diff hτ ε k₁ hk₁_inv).2.1.le
  have hE1 : 1 ≤ archE τ n := archE_pos hτ n
  have hM64 : 64 ≤ archMStar τ n := archMStar_ge_64 τ n
  rcases lemma_4_2_ii hτ hn hk₁_ge hk₁₂ hd₁ hd₂ hconsec with rfl | ⟨hk₂_eq, hmid, _⟩
  · -- Case k₂ = k₁ + 1
    have h64 : 64 ≤ 64 ^ (archE τ n) := Nat.le_self_pow (by omega) 64
    have hM1 : 1 ≤ (archMStar τ n) ^ (n * archE τ n) := Nat.one_le_pow _ _ (by omega)
    have hH1 : (archTreeNode τ ε k₁).height ^ (τ (archEnv τ k₁).deg) ≤
        ((archTreeNode τ ε k₁).height ^ (τ (archEnv τ k₁).deg)) ^ (archE τ n) :=
      Nat.le_self_pow (by omega) _
    calc 2 ^ (archTreeNode τ ε (k₁ + 1)).exp
        ≤ 64 * (archTreeNode τ ε k₁).height ^ (τ (archEnv τ k₁).deg) := hq_k1_succ
      _ ≤ (64 ^ (archE τ n) * (archMStar τ n) ^ (n * archE τ n)) *
            ((archTreeNode τ ε k₁).height ^ (τ (archEnv τ k₁).deg)) ^ (archE τ n) := by
          refine Nat.mul_le_mul ?_ hH1
          calc 64 ≤ 64 ^ (archE τ n) := h64
            _ = 64 ^ (archE τ n) * 1 := (mul_one _).symm
            _ ≤ 64 ^ (archE τ n) * (archMStar τ n) ^ (n * archE τ n) := Nat.mul_le_mul_left _ hM1
  · -- Case k₂ = k₁ + n with d_{k₁+r} = r + 1 for 1 ≤ r < n
    set B0 := 64 * (archTreeNode τ ε k₁).height ^ (τ (archEnv τ k₁).deg)
    have hiter : ∀ r, r ≤ n - 1 →
        let Pr := ∏ d ∈ Finset.Icc 2 (r + 1), (d * τ d)
        2 ^ (archTreeNode τ ε (k₁ + 1 + r)).exp ≤ (archMStar τ n) ^ (r * Pr) * B0 ^ Pr := by
      intro r
      induction r with
      | zero =>
        intro _
        simp only [zero_mul, pow_zero, one_mul, Nat.add_zero]
        have hIcc : Finset.Icc 2 1 = ∅ := by decide
        rw [hIcc, Finset.prod_empty, pow_one]
        exact hq_k1_succ
      | succ r ih =>
        intro hr
        have hprev := ih (by omega)
        set Pr := ∏ d ∈ Finset.Icc 2 (r + 1), (d * τ d)
        set d := r + 2
        have hd_mem : d ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hd_eq : (archEnv τ (k₁ + 1 + r)).deg = d := by
          have := hmid (r + 1) (by omega) (by omega)
          rw [show k₁ + 1 + r = k₁ + (r + 1) by omega]
          exact this
        have hPsucc : ∏ x ∈ Finset.Icc 2 (r + 1 + 1), (x * τ x) = Pr * (d * τ d) := by
          have hIcc : Finset.Icc 2 (r + 1 + 1) = insert d (Finset.Icc 2 (r + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert, d]; omega
          rw [hIcc, Finset.prod_insert (by simp [d]), mul_comm]
        have hinv_r := lemma_4_1_i hτ ε (k₁ + 1 + r)
        have hstep_r := (archTree_step_diff hτ ε (k₁ + 1 + r) hinv_r).2.1.le
        have hHr_le : (archTreeNode τ ε (k₁ + 1 + r)).height ≤
            2 * archM d * 4 ^ d * (2 ^ (archTreeNode τ ε (k₁ + 1 + r)).exp) ^ d := by
          have h1 := hinv_r.h_le_formula
          rw [hd_eq, mul_pow] at h1
          simpa [mul_assoc] using h1
        have hM_ge : 64 * (2 * archM d * 4 ^ d) ^ (τ d) ≤ archMStar τ n :=
          le_trans (Finset.le_sup (f := fun d => 64 * (2 * archM d * 4 ^ d) ^ (τ d)) hd_mem)
            (le_max_right _ _)
        have hq_step : 2 ^ (archTreeNode τ ε (k₁ + 1 + (r + 1))).exp ≤
            archMStar τ n * (2 ^ (archTreeNode τ ε (k₁ + 1 + r)).exp) ^ (d * τ d) := by
          rw [show k₁ + 1 + (r + 1) = (k₁ + 1 + r) + 1 by omega]
          calc 2 ^ (archTreeNode τ ε ((k₁ + 1 + r) + 1)).exp
              ≤ 64 * (archTreeNode τ ε (k₁ + 1 + r)).height ^ (τ (archEnv τ (k₁ + 1 + r)).deg) := hstep_r
            _ = 64 * (archTreeNode τ ε (k₁ + 1 + r)).height ^ (τ d) := by rw [hd_eq]
            _ ≤ 64 * (2 * archM d * 4 ^ d * (2 ^ (archTreeNode τ ε (k₁ + 1 + r)).exp) ^ d) ^ (τ d) :=
                Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hHr_le _)
            _ = (64 * (2 * archM d * 4 ^ d) ^ (τ d)) *
                  (2 ^ (archTreeNode τ ε (k₁ + 1 + r)).exp) ^ (d * τ d) := by
                rw [mul_pow, ← pow_mul]; ring
            _ ≤ archMStar τ n * (2 ^ (archTreeNode τ ε (k₁ + 1 + r)).exp) ^ (d * τ d) :=
                Nat.mul_le_mul_right _ hM_ge
        have hPr_pos : 1 ≤ Pr * (d * τ d) := by
          have h1 : 1 ≤ Pr := Nat.succ_le_of_lt (Finset.prod_pos fun x hx => by
            have hx2 : 2 ≤ x := (Finset.mem_Icc.mp hx).1
            have := hτ x hx2; nlinarith)
          have h2 : 1 ≤ d * τ d := by
            have hd2 : 2 ≤ d := by omega
            have := hτ d hd2
            nlinarith
          exact Nat.mul_pos h1 h2
        dsimp only
        rw [hPsucc]
        calc 2 ^ (archTreeNode τ ε (k₁ + 1 + (r + 1))).exp
            ≤ archMStar τ n * (2 ^ (archTreeNode τ ε (k₁ + 1 + r)).exp) ^ (d * τ d) := hq_step
          _ ≤ archMStar τ n * ((archMStar τ n) ^ (r * Pr) * B0 ^ Pr) ^ (d * τ d) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprev _)
          _ = (archMStar τ n) ^ (1 + r * (Pr * (d * τ d))) * B0 ^ (Pr * (d * τ d)) := by
              rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_succ']
              congr 2; ring
          _ ≤ (archMStar τ n) ^ ((r + 1) * (Pr * (d * τ d))) * B0 ^ (Pr * (d * τ d)) := by
              refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) ?_)
              nlinarith
    have hfinal := hiter (n - 1) le_rfl
    have hidx : k₁ + 1 + (n - 1) = k₂ := by omega
    have hIcc_eq : (n - 1) + 1 = n := by omega
    dsimp only at hfinal
    rw [hidx, hIcc_eq] at hfinal
    change 2 ^ (archTreeNode τ ε k₂).exp ≤
      (archMStar τ n) ^ ((n - 1) * archE τ n) * B0 ^ (archE τ n) at hfinal
    have hM_mono : (archMStar τ n) ^ ((n - 1) * archE τ n) ≤ (archMStar τ n) ^ (n * archE τ n) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (Nat.sub_le n 1))
    calc 2 ^ (archTreeNode τ ε k₂).exp
        ≤ (archMStar τ n) ^ ((n - 1) * archE τ n) * B0 ^ (archE τ n) := hfinal
      _ ≤ (archMStar τ n) ^ (n * archE τ n) * B0 ^ (archE τ n) := Nat.mul_le_mul_right _ hM_mono
      _ = archK1 τ n * ((archTreeNode τ ε k₁).height ^ (τ (archEnv τ k₁).deg)) ^ (archE τ n) := by
          unfold archK1; dsimp only [B0]; rw [mul_pow]; ring

/-- Transcendence measure exponent `C_n` from (5.5). -/
noncomputable def archC (τ : ℕ → ℕ) (n : ℕ) : ℝ :=
  2 * (n : ℝ) * ((n : ℝ) + 3 / 2) ^ 2 * (archE τ n : ℝ) + (n : ℝ) + 3 / 2

/-- Transcendence measure constant `c_n` from (5.6). -/
noncomputable def archc (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * c2Arch n (n + 1) *
    min (((archEnv τ (archK0 τ hτ n)).qHigh : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))))
        ((archK1 τ n : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))))

lemma archC_pos {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) {n : ℕ} (hn : 1 ≤ n) :
    0 < archC τ n := by
  unfold archC
  have hE : (1 : ℝ) ≤ (archE τ n : ℝ) := by exact_mod_cast archE_pos hτ n
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  positivity

lemma archc_pos {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) {n : ℕ} (hn : 1 ≤ n) :
    0 < archc τ hτ n := by
  unfold archc
  have hc2 := c2Arch_pos n (n + 1) hn
  have hK1 : (0 : ℝ) < (archK1 τ n : ℝ) := by exact_mod_cast (by have := archK1_pos hτ n; omega : 0 < archK1 τ n)
  have hqHigh : (0 : ℝ) < ((archEnv τ (archK0 τ hτ n)).qHigh : ℝ) := by
    have hinv := lemma_4_1_i hτ (fun _ => false) (archK0 τ hτ n)
    have hq1 : 1 ≤ (archEnv τ (archK0 τ hτ n)).qHigh :=
      le_trans (Nat.one_le_pow _ 2 (by norm_num)) hinv.q_le_high
    exact_mod_cast (by omega : 0 < (archEnv τ (archK0 τ hτ n)).qHigh)
  have hmin : 0 < min (((archEnv τ (archK0 τ hτ n)).qHigh : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))))
      ((archK1 τ n : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2)))) :=
    lt_min (Real.rpow_pos_of_pos hqHigh _) (Real.rpow_pos_of_pos hK1 _)
  positivity

/-- Proposition 5.3: Uniform transcendence measure on `Φ({0,1}^ℕ)`:
`|P(Φ(ε))| ≥ c_n * H(P)^{-C_n}` for all `n ≥ 1`, `ε : ℕ → Bool`, and nonzero `P ∈ ℤ[X]` of degree `≤ n`. -/
theorem proposition_5_3 {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (hτ_mono : ∀ d₁ d₂, 2 ≤ d₁ → d₁ ≤ d₂ → τ d₁ ≤ τ d₂) (ε : ℕ → Bool)
    {n : ℕ} (hn : 1 ≤ n) (P : Polynomial ℤ) (hP0 : P ≠ 0) (hPdeg : P.natDegree ≤ n) :
    archc τ hτ n * (polyHeight P : ℝ) ^ (-archC τ n) ≤ |Polynomial.aeval (archPhi τ ε) P| := by
  set H : ℝ := (polyHeight P : ℝ)
  have hH1 : (1 : ℝ) ≤ H := by dsimp only [H]; exact_mod_cast polyHeight_pos_of_ne_zero hP0
  have hH_pos : 0 < H := by linarith
  set k0 := archK0 τ hτ n
  have hk0_deg : (archEnv τ k0).deg = n + 1 := archK0_deg hτ hn
  have hC_ge : (n : ℝ) + 1 / 2 ≤ archC τ n := by
    unfold archC
    have hprod : (0 : ℝ) ≤ 2 * (n : ℝ) * ((n : ℝ) + 3 / 2) ^ 2 * (archE τ n : ℝ) := by positivity
    linarith
  by_cases hsmall : H ≤ archB τ ε n k0
  · -- Case 1: H ≤ B_{K_0(n)}(n)
    have h51i := lemma_5_1_i hτ ε hn (by omega : n < (archEnv τ k0).deg) P hP0 hPdeg
    have h51ii := lemma_5_1_ii hτ ε hn (by omega : n < (archEnv τ k0).deg) P hP0 hPdeg hsmall
    rw [hk0_deg] at h51i
    have hk0_inv := lemma_4_1_i hτ ε k0
    have hq_pos : (0 : ℝ) < ((2 ^ (archTreeNode τ ε k0).exp : ℕ) : ℝ) := by positivity
    have hq_le : ((2 ^ (archTreeNode τ ε k0).exp : ℕ) : ℝ) ≤ ((archEnv τ k0).qHigh : ℝ) := by
      exact_mod_cast hk0_inv.q_le_high
    have hq_rpow : ((archEnv τ k0).qHigh : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) ≤
        ((2 ^ (archTreeNode τ ε k0).exp : ℕ) : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) :=
      Real.rpow_le_rpow_of_nonpos hq_pos hq_le (by nlinarith)
    have hH_rpow : H ^ (-archC τ n) ≤ H ^ (-((n : ℝ) + 1 / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
    have hc2_pos := c2Arch_pos n (n + 1) hn
    calc archc τ hτ n * H ^ (-archC τ n)
        ≤ ((1 / 2 : ℝ) * c2Arch n (n + 1) *
            ((archEnv τ k0).qHigh : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2)))) * H ^ (-archC τ n) := by
          unfold archc
          gcongr
          exact min_le_left _ _
      _ ≤ ((1 / 2 : ℝ) * c2Arch n (n + 1) *
            ((2 ^ (archTreeNode τ ε k0).exp : ℕ) : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2)))) *
            H ^ (-((n : ℝ) + 1 / 2)) := by
          gcongr
      _ = (1 / 2 : ℝ) * (c2Arch n (n + 1) *
            ((2 ^ (archTreeNode τ ε k0).exp : ℕ) : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
            H ^ (-((n : ℝ) + 1 / 2))) := by ring
      _ ≤ (1 / 2 : ℝ) * |Polynomial.aeval (archTreeNode τ ε k0).val P| :=
          mul_le_mul_of_nonneg_left h51i (by norm_num)
      _ ≤ |Polynomial.aeval (archPhi τ ε) P| := h51ii
  · -- Case 2: H > B_{K_0(n)}(n)
    push Not at hsmall
    -- Show there exists k ≥ k0 with deg k > n and H ≤ B_k(n)
    have hex : ∃ k : ℕ, k0 ≤ k ∧ n < (archEnv τ k).deg ∧ H ≤ archB τ ε n k := by
      rcases exists_nat_gt H with ⟨M, hM⟩
      rcases lemma_4_2_i hτ (show 2 ≤ n + 1 by omega) (max k0 M) with ⟨k, hk_ge, hk_deg⟩
      refine ⟨k, le_trans (le_max_left _ _) hk_ge, by omega, ?_⟩
      have h51iii := (lemma_5_1_iii hτ hτ_mono ε hn (by omega : n < (archEnv τ k).deg)).1
      have hk_inv := lemma_4_1_i hτ ε k
      have hHk_ge : (M : ℝ) ≤ ((archTreeNode τ ε k).height : ℝ) := by
        have h1 : M ≤ k := le_trans (le_max_right _ _) hk_ge
        have h2 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
        have h3 : 2 ^ k ≤ 2 ^ (2 ^ k) := Nat.lt_two_pow_self.le
        have h4 : 2 ^ (2 ^ k) ≤ 16 ^ (2 ^ k) := Nat.pow_le_pow_left (by norm_num) _
        have h5 := archEnv_hLow_ge_sixteen_pow hτ k
        have h6 := le_trans hk_inv.h_ge_low hk_inv.h_ge_formula
        exact_mod_cast (by omega : M ≤ (archTreeNode τ ε k).height)
      have hHk1 : (1 : ℝ) ≤ ((archTreeNode τ ε k).height : ℝ) := by
        have := archEnv_hLow_pos τ k
        exact_mod_cast le_trans this (le_trans hk_inv.h_ge_low hk_inv.h_ge_formula)
      have hexp1 : (1 : ℝ) ≤ (τ (archEnv τ k).deg : ℝ) / (2 * ((n : ℝ) + 3 / 2)) := by
        rw [one_le_div (by positivity)]
        have hτd : 4 * (n + 1) ^ 2 ≤ τ (archEnv τ k).deg := by rw [hk_deg]; exact hτ (n + 1) (by omega)
        have hτd_r : 4 * ((n : ℝ) + 1) ^ 2 ≤ (τ (archEnv τ k).deg : ℝ) := by exact_mod_cast hτd
        nlinarith
      calc H ≤ (M : ℝ) := hM.le
        _ ≤ ((archTreeNode τ ε k).height : ℝ) := hHk_ge
        _ = ((archTreeNode τ ε k).height : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((archTreeNode τ ε k).height : ℝ) ^ ((τ (archEnv τ k).deg : ℝ) / (2 * ((n : ℝ) + 3 / 2))) :=
            Real.rpow_le_rpow_of_exponent_le hHk1 hexp1
        _ ≤ archB τ ε n k := h51iii
    classical
    set k₂ := Nat.find hex
    have hk₂_spec := Nat.find_spec hex
    have hk₂_ge : k0 ≤ k₂ := hk₂_spec.1
    have hd₂ : n < (archEnv τ k₂).deg := hk₂_spec.2.1
    have hH_le_B2 : H ≤ archB τ ε n k₂ := hk₂_spec.2.2
    have hk₂_gt : k0 < k₂ := by
      rcases eq_or_lt_of_le hk₂_ge with heq | hlt
      · exfalso; rw [← heq] at hH_le_B2; linarith
      · exact hlt
    -- Let k₁ be the largest index in [k0, k₂) with deg k₁ > n
    let S := (Finset.Ico k0 k₂).filter fun j => n < (archEnv τ j).deg
    have hS_ne : S.Nonempty := ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hk₂_gt⟩, by omega⟩⟩
    set k₁ := S.max' hS_ne
    have hk₁_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
    have hk₁_ge : k0 ≤ k₁ := (Finset.mem_Ico.mp hk₁_mem.1).1
    have hk₁₂ : k₁ < k₂ := (Finset.mem_Ico.mp hk₁_mem.1).2
    have hd₁ : n < (archEnv τ k₁).deg := hk₁_mem.2
    have hconsec : ∀ j, k₁ < j → j < k₂ → (archEnv τ j).deg ≤ n := by
      intro j hj1 hj2
      by_contra hgt
      push Not at hgt
      have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hj2⟩, hgt⟩
      have := Finset.le_max' S j hj_mem
      omega
    have hB1_lt_H : archB τ ε n k₁ < H := by
      by_contra hle
      push Not at hle
      exact Nat.find_min hex hk₁₂ ⟨hk₁_ge, hd₁, hle⟩
    -- Apply Lemma 5.1(i)-(ii) at k₂
    have h51i := lemma_5_1_i hτ ε hn hd₂ P hP0 hPdeg
    have h51ii := lemma_5_1_ii hτ ε hn hd₂ P hP0 hPdeg hH_le_B2
    -- Bound q_{k₂} via Proposition 5.2 and Lemma 5.1(iii) at k₁
    have h51iii_1 := (lemma_5_1_iii hτ hτ_mono ε hn hd₁).1
    have hHk1_pos : (0 : ℝ) < ((archTreeNode τ ε k₁).height : ℝ) := by
      have hk1_inv := lemma_4_1_i hτ ε k₁
      have := archEnv_hLow_pos τ k₁
      exact_mod_cast lt_of_lt_of_le (by omega) (le_trans hk1_inv.h_ge_low hk1_inv.h_ge_formula)
    have hHk1_pow_lt : ((archTreeNode τ ε k₁).height : ℝ) ^ (τ (archEnv τ k₁).deg : ℝ) <
        H ^ (2 * ((n : ℝ) + 3 / 2)) := by
      have h1 : ((archTreeNode τ ε k₁).height : ℝ) ^ ((τ (archEnv τ k₁).deg : ℝ) / (2 * ((n : ℝ) + 3 / 2))) < H :=
        lt_of_le_of_lt h51iii_1 hB1_lt_H
      have h2 := Real.rpow_lt_rpow (by positivity) h1 (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 3 / 2))
      rw [← Real.rpow_mul hHk1_pos.le, div_mul_cancel₀ _ (by positivity)] at h2
      exact h2
    have hprop52 := proposition_5_2 hτ ε hn hk₁_ge hk₁₂ hd₁ hd₂ hconsec
    have hq2_le : ((2 ^ (archTreeNode τ ε k₂).exp : ℕ) : ℝ) ≤
        (archK1 τ n : ℝ) * H ^ (2 * ((n : ℝ) + 3 / 2) * (archE τ n : ℝ)) := by
      have hprop52_r : ((2 ^ (archTreeNode τ ε k₂).exp : ℕ) : ℝ) ≤
          (archK1 τ n : ℝ) * (((archTreeNode τ ε k₁).height : ℝ) ^ (τ (archEnv τ k₁).deg)) ^ (archE τ n) := by
        exact_mod_cast hprop52
      have hpow_le : (((archTreeNode τ ε k₁).height : ℝ) ^ (τ (archEnv τ k₁).deg)) ^ (archE τ n) ≤
          H ^ (2 * ((n : ℝ) + 3 / 2) * (archE τ n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hHk1_pos.le]
        calc ((archTreeNode τ ε k₁).height : ℝ) ^ ((τ (archEnv τ k₁).deg : ℝ) * (archE τ n : ℝ))
            = (((archTreeNode τ ε k₁).height : ℝ) ^ (τ (archEnv τ k₁).deg : ℝ)) ^ (archE τ n : ℝ) :=
              Real.rpow_mul hHk1_pos.le _ _
          _ ≤ (H ^ (2 * ((n : ℝ) + 3 / 2))) ^ (archE τ n : ℝ) :=
              Real.rpow_le_rpow (by positivity) hHk1_pow_lt.le (Nat.cast_nonneg _)
          _ = H ^ (2 * ((n : ℝ) + 3 / 2) * (archE τ n : ℝ)) := (Real.rpow_mul hH_pos.le _ _).symm
      exact le_trans hprop52_r (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _))
    -- Show c2Arch n (deg k₂) ≥ c2Arch n (n + 1) * H⁻¹
    have hc2_lb : c2Arch n (n + 1) * H⁻¹ ≤ c2Arch n (archEnv τ k₂).deg := by
      rcases lemma_4_2_ii hτ hn hk₁_ge hk₁₂ hd₁ hd₂ hconsec with hk2_succ | ⟨_, _, hd2_eq⟩
      · -- k₂ = k₁ + 1
        by_cases hd2_n1 : (archEnv τ k₂).deg = n + 1
        · rw [hd2_n1]
          have hinv_le : H⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH1
          simpa using mul_le_mul_of_nonneg_left hinv_le (c2Arch_pos n (n + 1) hn).le
        · have hd2_ge3 : 3 ≤ (archEnv τ k₂).deg := by omega
          have hgate := (lemma_4_2_iii_env hτ hd2_ge3).2
          have hpred : k₂ - 1 = k₁ := by omega
          rw [hpred] at hgate
          have hk1_inv := lemma_4_1_i hτ ε k₁
          have hT_le_Hk1 : (archT τ (archEnv τ k₂).deg : ℝ) ≤ ((archTreeNode τ ε k₁).height : ℝ) :=
            by exact_mod_cast le_trans hgate (le_trans hk1_inv.h_ge_low hk1_inv.h_ge_formula)
          have hτ2 : 16 ≤ τ 2 := by have := hτ 2 (by norm_num); omega
          have hT_spec := (archT_spec hτ2 hd2_ge3 hn hd₂).2.2
          have hτ1_ge : τ 2 ≤ τ (archEnv τ k₁).deg :=
            hτ_mono 2 _ (by norm_num) (archEnv_deg_bounds τ k₁).1
          have hHk1_1 : (1 : ℝ) ≤ ((archTreeNode τ ε k₁).height : ℝ) := by
            have := archEnv_hLow_pos τ k₁
            exact_mod_cast le_trans this (le_trans hk1_inv.h_ge_low hk1_inv.h_ge_formula)
          have hinv_lt_H : (c2Arch n (archEnv τ k₂).deg)⁻¹ < H := by
            calc (c2Arch n (archEnv τ k₂).deg)⁻¹
                < (archT τ (archEnv τ k₂).deg : ℝ) ^ ((τ 2 : ℝ) / (2 * ((n : ℝ) + 3 / 2))) := hT_spec
              _ ≤ ((archTreeNode τ ε k₁).height : ℝ) ^ ((τ 2 : ℝ) / (2 * ((n : ℝ) + 3 / 2))) :=
                  Real.rpow_le_rpow (by positivity) hT_le_Hk1 (by positivity)
              _ ≤ ((archTreeNode τ ε k₁).height : ℝ) ^
                    ((τ (archEnv τ k₁).deg : ℝ) / (2 * ((n : ℝ) + 3 / 2))) :=
                  Real.rpow_le_rpow_of_exponent_le hHk1_1
                    (div_le_div_of_nonneg_right (by exact_mod_cast hτ1_ge) (by positivity))
              _ ≤ archB τ ε n k₁ := h51iii_1
              _ < H := hB1_lt_H
          have hHinv_lt : H⁻¹ < c2Arch n (archEnv τ k₂).deg := by
            have := inv_strictAnti₀ (inv_pos.mpr (c2Arch_pos n (archEnv τ k₂).deg hn)) hinv_lt_H
            simpa using this
          have hc2_lt1 : c2Arch n (n + 1) < 1 := c2Arch_lt_one n (n + 1) hn
          have : c2Arch n (n + 1) * H⁻¹ ≤ 1 * H⁻¹ :=
            mul_le_mul_of_nonneg_right hc2_lt1.le (inv_nonneg.mpr hH_pos.le)
          linarith
      · rw [hd2_eq]
        have hinv_le : H⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH1
        simpa using mul_le_mul_of_nonneg_left hinv_le (c2Arch_pos n (n + 1) hn).le
    -- Combine hq2_le and hc2_lb into h51i and h51ii
    have hq2_pos : (0 : ℝ) < ((2 ^ (archTreeNode τ ε k₂).exp : ℕ) : ℝ) := by positivity
    have hq2_rpow : ((archK1 τ n : ℝ) * H ^ (2 * ((n : ℝ) + 3 / 2) * (archE τ n : ℝ))) ^
          (-((n : ℝ) * ((n : ℝ) + 3 / 2))) ≤
        ((2 ^ (archTreeNode τ ε k₂).exp : ℕ) : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) :=
      Real.rpow_le_rpow_of_nonpos hq2_pos hq2_le (by nlinarith)
    have hK1_pos : (0 : ℝ) < (archK1 τ n : ℝ) := by
      exact_mod_cast (by have := archK1_pos hτ n; omega : 0 < archK1 τ n)
    have hq2_split : ((archK1 τ n : ℝ) * H ^ (2 * ((n : ℝ) + 3 / 2) * (archE τ n : ℝ))) ^
          (-((n : ℝ) * ((n : ℝ) + 3 / 2))) =
        (archK1 τ n : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
        H ^ (-(2 * (n : ℝ) * ((n : ℝ) + 3 / 2) ^ 2 * (archE τ n : ℝ))) := by
      rw [Real.mul_rpow hK1_pos.le (by positivity), ← Real.rpow_mul hH_pos.le]
      congr 2; ring
    have hH_combine : H⁻¹ * H ^ (-(2 * (n : ℝ) * ((n : ℝ) + 3 / 2) ^ 2 * (archE τ n : ℝ))) *
        H ^ (-((n : ℝ) + 1 / 2)) = H ^ (-archC τ n) := by
      rw [← Real.rpow_neg_one H, ← Real.rpow_add hH_pos, ← Real.rpow_add hH_pos]
      unfold archC
      congr 1; ring
    calc archc τ hτ n * H ^ (-archC τ n)
        ≤ ((1 / 2 : ℝ) * c2Arch n (n + 1) *
            (archK1 τ n : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2)))) * H ^ (-archC τ n) := by
          have := c2Arch_pos n (n + 1) hn
          unfold archc
          gcongr
          exact min_le_right _ _
      _ = (1 / 2 : ℝ) * ((c2Arch n (n + 1) * H⁻¹) *
            ((archK1 τ n : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
              H ^ (-(2 * (n : ℝ) * ((n : ℝ) + 3 / 2) ^ 2 * (archE τ n : ℝ)))) *
            H ^ (-((n : ℝ) + 1 / 2))) := by
          rw [← hH_combine]; ring
      _ ≤ (1 / 2 : ℝ) * (c2Arch n (archEnv τ k₂).deg *
            ((2 ^ (archTreeNode τ ε k₂).exp : ℕ) : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) *
            H ^ (-((n : ℝ) + 1 / 2))) := by
          have := c2Arch_pos n (archEnv τ k₂).deg hn
          rw [← hq2_split]
          gcongr
      _ ≤ (1 / 2 : ℝ) * |Polynomial.aeval (archTreeNode τ ε k₂).val P| :=
          mul_le_mul_of_nonneg_left h51i (by norm_num)
      _ ≤ |Polynomial.aeval (archPhi τ ε) P| := h51ii

/-! ## Part 5: Subsection 5.4 — Norm Polynomials, Theorem 1.1, and Corollary 1.2(i)–(ii) -/

/-- Real part `A(X) ∈ ℤ[X]` in the decomposition `P(X + i) = A(X) + i * B(X)`. -/
noncomputable def shiftRealPart (P : Polynomial ℤ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (P.coeff j) *
      ∑ m ∈ Finset.range (j + 1),
        if (j - m) % 2 = 0 then
          Polynomial.C ((-1 : ℤ) ^ ((j - m) / 2) * (j.choose m : ℤ)) * Polynomial.X ^ m
        else 0

/-- Imaginary part `B(X) ∈ ℤ[X]` in the decomposition `P(X + i) = A(X) + i * B(X)`. -/
noncomputable def shiftImagPart (P : Polynomial ℤ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (P.coeff j) *
      ∑ m ∈ Finset.range (j + 1),
        if (j - m) % 2 = 1 then
          Polynomial.C ((-1 : ℤ) ^ ((j - m) / 2) * (j.choose m : ℤ)) * Polynomial.X ^ m
        else 0

/-- Norm polynomial `N(X) := A(X)^2 + B(X)^2 = P(X + i) * P(X - i) ∈ ℤ[X]`. -/
noncomputable def normPoly (P : Polynomial ℤ) : Polynomial ℤ :=
  shiftRealPart P ^ 2 + shiftImagPart P ^ 2

private lemma complex_I_pow_parity (k : ℕ) :
    Complex.I ^ k =
      if k % 2 = 0 then (((-1 : ℤ) ^ (k / 2) : ℤ) : ℂ)
      else (((-1 : ℤ) ^ (k / 2) : ℤ) : ℂ) * Complex.I := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      have hdiv : (k + 1) / 2 = k / 2 := by omega
      simp only [hk, ↓reduceIte, hk1, hdiv]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
      simp only [hk, ↓reduceIte, hk1, hdiv]
      rw [mul_assoc, Complex.I_mul_I, pow_succ]
      push_cast
      ring

private lemma complex_neg_I_pow_parity (k : ℕ) :
    (-Complex.I) ^ k =
      if k % 2 = 0 then (((-1 : ℤ) ^ (k / 2) : ℤ) : ℂ)
      else -((((-1 : ℤ) ^ (k / 2) : ℤ) : ℂ) * Complex.I) := by
  rw [neg_eq_neg_one_mul, mul_pow, complex_I_pow_parity]
  split_ifs with hk
  · obtain ⟨t, ht⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
    rw [ht, pow_mul]
    norm_num
  · obtain ⟨t, ht⟩ : ∃ t, k = 2 * t + 1 := ⟨k / 2, by omega⟩
    rw [ht, pow_succ, pow_mul]
    norm_num

private lemma aeval_shift_add_I (P : Polynomial ℤ) (z : ℂ) :
    Polynomial.aeval (z + Complex.I) P =
      Polynomial.aeval z (shiftRealPart P) + Complex.I * Polynomial.aeval z (shiftImagPart P) := by
  rw [Polynomial.aeval_eq_sum_range]
  unfold shiftRealPart shiftImagPart
  simp only [map_sum, map_mul, Polynomial.aeval_C, eq_intCast, zsmul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [complex_I_pow_parity (j - m)]
  by_cases hp : (j - m) % 2 = 0
  · have hp1 : ¬ (j - m) % 2 = 1 := by omega
    simp [hp, hp1]; first | (left; ring) | ring
  · have hp1 : (j - m) % 2 = 1 := by omega
    simp [hp, hp1]; first | (left; ring) | ring

private lemma aeval_shift_sub_I (P : Polynomial ℤ) (z : ℂ) :
    Polynomial.aeval (z - Complex.I) P =
      Polynomial.aeval z (shiftRealPart P) - Complex.I * Polynomial.aeval z (shiftImagPart P) := by
  rw [Polynomial.aeval_eq_sum_range]
  unfold shiftRealPart shiftImagPart
  simp only [map_sum, map_mul, Polynomial.aeval_C, eq_intCast, zsmul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sub_eq_add_neg, add_pow, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [complex_neg_I_pow_parity (j - m)]
  by_cases hp : (j - m) % 2 = 0
  · have hp1 : ¬ (j - m) % 2 = 1 := by omega
    simp [hp, hp1]; first | (left; ring) | ring
  · have hp1 : (j - m) % 2 = 1 := by omega
    simp [hp, hp1]; first | (left; ring) | ring

lemma aeval_normPoly (P : Polynomial ℤ) (z : ℂ) :
    Polynomial.aeval z (normPoly P) =
      Polynomial.aeval (z + Complex.I) P * Polynomial.aeval (z - Complex.I) P := by
  rw [aeval_shift_add_I, aeval_shift_sub_I]
  unfold normPoly
  simp only [map_add, map_pow]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  calc Polynomial.aeval z (shiftRealPart P) ^ 2 + Polynomial.aeval z (shiftImagPart P) ^ 2
      = Polynomial.aeval z (shiftRealPart P) ^ 2 - Complex.I ^ 2 * Polynomial.aeval z (shiftImagPart P) ^ 2 := by
        rw [hI2]; ring
    _ = _ := by ring

private lemma shiftRealPart_coeff (P : Polynomial ℤ) (m : ℕ) :
    (shiftRealPart P).coeff m =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        if m ≤ j ∧ (j - m) % 2 = 0 then
          P.coeff j * ((-1 : ℤ) ^ ((j - m) / 2) * (j.choose m : ℤ))
        else 0 := by
  unfold shiftRealPart
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  by_cases hmj : m ≤ j
  · rw [Finset.sum_eq_single m]
    · by_cases hp : (j - m) % 2 = 0 <;> simp only [hmj, hp, ↓reduceIte, and_true, and_false, Polynomial.coeff_C_mul_X_pow, mul_zero, zero_mul, Polynomial.coeff_zero]
    · intro b _ hbm
      split_ifs
      · rw [Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hbm]
      · simp
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmj)) hnot
  · have hcond : ¬ (m ≤ j ∧ (j - m) % 2 = 0) := fun h => hmj h.1
    simp only [hcond, ↓reduceIte]
    rw [Finset.sum_eq_zero, mul_zero]
    intro b hb
    have hmb : m ≠ b := by
      intro heq; subst heq; exact hmj (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))
    split_ifs
    · rw [Polynomial.coeff_C_mul_X_pow]; simp [hmb]
    · simp

private lemma shiftImagPart_coeff (P : Polynomial ℤ) (m : ℕ) :
    (shiftImagPart P).coeff m =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        if m ≤ j ∧ (j - m) % 2 = 1 then
          P.coeff j * ((-1 : ℤ) ^ ((j - m) / 2) * (j.choose m : ℤ))
        else 0 := by
  unfold shiftImagPart
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  by_cases hmj : m ≤ j
  · rw [Finset.sum_eq_single m]
    · by_cases hp : (j - m) % 2 = 1 <;> simp only [hmj, hp, ↓reduceIte, and_true, and_false, Polynomial.coeff_C_mul_X_pow, mul_zero, zero_mul, Polynomial.coeff_zero]
    · intro b _ hbm
      split_ifs
      · rw [Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hbm]
      · simp
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmj)) hnot
  · have hcond : ¬ (m ≤ j ∧ (j - m) % 2 = 1) := fun h => hmj h.1
    simp only [hcond, ↓reduceIte]
    rw [Finset.sum_eq_zero, mul_zero]
    intro b hb
    have hmb : m ≠ b := by
      intro heq; subst heq; exact hmj (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))
    split_ifs
    · rw [Polynomial.coeff_C_mul_X_pow]; simp [hmb]
    · simp

lemma shiftRealPart_natDegree_le (P : Polynomial ℤ) :
    (shiftRealPart P).natDegree ≤ P.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [shiftRealPart_coeff]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj_le : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hnot : ¬ (m ≤ j ∧ (j - m) % 2 = 0) := by omega
  simp [hnot]

lemma shiftImagPart_natDegree_le (P : Polynomial ℤ) :
    (shiftImagPart P).natDegree ≤ P.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [shiftImagPart_coeff]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj_le : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hnot : ¬ (m ≤ j ∧ (j - m) % 2 = 1) := by omega
  simp [hnot]

lemma normPoly_natDegree_le (P : Polynomial ℤ) :
    (normPoly P).natDegree ≤ 2 * P.natDegree := by
  unfold normPoly
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans Polynomial.natDegree_pow_le ?_
    have := shiftRealPart_natDegree_le P; omega
  · refine le_trans Polynomial.natDegree_pow_le ?_
    have := shiftImagPart_natDegree_le P; omega

lemma normPoly_coeff_top (P : Polynomial ℤ) :
    (normPoly P).coeff (2 * P.natDegree) = P.leadingCoeff ^ 2 := by
  set d := P.natDegree
  have hA_top : (shiftRealPart P).coeff d = P.coeff d := by
    rw [shiftRealPart_coeff, Finset.sum_eq_single d]
    · simp
    · intro j hj hjd
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hnot : ¬ (d ≤ j ∧ (j - d) % 2 = 0) := by omega
      simp [hnot]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
  have hB_top : (shiftImagPart P).coeff d = 0 := by
    rw [shiftImagPart_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnot : ¬ (d ≤ j ∧ (j - d) % 2 = 1) := by omega
    simp [hnot]
  unfold normPoly
  rw [Polynomial.coeff_add, sq, sq, show 2 * d = d + d by ring,
      poly_coeff_mul_of_natDegree_le _ _ (shiftRealPart_natDegree_le P) (shiftRealPart_natDegree_le P),
      poly_coeff_mul_of_natDegree_le _ _ (shiftImagPart_natDegree_le P) (shiftImagPart_natDegree_le P),
      hA_top, hB_top]
  rw [mul_zero, add_zero, Polynomial.leadingCoeff, sq]

lemma normPoly_ne_zero {P : Polynomial ℤ} (hP : P ≠ 0) : normPoly P ≠ 0 := by
  intro h0
  have hc := congrArg (fun Q => Q.coeff (2 * P.natDegree)) h0
  rw [normPoly_coeff_top, Polynomial.coeff_zero] at hc
  exact Polynomial.leadingCoeff_ne_zero.mpr hP (sq_eq_zero_iff.mp hc)

private lemma natAbs_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

private lemma sum_two_pow_le (n : ℕ) : ∑ j ∈ Finset.range (n + 1), 2 ^ j ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by rw [pow_succ']
    omega

lemma normPoly_polyHeight_le (P : Polynomial ℤ) {n : ℕ} (hdeg : P.natDegree ≤ n) :
    polyHeight (normPoly P) ≤ 4 ^ (2 * n + 2) * (polyHeight P) ^ 2 := by
  have hA_coeff : ∀ m, ((shiftRealPart P).coeff m).natAbs ≤ 2 ^ (n + 1) * polyHeight P := by
    intro m
    rw [shiftRealPart_coeff]
    calc (∑ j ∈ Finset.range (P.natDegree + 1),
            if m ≤ j ∧ (j - m) % 2 = 0 then
              P.coeff j * ((-1 : ℤ) ^ ((j - m) / 2) * (j.choose m : ℤ))
            else 0).natAbs
        ≤ ∑ j ∈ Finset.range (P.natDegree + 1),
            (if m ≤ j ∧ (j - m) % 2 = 0 then
              P.coeff j * ((-1 : ℤ) ^ ((j - m) / 2) * (j.choose m : ℤ))
            else 0).natAbs := natAbs_finset_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1), polyHeight P * 2 ^ j := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with hcond
          · rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
                one_pow, one_mul, Int.natAbs_natCast]
            have hc1 := coeff_natAbs_le_polyHeight P j
            have hc2 : j.choose m ≤ 2 ^ j := by
              rw [← Nat.sum_range_choose j]
              exact Finset.single_le_sum (f := fun k => j.choose k) (fun _ _ => Nat.zero_le _)
                (Finset.mem_range.mpr (Nat.lt_succ_of_le hcond.1))
            exact Nat.mul_le_mul hc1 hc2
          · simp
      _ ≤ ∑ j ∈ Finset.range (n + 1), polyHeight P * 2 ^ j :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      _ = polyHeight P * ∑ j ∈ Finset.range (n + 1), 2 ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ polyHeight P * 2 ^ (n + 1) := Nat.mul_le_mul_left _ (sum_two_pow_le n)
      _ = 2 ^ (n + 1) * polyHeight P := mul_comm _ _
  have hB_coeff : ∀ m, ((shiftImagPart P).coeff m).natAbs ≤ 2 ^ (n + 1) * polyHeight P := by
    intro m
    rw [shiftImagPart_coeff]
    calc (∑ j ∈ Finset.range (P.natDegree + 1),
            if m ≤ j ∧ (j - m) % 2 = 1 then
              P.coeff j * ((-1 : ℤ) ^ ((j - m) / 2) * (j.choose m : ℤ))
            else 0).natAbs
        ≤ ∑ j ∈ Finset.range (P.natDegree + 1),
            (if m ≤ j ∧ (j - m) % 2 = 1 then
              P.coeff j * ((-1 : ℤ) ^ ((j - m) / 2) * (j.choose m : ℤ))
            else 0).natAbs := natAbs_finset_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1), polyHeight P * 2 ^ j := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with hcond
          · rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
                one_pow, one_mul, Int.natAbs_natCast]
            have hc1 := coeff_natAbs_le_polyHeight P j
            have hc2 : j.choose m ≤ 2 ^ j := by
              rw [← Nat.sum_range_choose j]
              exact Finset.single_le_sum (f := fun k => j.choose k) (fun _ _ => Nat.zero_le _)
                (Finset.mem_range.mpr (Nat.lt_succ_of_le hcond.1))
            exact Nat.mul_le_mul hc1 hc2
          · simp
      _ ≤ ∑ j ∈ Finset.range (n + 1), polyHeight P * 2 ^ j :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      _ = polyHeight P * ∑ j ∈ Finset.range (n + 1), 2 ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ polyHeight P * 2 ^ (n + 1) := Nat.mul_le_mul_left _ (sum_two_pow_le n)
      _ = 2 ^ (n + 1) * polyHeight P := mul_comm _ _
  have hsq_coeff : ∀ (Q : Polynomial ℤ), Q.natDegree ≤ n →
      (∀ i, (Q.coeff i).natAbs ≤ 2 ^ (n + 1) * polyHeight P) →
      ∀ m, ((Q ^ 2).coeff m).natAbs ≤ (n + 1) * (2 ^ (n + 1) * polyHeight P) ^ 2 := by
    intro Q hQdeg hQc m
    rw [sq, Polynomial.coeff_mul]
    have hsub : (Finset.antidiagonal m).filter (fun x => x.1 ≤ n ∧ x.2 ≤ n) ⊆
        Finset.antidiagonal m := Finset.filter_subset _ _
    have hsum_eq : ∑ x ∈ Finset.antidiagonal m, Q.coeff x.1 * Q.coeff x.2 =
        ∑ x ∈ (Finset.antidiagonal m).filter (fun x => x.1 ≤ n ∧ x.2 ≤ n),
          Q.coeff x.1 * Q.coeff x.2 := by
      symm
      refine Finset.sum_subset hsub fun x _ hnot => ?_
      simp only [Finset.mem_filter, not_and] at hnot
      by_cases h1 : x.1 ≤ n
      · have h2 : n < x.2 := by
          have := hnot (by assumption) h1
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQdeg h2), mul_zero]
      · have h1' : n < x.1 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQdeg h1'), zero_mul]
    rw [hsum_eq]
    have hcard : ((Finset.antidiagonal m).filter (fun x => x.1 ≤ n ∧ x.2 ≤ n)).card ≤ n + 1 := by
      have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1)
          (((Finset.antidiagonal m).filter (fun x => x.1 ≤ n ∧ x.2 ≤ n) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hx hy
        dsimp only at hxy
        exact Prod.ext hxy (by omega)
      have hmaps : Set.MapsTo (fun x : ℕ × ℕ => x.1)
          (((Finset.antidiagonal m).filter (fun x => x.1 ≤ n ∧ x.2 ≤ n) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
          ((Finset.range (n + 1) : Finset ℕ) : Set ℕ) := by
        intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx ⊢
        omega
      calc _ ≤ (Finset.range (n + 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
        _ = n + 1 := Finset.card_range _
    calc (∑ x ∈ (Finset.antidiagonal m).filter (fun x => x.1 ≤ n ∧ x.2 ≤ n),
            Q.coeff x.1 * Q.coeff x.2).natAbs
        ≤ ∑ x ∈ (Finset.antidiagonal m).filter (fun x => x.1 ≤ n ∧ x.2 ≤ n),
            (Q.coeff x.1 * Q.coeff x.2).natAbs := natAbs_finset_sum_le _ _
      _ ≤ ∑ _x ∈ (Finset.antidiagonal m).filter (fun x => x.1 ≤ n ∧ x.2 ≤ n),
            (2 ^ (n + 1) * polyHeight P) ^ 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [Int.natAbs_mul, sq]
          exact Nat.mul_le_mul (hQc x.1) (hQc x.2)
      _ = ((Finset.antidiagonal m).filter (fun x => x.1 ≤ n ∧ x.2 ≤ n)).card *
            (2 ^ (n + 1) * polyHeight P) ^ 2 := by simp
      _ ≤ (n + 1) * (2 ^ (n + 1) * polyHeight P) ^ 2 := Nat.mul_le_mul_right _ hcard
  rw [polyHeight_le_iff]
  intro m
  unfold normPoly
  rw [Polynomial.coeff_add]
  have h1 := hsq_coeff (shiftRealPart P) (le_trans (shiftRealPart_natDegree_le P) hdeg) hA_coeff m
  have h2 := hsq_coeff (shiftImagPart P) (le_trans (shiftImagPart_natDegree_le P) hdeg) hB_coeff m
  have hfactor : 2 * (n + 1) * (2 ^ (n + 1)) ^ 2 ≤ 4 ^ (2 * n + 2) := by
    have hpow : (2 ^ (n + 1)) ^ 2 = 4 ^ (n + 1) := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h4split : 4 ^ (2 * n + 2) = 4 ^ (n + 1) * 4 ^ (n + 1) := by
      rw [← pow_add]; congr 1; omega
    have hn_le : 2 * (n + 1) ≤ 4 ^ (n + 1) := by
      have hall : ∀ m : ℕ, 2 * (m + 1) ≤ 4 ^ (m + 1) := by
        intro m
        induction m with
        | zero => norm_num
        | succ k ih =>
          have h1 : 4 ^ (k + 1 + 1) = 4 * 4 ^ (k + 1) := by rw [pow_succ']
          have h2 : 4 ≤ 4 ^ (k + 1) := Nat.le_self_pow (by omega) 4
          omega
      exact hall n
    rw [hpow, h4split]
    exact Nat.mul_le_mul_right _ hn_le
  calc ((shiftRealPart P ^ 2).coeff m + (shiftImagPart P ^ 2).coeff m).natAbs
      ≤ ((shiftRealPart P ^ 2).coeff m).natAbs + ((shiftImagPart P ^ 2).coeff m).natAbs :=
        Int.natAbs_add_le _ _
    _ ≤ (n + 1) * (2 ^ (n + 1) * polyHeight P) ^ 2 + (n + 1) * (2 ^ (n + 1) * polyHeight P) ^ 2 :=
        Nat.add_le_add h1 h2
    _ = 2 * (n + 1) * (2 ^ (n + 1)) ^ 2 * (polyHeight P) ^ 2 := by ring
    _ ≤ 4 ^ (2 * n + 2) * (polyHeight P) ^ 2 := Nat.mul_le_mul_right _ hfactor

private lemma sum_three_pow_le (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (3 : ℝ) ^ j ≤ (3 : ℝ) ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ (3 : ℝ) (n + 1)]
    have hpos : (0 : ℝ) ≤ (3 : ℝ) ^ (n + 1) := by positivity
    linarith

lemma poly_aeval_norm_le_three_pow (P : Polynomial ℤ) {n : ℕ} (hdeg : P.natDegree ≤ n)
    {z : ℂ} (hz : ‖z‖ ≤ 3) :
    ‖Polynomial.aeval z P‖ ≤ (3 : ℝ) ^ (n + 1) * (polyHeight P : ℝ) := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  simp only [zsmul_eq_mul]
  calc ‖∑ j ∈ Finset.range (n + 1), (P.coeff j : ℂ) * z ^ j‖
      ≤ ∑ j ∈ Finset.range (n + 1), ‖(P.coeff j : ℂ) * z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (n + 1), (polyHeight P : ℝ) * (3 : ℝ) ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, norm_pow, Complex.norm_intCast]
        have hc : |(P.coeff j : ℝ)| ≤ (polyHeight P : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          exact_mod_cast coeff_natAbs_le_polyHeight P j
        exact mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg z) hz j) (by positivity) (Nat.cast_nonneg _)
    _ = (polyHeight P : ℝ) * ∑ j ∈ Finset.range (n + 1), (3 : ℝ) ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ (polyHeight P : ℝ) * (3 : ℝ) ^ (n + 1) :=
        mul_le_mul_of_nonneg_left (sum_three_pow_le n) (Nat.cast_nonneg _)
    _ = (3 : ℝ) ^ (n + 1) * (polyHeight P : ℝ) := mul_comm _ _

/-- **Theorem 1.1 and Corollary 1.2(i)–(ii)** (exact exported theorem matching the first half of
`Challenge.lean`'s `theorem_main`). -/
theorem theorem_1_1_and_cor_1_2 (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) :
    ∃ (Φ : (ℕ → Bool) → ℝ) (c C : ℕ → ℝ) (r : (ℕ → Bool) → ℕ → ℚ),
      Continuous Φ ∧ Function.Injective Φ ∧
      (∀ ε, (5 : ℝ) / 4 < Φ ε ∧ Φ ε < (7 : ℝ) / 4) ∧
      (∀ n ≥ 1, 0 < c n ∧ 0 < C n) ∧
      (∀ ε M, 1 ≤ M → |Φ ε - (r ε M : ℝ)| < (2 : ℝ)⁻¹ ^ M) ∧
      (∀ ε,
        IsRealTNumber (Φ ε) ∧
        (∀ d ≥ 2, ((τ d - 1 : ℕ) : EReal) ≤ koksmaWStar (Φ ε : ℂ) d ∧
                  koksmaWStar (Φ ε : ℂ) d ≤ mahlerW (Φ ε : ℂ) d) ∧
        (∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
          c n * (polyHeight P : ℝ) ^ (-C n) ≤ |Polynomial.aeval (Φ ε) P|)) ∧
      (∀ ε,
        let ζ : ℂ := (Φ ε : ℂ) + Complex.I
        ζ.im ≠ 0 ∧
        IsComplexTNumber ζ ∧
        (∀ d ≥ 2, (((τ d - 2 : ℕ) : ℝ) / 2 : EReal) ≤ mahlerW ζ (2 * d)) ∧
        (∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
          (c (2 * n) / ((3 : ℝ) ^ (n + 1) * (4 : ℝ) ^ ((2 * n + 2 : ℝ) * C (2 * n)))) *
            (polyHeight P : ℝ) ^ (-(2 * C (2 * n) + 1)) ≤ ‖Polynomial.aeval ζ P‖)) := by
  -- Monotonized exponent sequence τ̃_d := max_{2 ≤ j ≤ d} τ_j
  let τ' : ℕ → ℕ := fun d => (Finset.Icc 2 d).sup τ
  have hτ_le_τ' : ∀ d ≥ 2, τ d ≤ τ' d := fun d hd =>
    Finset.le_sup (f := τ) (Finset.mem_Icc.mpr ⟨hd, le_rfl⟩)
  have hτ' : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ' d := fun d hd =>
    le_trans (hτ d hd) (hτ_le_τ' d hd)
  have hτ'_mono : ∀ d₁ d₂, 2 ≤ d₁ → d₁ ≤ d₂ → τ' d₁ ≤ τ' d₂ := by
    intro d₁ d₂ _ hle
    exact Finset.sup_mono (Finset.Icc_subset_Icc_right hle)
  refine ⟨archPhi τ', archc τ' hτ', archC τ', archRatApprox τ', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (lemma_4_1_iv hτ').2.2
  · exact (lemma_4_1_iv hτ').2.1
  · intro ε; exact (lemma_4_1_iii hτ' ε).1
  · intro n hn; exact ⟨archc_pos hτ' hn, archC_pos hτ' hn⟩
  · intro ε M hM; exact lemma_4_3_ii hτ' ε hM
  · -- Part 1: Real T-number properties
    intro ε
    have hmeas : ∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
        archc τ' hτ' n * (polyHeight P : ℝ) ^ (-archC τ' n) ≤ |Polynomial.aeval (archPhi τ' ε) P| :=
      fun n hn P hP0 hPdeg => proposition_5_3 hτ' hτ'_mono ε hn P hP0 hPdeg
    have htrans : ∀ d ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ d →
        Polynomial.aeval (archPhi τ' ε : ℂ) P ≠ 0 := by
      intro d hd P hP0 hPdeg h0
      have h1 := hmeas d hd P hP0 hPdeg
      have heval : Polynomial.aeval (archPhi τ' ε : ℂ) P = ((Polynomial.aeval (archPhi τ' ε) P : ℝ) : ℂ) := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def]
        exact (Polynomial.hom_eval₂ P (Int.castRingHom ℝ) Complex.ofRealHom (archPhi τ' ε)).symm
      rw [heval, Complex.ofReal_eq_zero] at h0
      rw [h0, abs_zero] at h1
      have hc := archc_pos hτ' hd
      have hH_pos : (0 : ℝ) < (polyHeight P : ℝ) := by
        exact_mod_cast lt_of_lt_of_le zero_lt_one (polyHeight_pos_of_ne_zero hP0)
      have hpos : 0 < archc τ' hτ' d * (polyHeight P : ℝ) ^ (-archC τ' d) := by positivity
      linarith
    have hkoksma : ∀ d ≥ 2, ((τ d - 1 : ℕ) : EReal) ≤ koksmaWStar (archPhi τ' ε : ℂ) d ∧
        koksmaWStar (archPhi τ' ε : ℂ) d ≤ mahlerW (archPhi τ' ε : ℂ) d := by
      intro d hd
      refine ⟨?_, koksmaWStar_le_mahlerW (archPhi τ' ε) d (htrans d (by omega))⟩
      apply le_sSup
      refine ⟨((τ d - 1 : ℕ) : ℝ), by simp, ?_⟩
      -- Map k ↦ (α_k : ℂ) on the infinite set { k | deg k = d }
      set S_k := { k : ℕ | (archEnv τ' k).deg = d }
      have hSk_inf : S_k.Infinite := by
        rw [Set.infinite_iff_exists_gt]
        intro K
        rcases lemma_4_2_i hτ' hd (K + 1) with ⟨k, hk_ge, hk_deg⟩
        exact ⟨k, hk_deg, by omega⟩
      have hinj_α : Function.Injective (fun k => ((archTreeNode τ' ε k).val : ℂ)) := by
        intro k₁ k₂ h
        exact (archTree_val_strictMono hτ' ε).injective (Complex.ofReal_injective h)
      refine (hSk_inf.image hinj_α.injOn).mono ?_
      rintro _ ⟨k, hk_deg, rfl⟩
      have hk_inv := lemma_4_1_i hτ' ε k
      have hphi_k := (lemma_4_1_iii hτ' ε).2 k
      refine ⟨(archTreeNode τ' ε k).poly, hk_inv.minPoly, by rw [hk_inv.deg_eq, hk_deg], ?_, ?_⟩
      · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have hH_pos : (0 : ℝ) < ((archTreeNode τ' ε k).height : ℝ) := by
          have := archEnv_hLow_pos τ' k
          exact_mod_cast lt_of_lt_of_le (by omega) (le_trans hk_inv.h_ge_low hk_inv.h_ge_formula)
        have hlo := hphi_k.1
        have hpos : 0 < archPhi τ' ε - (archTreeNode τ' ε k).val := by
          have : (0 : ℝ) < (1 / 8 : ℝ) * ((archTreeNode τ' ε k).height : ℝ) ^ (-(τ' (archEnv τ' k).deg : ℤ)) := by
            positivity
          linarith
        rw [abs_of_pos hpos]; exact hpos
      · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have hH1 : (1 : ℝ) ≤ ((archTreeNode τ' ε k).height : ℝ) := by
          have := archEnv_hLow_pos τ' k
          exact_mod_cast le_trans this (le_trans hk_inv.h_ge_low hk_inv.h_ge_formula)
        have hH_pos : (0 : ℝ) < ((archTreeNode τ' ε k).height : ℝ) := by linarith
        have hpos : 0 < archPhi τ' ε - (archTreeNode τ' ε k).val := by
          have hlo := hphi_k.1
          have : (0 : ℝ) < (1 / 8 : ℝ) * ((archTreeNode τ' ε k).height : ℝ) ^ (-(τ' (archEnv τ' k).deg : ℤ)) := by
            positivity
          linarith
        rw [abs_of_pos hpos]
        have hτd_ge1 : 1 ≤ τ d := by have := hτ d hd; nlinarith
        have hexp_eq : -((τ d - 1 : ℕ) : ℝ) - 1 = -(τ d : ℝ) := by
          rw [Nat.cast_sub hτd_ge1, Nat.cast_one]; ring
        have hheight_eq : polyHeight (archTreeNode τ' ε k).poly = (archTreeNode τ' ε k).height := (archTreeNode_height_eq τ' ε k).symm
        rw [hexp_eq, hheight_eq]
        have hhi := hphi_k.2
        have hz : ((archTreeNode τ' ε k).height : ℝ) ^ (-(τ' (archEnv τ' k).deg : ℤ)) =
            ((archTreeNode τ' ε k).height : ℝ) ^ (-(τ' d : ℝ)) := by
          rw [hk_deg, ← Real.rpow_intCast]; simp
        rw [hz] at hhi
        have hτ_le_r : -(τ' d : ℝ) ≤ -(τ d : ℝ) := by
          have : (τ d : ℝ) ≤ (τ' d : ℝ) := by exact_mod_cast hτ_le_τ' d hd
          linarith
        have hrpow_le : ((archTreeNode τ' ε k).height : ℝ) ^ (-(τ' d : ℝ)) ≤
            ((archTreeNode τ' ε k).height : ℝ) ^ (-(τ d : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hH1 hτ_le_r
        have hpow_pos : (0 : ℝ) < ((archTreeNode τ' ε k).height : ℝ) ^ (-(τ' d : ℝ)) := by positivity
        linarith
    have hisT : IsRealTNumber (archPhi τ' ε) := by
      refine ⟨?_, ?_⟩
      · intro n hn
        refine mahlerW_lt_top_of_measure (archPhi τ' ε : ℂ) n (archc τ' hτ' n) (archC τ' n)
          (archc_pos hτ' hn) (archC_pos hτ' hn).le fun P hP0 hPdeg => ?_
        have heval : Polynomial.aeval (archPhi τ' ε : ℂ) P = ((Polynomial.aeval (archPhi τ' ε) P : ℝ) : ℂ) := by
          rw [Polynomial.aeval_def, Polynomial.aeval_def]
          exact (Polynomial.hom_eval₂ P (Int.castRingHom ℝ) Complex.ofRealHom (archPhi τ' ε)).symm
        rw [heval, Complex.norm_real, Real.norm_eq_abs]
        exact hmeas n hn P hP0 hPdeg
      · intro M N
        set d := max (max N 2) (Nat.ceil M + 1)
        have hd2 : 2 ≤ d := le_trans (le_max_right N 2) (le_max_left _ _)
        refine ⟨d, le_trans (le_max_left N 2) (le_max_left _ _), by omega, ?_⟩
        have hkw := hkoksma d hd2
        have hMd : M * (d : ℝ) ≤ ((τ d - 1 : ℕ) : ℝ) := by
          have hM_le : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
          have hd_ge_M : M + 1 ≤ (d : ℝ) := by
            have h1 : Nat.ceil M + 1 ≤ d := le_max_right _ _
            have h1_r : (Nat.ceil M : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast h1
            linarith
          have hτd : 4 * d ^ 2 ≤ τ d := hτ d hd2
          have hτd_ge1 : 1 ≤ τ d := by nlinarith
          rw [Nat.cast_sub hτd_ge1, Nat.cast_one]
          have hτd_r : 4 * (d : ℝ) ^ 2 ≤ (τ d : ℝ) := by exact_mod_cast hτd
          have hd2_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
          nlinarith
        have hcoe : ((M * (d : ℝ) : ℝ) : EReal) ≤ ((τ d - 1 : ℕ) : EReal) := by
          have : ((τ d - 1 : ℕ) : EReal) = (((τ d - 1 : ℕ) : ℝ) : EReal) := by simp
          rw [this, EReal.coe_le_coe_iff]
          exact hMd
        exact le_trans hcoe (le_trans hkw.1 hkw.2)
    exact ⟨hisT, hkoksma, hmeas⟩
  · -- Part 2: Complex non-real extension ζ = Φ(ε) + i
    intro ε
    set ξ : ℝ := archPhi τ' ε
    set ζ : ℂ := (ξ : ℂ) + Complex.I
    have hξ_bds := (lemma_4_1_iii hτ' ε).1
    have hζ_im : ζ.im ≠ 0 := by simp [ζ]
    -- Transcendence measure for ζ
    have hζ_meas : ∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
        (archc τ' hτ' (2 * n) / ((3 : ℝ) ^ (n + 1) * (4 : ℝ) ^ ((2 * n + 2 : ℝ) * archC τ' (2 * n)))) *
          (polyHeight P : ℝ) ^ (-(2 * archC τ' (2 * n) + 1)) ≤ ‖Polynomial.aeval ζ P‖ := by
      intro n hn P hP0 hPdeg
      set N := normPoly P
      have hN0 : N ≠ 0 := normPoly_ne_zero hP0
      have hNdeg : N.natDegree ≤ 2 * n := le_trans (normPoly_natDegree_le P) (by omega)
      have hNH : polyHeight N ≤ 4 ^ (2 * n + 2) * (polyHeight P) ^ 2 := normPoly_polyHeight_le P hPdeg
      have hN_meas := proposition_5_3 hτ' hτ'_mono ε (show 1 ≤ 2 * n by omega) N hN0 hNdeg
      have hN_eval : ‖Polynomial.aeval ζ P‖ * ‖Polynomial.aeval ((ξ : ℂ) - Complex.I) P‖ =
          |Polynomial.aeval ξ N| := by
        rw [← norm_mul, ← aeval_normPoly P (ξ : ℂ)]
        have heval : Polynomial.aeval (ξ : ℂ) N = ((Polynomial.aeval ξ N : ℝ) : ℂ) := by
          rw [Polynomial.aeval_def, Polynomial.aeval_def]
          exact (Polynomial.hom_eval₂ N (Int.castRingHom ℝ) Complex.ofRealHom ξ).symm
        rw [heval, Complex.norm_real, Real.norm_eq_abs]
      have hnorm_conj_le3 : ‖(ξ : ℂ) - Complex.I‖ ≤ 3 := by
        have hsq : ‖(ξ : ℂ) - Complex.I‖ ^ 2 ≤ 3 ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq]
          have : Complex.normSq ((ξ : ℂ) - Complex.I) = ξ ^ 2 + 1 := by
            simp [Complex.normSq_apply]; ring
          rw [this]
          nlinarith [hξ_bds.1, hξ_bds.2]
        nlinarith [norm_nonneg ((ξ : ℂ) - Complex.I)]
      have hPconj_le : ‖Polynomial.aeval ((ξ : ℂ) - Complex.I) P‖ ≤ (3 : ℝ) ^ (n + 1) * (polyHeight P : ℝ) :=
        poly_aeval_norm_le_three_pow P hPdeg hnorm_conj_le3
      have hH_pos : (0 : ℝ) < (polyHeight P : ℝ) := by
        exact_mod_cast lt_of_lt_of_le zero_lt_one (polyHeight_pos_of_ne_zero hP0)
      have hNH_pos : (0 : ℝ) < (polyHeight N : ℝ) := by
        exact_mod_cast lt_of_lt_of_le zero_lt_one (polyHeight_pos_of_ne_zero hN0)
      have hC_pos : 0 < archC τ' (2 * n) := archC_pos hτ' (by omega)
      have hc_pos : 0 < archc τ' hτ' (2 * n) := archc_pos hτ' (by omega)
      have hNH_r : (polyHeight N : ℝ) ≤ (4 : ℝ) ^ (2 * n + 2) * (polyHeight P : ℝ) ^ 2 := by
        exact_mod_cast hNH
      have hNH_rpow : ((4 : ℝ) ^ (2 * n + 2) * (polyHeight P : ℝ) ^ 2) ^ (-archC τ' (2 * n)) ≤
          (polyHeight N : ℝ) ^ (-archC τ' (2 * n)) :=
        Real.rpow_le_rpow_of_nonpos hNH_pos hNH_r (by linarith)
      have hsplit : ((4 : ℝ) ^ (2 * n + 2) * (polyHeight P : ℝ) ^ 2) ^ (-archC τ' (2 * n)) =
          ((4 : ℝ) ^ ((2 * n + 2 : ℝ) * archC τ' (2 * n)))⁻¹ *
            (polyHeight P : ℝ) ^ (-(2 * archC τ' (2 * n))) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (4 : ℝ) (2 * n + 2), ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast (polyHeight P : ℝ) 2, ← Real.rpow_mul hH_pos.le]
        have h4eq : (4 : ℝ) ^ (((2 * n + 2 : ℕ) : ℝ) * -archC τ' (2 * n)) =
            ((4 : ℝ) ^ ((2 * n + 2 : ℝ) * archC τ' (2 * n)))⁻¹ := by
          rw [← Real.rpow_neg (by norm_num)]; congr 1; push_cast; ring
        rw [h4eq]
        congr 2; push_cast; ring
      have hprod_lb : archc τ' hτ' (2 * n) *
          (((4 : ℝ) ^ ((2 * n + 2 : ℝ) * archC τ' (2 * n)))⁻¹ *
            (polyHeight P : ℝ) ^ (-(2 * archC τ' (2 * n)))) ≤
          ‖Polynomial.aeval ζ P‖ * ((3 : ℝ) ^ (n + 1) * (polyHeight P : ℝ)) := by
        calc archc τ' hτ' (2 * n) *
              (((4 : ℝ) ^ ((2 * n + 2 : ℝ) * archC τ' (2 * n)))⁻¹ *
                (polyHeight P : ℝ) ^ (-(2 * archC τ' (2 * n))))
            = archc τ' hτ' (2 * n) *
              ((4 : ℝ) ^ (2 * n + 2) * (polyHeight P : ℝ) ^ 2) ^ (-archC τ' (2 * n)) := by rw [hsplit]
          _ ≤ archc τ' hτ' (2 * n) * (polyHeight N : ℝ) ^ (-archC τ' (2 * n)) :=
              mul_le_mul_of_nonneg_left hNH_rpow hc_pos.le
          _ ≤ |Polynomial.aeval ξ N| := hN_meas
          _ = ‖Polynomial.aeval ζ P‖ * ‖Polynomial.aeval ((ξ : ℂ) - Complex.I) P‖ := hN_eval.symm
          _ ≤ ‖Polynomial.aeval ζ P‖ * ((3 : ℝ) ^ (n + 1) * (polyHeight P : ℝ)) :=
              mul_le_mul_of_nonneg_left hPconj_le (norm_nonneg _)
      have hden_pos : (0 : ℝ) < (3 : ℝ) ^ (n + 1) * (polyHeight P : ℝ) := by positivity
      have hdiv := (div_le_iff₀ hden_pos).mpr hprod_lb
      have hlhs_eq :
          archc τ' hτ' (2 * n) *
            (((4 : ℝ) ^ ((2 * n + 2 : ℝ) * archC τ' (2 * n)))⁻¹ *
              (polyHeight P : ℝ) ^ (-(2 * archC τ' (2 * n)))) /
            ((3 : ℝ) ^ (n + 1) * (polyHeight P : ℝ)) =
          (archc τ' hτ' (2 * n) / ((3 : ℝ) ^ (n + 1) * (4 : ℝ) ^ ((2 * n + 2 : ℝ) * archC τ' (2 * n)))) *
            (polyHeight P : ℝ) ^ (-(2 * archC τ' (2 * n) + 1)) := by
        have hH_comb : (polyHeight P : ℝ) ^ (-(2 * archC τ' (2 * n))) / (polyHeight P : ℝ) =
            (polyHeight P : ℝ) ^ (-(2 * archC τ' (2 * n) + 1)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one (polyHeight P : ℝ), ← Real.rpow_add hH_pos]
          congr 1; ring
        rw [← hH_comb]
        field_simp
      rwa [hlhs_eq] at hdiv
    -- Lower bound on mahlerW ζ (2 * d)
    have hζ_w : ∀ d ≥ 2, (((τ d - 2 : ℕ) : ℝ) / 2 : EReal) ≤ mahlerW ζ (2 * d) := by
      intro d hd
      have hw_lt : ∀ w : ℝ, w < ((τ d - 2 : ℕ) : ℝ) / 2 → ((w : ℝ) : EReal) ≤ mahlerW ζ (2 * d) := by
        intro w hw
        apply le_sSup
        refine ⟨w, rfl, ?_⟩
        set δ : ℝ := ((τ' d - 2 : ℕ) : ℝ) / 2 - w
        have hτd_ge2 : 2 ≤ τ d := by have := hτ d hd; nlinarith
        have hτ'd_ge2 : 2 ≤ τ' d := le_trans hτd_ge2 (hτ_le_τ' d hd)
        have hδ_pos : 0 < δ := by
          have hle : ((τ d - 2 : ℕ) : ℝ) / 2 ≤ ((τ' d - 2 : ℕ) : ℝ) / 2 := by
            have : τ d - 2 ≤ τ' d - 2 := Nat.sub_le_sub_right (hτ_le_τ' d hd) 2
            have : ((τ d - 2 : ℕ) : ℝ) ≤ ((τ' d - 2 : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          dsimp only [δ]; linarith
        set Cd : ℝ := (d : ℝ) ^ 2 * (2 : ℝ) ^ d * (3 : ℝ) ^ (d + 1) *
            ((4 : ℝ) ^ (2 * d + 2)) ^ (((τ' d - 2 : ℕ) : ℝ) / 2)
        have hCd_pos : 0 < Cd := by positivity
        rcases exists_nat_gt (Cd ^ (1 / δ)) with ⟨B0, hB0⟩
        set S_k := { k : ℕ | (archEnv τ' k).deg = d ∧ B0 < k }
        have hSk_inf : S_k.Infinite := by
          rw [Set.infinite_iff_exists_gt]
          intro K
          rcases lemma_4_2_i hτ' hd (max (K + 1) (B0 + 1)) with ⟨k, hk_ge, hk_deg⟩
          exact ⟨k, ⟨hk_deg, by omega⟩, by omega⟩
        -- Map k ↦ normPoly (archTreeNode τ' ε k).poly is injective on S_k
        have hinj_G : Set.InjOn (fun k => normPoly (archTreeNode τ' ε k).poly) S_k := by
          intro k₁ hk₁ k₂ hk₂ heq
          have hc := congrArg (fun Q => Q.coeff (2 * d)) heq
          have hd1 : (archTreeNode τ' ε k₁).poly.natDegree = d := by rw [(lemma_4_1_i hτ' ε k₁).deg_eq, hk₁.1]
          have hd2 : (archTreeNode τ' ε k₂).poly.natDegree = d := by rw [(lemma_4_1_i hτ' ε k₂).deg_eq, hk₂.1]
          have htop1 : (normPoly (archTreeNode τ' ε k₁).poly).coeff (2 * d) =
              ((archTreeNode τ' ε k₁).poly.leadingCoeff) ^ 2 := by rw [← hd1]; exact normPoly_coeff_top _
          have htop2 : (normPoly (archTreeNode τ' ε k₂).poly).coeff (2 * d) =
              ((archTreeNode τ' ε k₂).poly.leadingCoeff) ^ 2 := by rw [← hd2]; exact normPoly_coeff_top _
          rw [htop1, htop2] at hc
          have hlead1_pos : 0 < (archTreeNode τ' ε k₁).poly.leadingCoeff :=
            (lemma_4_1_i hτ' ε k₁).minPoly.2.2.1
          have hlead2_pos : 0 < (archTreeNode τ' ε k₂).poly.leadingCoeff :=
            (lemma_4_1_i hτ' ε k₂).minPoly.2.2.1
          have hlead_eq : (archTreeNode τ' ε k₁).poly.leadingCoeff = (archTreeNode τ' ε k₂).poly.leadingCoeff := by
            nlinarith
          -- Leading coeff of archTranslatePoly d (archM d) (2^e_k) p_k is archM d * (2^e_k)^d
          have hinv1 := lemma_4_1_i hτ' ε k₁
          have hinv2 := lemma_4_1_i hτ' ε k₂
          have hL1 := (lemma_2_3 hd (archM_mod_four d) hinv1.exp_ge_one hinv1.p_pos.le hinv1.p_lt.le).2.2.1
          have hL2 := (lemma_2_3 hd (archM_mod_four d) hinv2.exp_ge_one hinv2.p_pos.le hinv2.p_lt.le).2.2.1
          have hpoly1 : (archTreeNode τ' ε k₁).poly =
              archTranslatePoly d (archM d) (2 ^ (archTreeNode τ' ε k₁).exp) (archTreeNode τ' ε k₁).pInt := by
            simpa [hk₁.1] using archTreeNode_poly_eq τ' ε k₁
          have hpoly2 : (archTreeNode τ' ε k₂).poly =
              archTranslatePoly d (archM d) (2 ^ (archTreeNode τ' ε k₂).exp) (archTreeNode τ' ε k₂).pInt := by
            simpa [hk₂.1] using archTreeNode_poly_eq τ' ε k₂
          rw [hpoly1, hpoly2, hL1, hL2] at hlead_eq
          have hm_pos : (0 : ℤ) < (archM d : ℤ) := by exact_mod_cast (by have := archM_ge_two d; omega : 0 < archM d)
          have hpow_eq : (2 ^ (archTreeNode τ' ε k₁).exp : ℤ) ^ d = (2 ^ (archTreeNode τ' ε k₂).exp : ℤ) ^ d :=
            mul_left_cancel₀ hm_pos.ne' hlead_eq
          have hpow_nat : (2 ^ (archTreeNode τ' ε k₁).exp) ^ d = (2 ^ (archTreeNode τ' ε k₂).exp) ^ d := by
            exact_mod_cast hpow_eq
          have hq_eq : 2 ^ (archTreeNode τ' ε k₁).exp = 2 ^ (archTreeNode τ' ε k₂).exp :=
            Nat.pow_left_injective (by omega : d ≠ 0) hpow_nat
          exact (archTree_q_strictMono hτ' ε).injective hq_eq
        refine (hSk_inf.image hinj_G).mono ?_
        rintro _ ⟨k, ⟨hk_deg, hk_gt⟩, rfl⟩
        set Fk := (archTreeNode τ' ε k).poly
        set Gk := normPoly Fk
        have hk_inv := lemma_4_1_i hτ' ε k
        have hFk0 : Fk ≠ 0 := hk_inv.minPoly.1.ne_zero
        have hGk0 : Gk ≠ 0 := normPoly_ne_zero hFk0
        have hFk_deg : Fk.natDegree = d := by rw [hk_inv.deg_eq, hk_deg]
        have hGk_deg : Gk.natDegree ≤ 2 * d := by rw [← hFk_deg]; exact normPoly_natDegree_le Fk
        have hGk_pos : 0 < ‖Polynomial.aeval ζ Gk‖ := by
          have hm := hζ_meas (2 * d) (by omega) Gk hGk0 hGk_deg
          have hc := archc_pos hτ' (show 1 ≤ 2 * (2 * d) by omega)
          have hHG_pos : (0 : ℝ) < (polyHeight Gk : ℝ) := by
            exact_mod_cast lt_of_lt_of_le zero_lt_one (polyHeight_pos_of_ne_zero hGk0)
          push_cast at hm
          have hpos : 0 < (archc τ' hτ' (2 * (2 * d)) /
              ((3 : ℝ) ^ (2 * d + 1) * (4 : ℝ) ^ ((2 * (2 * d) + 2 : ℝ) * archC τ' (2 * (2 * d))))) *
              (polyHeight Gk : ℝ) ^ (-(2 * archC τ' (2 * (2 * d)) + 1)) := by positivity
          linarith
        refine ⟨hGk0, hGk_deg, hGk_pos, ?_⟩
        -- Bound ‖Gk(ζ)‖ = |Fk(ξ)| * ‖Fk(ξ + 2i)‖
        have hGk_eval : ‖Polynomial.aeval ζ Gk‖ =
            |Polynomial.aeval ξ Fk| * ‖Polynomial.aeval ((ξ : ℂ) + 2 * Complex.I) Fk‖ := by
          dsimp only [Gk]
          rw [aeval_normPoly Fk ζ, norm_mul]
          have h1 : ζ + Complex.I = (ξ : ℂ) + 2 * Complex.I := by dsimp only [ζ]; ring
          have h2 : ζ - Complex.I = (ξ : ℂ) := by dsimp only [ζ]; ring
          rw [h1, h2, mul_comm]
          congr 1
          have heval : Polynomial.aeval (ξ : ℂ) Fk = ((Polynomial.aeval ξ Fk : ℝ) : ℂ) := by
            rw [Polynomial.aeval_def, Polynomial.aeval_def]
            exact (Polynomial.hom_eval₂ Fk (Int.castRingHom ℝ) Complex.ofRealHom ξ).symm
          rw [heval, Complex.norm_real, Real.norm_eq_abs]
        -- |Fk(ξ)| < d^2 * 2^d * Hk^{1 - τ' d}
        have hFk_ξ : |Polynomial.aeval ξ Fk| <
            (d : ℝ) ^ 2 * (2 : ℝ) ^ d * ((archTreeNode τ' ε k).height : ℝ) ^ (1 - (τ' d : ℝ)) := by
          have hroot : Polynomial.aeval (archTreeNode τ' ε k).val Fk = 0 := by
            have hC := hk_inv.minPoly.2.2.2
            have heval : Polynomial.aeval ((archTreeNode τ' ε k).val : ℂ) Fk =
                ((Polynomial.aeval (archTreeNode τ' ε k).val Fk : ℝ) : ℂ) := by
              rw [Polynomial.aeval_def, Polynomial.aeval_def]
              exact (Polynomial.hom_eval₂ Fk (Int.castRingHom ℝ) Complex.ofRealHom _).symm
            rw [heval, Complex.ofReal_eq_zero] at hC
            exact hC
          have hlip := poly_eval_sub_abs_le_on_Icc Fk (by omega : 1 ≤ d) hFk_deg.le
            (x := ξ) (y := (archTreeNode τ' ε k).val)
            (by linarith [hξ_bds.1]) (by linarith [hξ_bds.2])
            (by linarith [hk_inv.val_gt]) (by linarith [hk_inv.val_lt])
          rw [hroot, sub_zero] at hlip
          have hphi_k := (lemma_4_1_iii hτ' ε).2 k
          have hHk_pos : (0 : ℝ) < ((archTreeNode τ' ε k).height : ℝ) := by
            have := archEnv_hLow_pos τ' k
            exact_mod_cast lt_of_lt_of_le (by omega) (le_trans hk_inv.h_ge_low hk_inv.h_ge_formula)
          have hdist : |ξ - (archTreeNode τ' ε k).val| <
              ((archTreeNode τ' ε k).height : ℝ) ^ (-(τ' d : ℝ)) := by
            have hpos : 0 < ξ - (archTreeNode τ' ε k).val := by
              have hlo := hphi_k.1
              have : (0 : ℝ) < (1 / 8 : ℝ) * ((archTreeNode τ' ε k).height : ℝ) ^ (-(τ' (archEnv τ' k).deg : ℤ)) := by
                positivity
              linarith
            rw [abs_of_pos hpos]
            have hhi := hphi_k.2
            have hz : ((archTreeNode τ' ε k).height : ℝ) ^ (-(τ' (archEnv τ' k).deg : ℤ)) =
                ((archTreeNode τ' ε k).height : ℝ) ^ (-(τ' d : ℝ)) := by
              rw [hk_deg, ← Real.rpow_intCast]; simp
            rw [hz] at hhi
            have : (0 : ℝ) < ((archTreeNode τ' ε k).height : ℝ) ^ (-(τ' d : ℝ)) := by positivity
            linarith
          have hheight_eq : (polyHeight Fk : ℝ) = ((archTreeNode τ' ε k).height : ℝ) := by rw [archTreeNode_height_eq]
          have hcomb : ((archTreeNode τ' ε k).height : ℝ) * ((archTreeNode τ' ε k).height : ℝ) ^ (-(τ' d : ℝ)) =
              ((archTreeNode τ' ε k).height : ℝ) ^ (1 - (τ' d : ℝ)) := by
            nth_rw 1 [← Real.rpow_one ((archTreeNode τ' ε k).height : ℝ)]
            rw [← Real.rpow_add hHk_pos, sub_eq_add_neg]
          calc |Polynomial.aeval ξ Fk|
              ≤ (d : ℝ) ^ 2 * (2 : ℝ) ^ d * (polyHeight Fk : ℝ) * |ξ - (archTreeNode τ' ε k).val| := hlip
            _ < (d : ℝ) ^ 2 * (2 : ℝ) ^ d * ((archTreeNode τ' ε k).height : ℝ) *
                ((archTreeNode τ' ε k).height : ℝ) ^ (-(τ' d : ℝ)) := by
                rw [hheight_eq]
                exact mul_lt_mul_of_pos_left hdist (by positivity)
            _ = (d : ℝ) ^ 2 * (2 : ℝ) ^ d * ((archTreeNode τ' ε k).height : ℝ) ^ (1 - (τ' d : ℝ)) := by
                rw [mul_assoc, hcomb]
        -- ‖Fk(ξ + 2i)‖ ≤ 3^(d+1) * Hk
        have hnorm_2i_le3 : ‖(ξ : ℂ) + 2 * Complex.I‖ ≤ 3 := by
          have hsq : ‖(ξ : ℂ) + 2 * Complex.I‖ ^ 2 ≤ 3 ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq]
            have : Complex.normSq ((ξ : ℂ) + 2 * Complex.I) = ξ ^ 2 + 4 := by
              simp [Complex.normSq_apply]; ring
            rw [this]
            nlinarith [hξ_bds.1, hξ_bds.2]
          nlinarith [norm_nonneg ((ξ : ℂ) + 2 * Complex.I)]
        have hFk_2i : ‖Polynomial.aeval ((ξ : ℂ) + 2 * Complex.I) Fk‖ ≤
            (3 : ℝ) ^ (d + 1) * ((archTreeNode τ' ε k).height : ℝ) := by
          rw [archTreeNode_height_eq]
          exact poly_aeval_norm_le_three_pow Fk hFk_deg.le hnorm_2i_le3
        -- Combine into ‖Gk(ζ)‖ < Cd * H(Gk)^{-(τ' d - 2)/2}
        have hHk_pos : (0 : ℝ) < ((archTreeNode τ' ε k).height : ℝ) := by
          have := archEnv_hLow_pos τ' k
          exact_mod_cast lt_of_lt_of_le (by omega) (le_trans hk_inv.h_ge_low hk_inv.h_ge_formula)
        have hHG_pos : (0 : ℝ) < (polyHeight Gk : ℝ) := by
          exact_mod_cast lt_of_lt_of_le zero_lt_one (polyHeight_pos_of_ne_zero hGk0)
        have hHG_le : (polyHeight Gk : ℝ) ≤ (4 : ℝ) ^ (2 * d + 2) * ((archTreeNode τ' ε k).height : ℝ) ^ 2 := by
          rw [archTreeNode_height_eq]
          dsimp only [Gk]
          exact_mod_cast normPoly_polyHeight_le Fk hFk_deg.le
        have hHk_inv_le : ((archTreeNode τ' ε k).height : ℝ) ^ (2 - (τ' d : ℝ)) ≤
            ((4 : ℝ) ^ (2 * d + 2)) ^ (((τ' d - 2 : ℕ) : ℝ) / 2) *
              (polyHeight Gk : ℝ) ^ (-(((τ' d - 2 : ℕ) : ℝ) / 2)) := by
          have hexp_eq : 2 - (τ' d : ℝ) = -(((τ' d - 2 : ℕ) : ℝ) / 2) * 2 := by
            rw [Nat.cast_sub hτ'd_ge2]; push_cast; ring
          have h1 : (polyHeight Gk : ℝ) / (4 : ℝ) ^ (2 * d + 2) ≤ ((archTreeNode τ' ε k).height : ℝ) ^ 2 := by
            rw [div_le_iff₀ (by positivity)]; linarith
          have hneg : -(((τ' d - 2 : ℕ) : ℝ) / 2) ≤ 0 := by
            have : (0 : ℝ) ≤ ((τ' d - 2 : ℕ) : ℝ) / 2 := by positivity
            linarith
          have hr := Real.rpow_le_rpow_of_nonpos (by positivity) h1 hneg
          rw [← Real.rpow_natCast ((archTreeNode τ' ε k).height : ℝ) 2,
              ← Real.rpow_mul hHk_pos.le, Real.div_rpow hHG_pos.le (by positivity)] at hr
          have h4inv : ((4 : ℝ) ^ (2 * d + 2)) ^ (-(((τ' d - 2 : ℕ) : ℝ) / 2)) =
              (((4 : ℝ) ^ (2 * d + 2)) ^ (((τ' d - 2 : ℕ) : ℝ) / 2))⁻¹ :=
            Real.rpow_neg (by positivity) _
          rw [h4inv, div_inv_eq_mul] at hr
          have hexp2 : ((2 : ℕ) : ℝ) * -(((τ' d - 2 : ℕ) : ℝ) / 2) = 2 - (τ' d : ℝ) := by
            rw [Nat.cast_sub hτ'd_ge2]; push_cast; ring
          rw [hexp2, mul_comm] at hr
          exact hr
        -- Show Cd < H(Gk)^δ since H(Gk) ≥ H_low_k ≥ k > B0 > Cd^(1/δ)
        have hHG_gt_B0 : (B0 : ℝ) < (polyHeight Gk : ℝ) := by
          have hlead_ge : (archEnv τ' k).hLow ≤ (Fk.leadingCoeff).natAbs := by
            have hpoly : Fk = archTranslatePoly d (archM d) (2 ^ (archTreeNode τ' ε k).exp) (archTreeNode τ' ε k).pInt := by
              simpa [Fk, hk_deg] using archTreeNode_poly_eq τ' ε k
            have hL := (lemma_2_3 hd (archM_mod_four d) hk_inv.exp_ge_one hk_inv.p_pos.le hk_inv.p_lt.le).2.2.1
            rw [hpoly, hL]
            have hcast : ((archM d : ℤ) * (2 ^ (archTreeNode τ' ε k).exp : ℤ) ^ d).natAbs =
                archM d * (2 ^ (archTreeNode τ' ε k).exp) ^ d := by
              rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_pow]; simp
            rw [hcast]
            simpa [hk_deg] using hk_inv.h_ge_low
          have hHG_ge_lead : (Fk.leadingCoeff).natAbs ≤ polyHeight Gk := by
            have htop : Gk.coeff (2 * Fk.natDegree) = Fk.leadingCoeff ^ 2 := normPoly_coeff_top Fk
            have h1 := coeff_natAbs_le_polyHeight Gk (2 * Fk.natDegree)
            rw [htop, Int.natAbs_pow] at h1
            exact le_trans (Nat.le_self_pow (by norm_num) _) h1
          have h1 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
          have h2 : 2 ^ k ≤ 2 ^ (2 ^ k) := Nat.lt_two_pow_self.le
          have h3 : 2 ^ (2 ^ k) ≤ 16 ^ (2 ^ k) := Nat.pow_le_pow_left (by norm_num) _
          have h4 := archEnv_hLow_ge_sixteen_pow hτ' k
          exact_mod_cast (by omega : B0 < polyHeight Gk)
        have hCd_lt : Cd < (polyHeight Gk : ℝ) ^ δ := by
          have hgt : Cd ^ (1 / δ) < (polyHeight Gk : ℝ) := lt_trans hB0 hHG_gt_B0
          have hr := Real.rpow_lt_rpow (Real.rpow_nonneg hCd_pos.le _) hgt hδ_pos
          rw [← Real.rpow_mul hCd_pos.le, one_div_mul_cancel hδ_pos.ne', Real.rpow_one] at hr
          exact hr
        have hcomb_Hk : ((archTreeNode τ' ε k).height : ℝ) ^ (1 - (τ' d : ℝ)) *
            ((archTreeNode τ' ε k).height : ℝ) = ((archTreeNode τ' ε k).height : ℝ) ^ (2 - (τ' d : ℝ)) := by
          nth_rw 2 [← Real.rpow_one ((archTreeNode τ' ε k).height : ℝ)]
          rw [← Real.rpow_add hHk_pos]; congr 1; ring
        have hcomb_HG : (polyHeight Gk : ℝ) ^ δ * (polyHeight Gk : ℝ) ^ (-(((τ' d - 2 : ℕ) : ℝ) / 2)) =
            (polyHeight Gk : ℝ) ^ (-w) := by
          rw [← Real.rpow_add hHG_pos]; congr 1; dsimp only [δ]; ring
        rw [hGk_eval]
        calc |Polynomial.aeval ξ Fk| * ‖Polynomial.aeval ((ξ : ℂ) + 2 * Complex.I) Fk‖
            ≤ |Polynomial.aeval ξ Fk| * ((3 : ℝ) ^ (d + 1) * ((archTreeNode τ' ε k).height : ℝ)) :=
              mul_le_mul_of_nonneg_left hFk_2i (abs_nonneg _)
          _ < ((d : ℝ) ^ 2 * (2 : ℝ) ^ d * ((archTreeNode τ' ε k).height : ℝ) ^ (1 - (τ' d : ℝ))) *
              ((3 : ℝ) ^ (d + 1) * ((archTreeNode τ' ε k).height : ℝ)) :=
              mul_lt_mul_of_pos_right hFk_ξ (by positivity)
          _ = (d : ℝ) ^ 2 * (2 : ℝ) ^ d * (3 : ℝ) ^ (d + 1) *
              (((archTreeNode τ' ε k).height : ℝ) ^ (1 - (τ' d : ℝ)) * ((archTreeNode τ' ε k).height : ℝ)) := by ring
          _ = (d : ℝ) ^ 2 * (2 : ℝ) ^ d * (3 : ℝ) ^ (d + 1) *
              ((archTreeNode τ' ε k).height : ℝ) ^ (2 - (τ' d : ℝ)) := by rw [hcomb_Hk]
          _ ≤ (d : ℝ) ^ 2 * (2 : ℝ) ^ d * (3 : ℝ) ^ (d + 1) *
              (((4 : ℝ) ^ (2 * d + 2)) ^ (((τ' d - 2 : ℕ) : ℝ) / 2) *
                (polyHeight Gk : ℝ) ^ (-(((τ' d - 2 : ℕ) : ℝ) / 2))) :=
              mul_le_mul_of_nonneg_left hHk_inv_le (by positivity)
          _ = Cd * (polyHeight Gk : ℝ) ^ (-(((τ' d - 2 : ℕ) : ℝ) / 2)) := by dsimp only [Cd]; ring
          _ < (polyHeight Gk : ℝ) ^ δ * (polyHeight Gk : ℝ) ^ (-(((τ' d - 2 : ℕ) : ℝ) / 2)) :=
              mul_lt_mul_of_pos_right hCd_lt (Real.rpow_pos_of_pos hHG_pos _)
          _ = (polyHeight Gk : ℝ) ^ (-w) := hcomb_HG
      have hcoe_div : ((((τ d - 2 : ℕ) : ℝ) / 2 : ℝ) : EReal) = (((τ d - 2 : ℕ) : ℝ) / 2 : EReal) := by
        rw [EReal.coe_div]; rfl
      rw [← hcoe_div]
      cases hM : mahlerW ζ (2 * d) with
      | top => exact le_top
      | bot =>
        have := hw_lt (((τ d - 2 : ℕ) : ℝ) / 2 - 1) (by linarith)
        rw [hM] at this
        exact absurd this (not_le.mpr (EReal.bot_lt_coe _))
      | coe r =>
        rw [EReal.coe_le_coe_iff]
        by_contra hlt
        push Not at hlt
        have := hw_lt ((r + ((τ d - 2 : ℕ) : ℝ) / 2) / 2) (by linarith)
        rw [hM, EReal.coe_le_coe_iff] at this
        linarith
    have hζ_T : IsComplexTNumber ζ := by
      refine ⟨?_, ?_⟩
      · intro n hn
        have hc := archc_pos hτ' (show 1 ≤ 2 * n by omega)
        have hC := archC_pos hτ' (show 1 ≤ 2 * n by omega)
        exact mahlerW_lt_top_of_measure ζ n
          (archc τ' hτ' (2 * n) / ((3 : ℝ) ^ (n + 1) * (4 : ℝ) ^ ((2 * n + 2 : ℝ) * archC τ' (2 * n))))
          (2 * archC τ' (2 * n) + 1)
          (by positivity) (by linarith) (hζ_meas n hn)
      · intro M N
        set d := max (max N 2) (Nat.ceil M + 2)
        have hd2 : 2 ≤ d := le_trans (le_max_right N 2) (le_max_left _ _)
        refine ⟨2 * d, by have := le_trans (le_max_left N 2) (le_max_left _ (Nat.ceil M + 2)); omega, by omega, ?_⟩
        have hle : M * ((2 * d : ℕ) : ℝ) ≤ ((τ d - 2 : ℕ) : ℝ) / 2 := by
          have hM_le : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
          have hd_ge_M : M + 2 ≤ (d : ℝ) := by
            have h1 : Nat.ceil M + 2 ≤ d := le_max_right _ _
            have h1_r : (Nat.ceil M : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast h1
            linarith
          have hτd : 4 * d ^ 2 ≤ τ d := hτ d hd2
          have hτd_ge2 : 2 ≤ τ d := by nlinarith
          rw [Nat.cast_sub hτd_ge2]
          have hτd_r : 4 * (d : ℝ) ^ 2 ≤ (τ d : ℝ) := by exact_mod_cast hτd
          have hd2_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
          push_cast
          nlinarith
        have hcoe_div : ((((τ d - 2 : ℕ) : ℝ) / 2 : ℝ) : EReal) = (((τ d - 2 : ℕ) : ℝ) / 2 : EReal) := by
          rw [EReal.coe_div]; rfl
        exact le_trans (hcoe_div ▸ EReal.coe_le_coe_iff.mpr hle) (hζ_w d hd2)
    exact ⟨hζ_im, hζ_T, hζ_w, hζ_meas⟩

end EffectiveMahlerTNumbers
