import EffectiveMahlerTNumbers.ComputabilityPadic
import EffectiveMahlerTNumbers.UniformHelpers

/-!
# Uniform-in-`(τ, p)` Computability and Exact Constant Matching (p-Adic)

Establishes:
1. Equality between `padicCConst (padicTauTilde τ) _ p n` and the exact manuscript constant
   `exactPadicc τ p n` (equation (6.20)), and the exact representation
   `padicCConst τ hτ p n = (Real.sqrt (padicCDen τ hτ p n hn))⁻¹`.
2. Sharp finite-prefix dependence in `τ` for `padicEpoch`, `padicK0`, `padicK1`, `padicCExpRat`,
   and `padicTree` (`n + 1` entries for `c_n^{(p)}` and `C_n^{(p)}`; `M + 2` entries for `b_M`).
3. Single fixed total Mathlib Turing-computable functionals `padicCApproxUniform`,
   `padicCFUniform`, and `padicBFUniform` quantified uniformly over `τ`, `p`, `ε`, `n`, and `M`.
-/

namespace EffectiveMahlerTNumbers

/-! ### Exact Constant Identification and Inverse-Square-Root Representation -/

lemma padicEpoch_eq_exactPadicEpoch (τ : ℕ → ℕ) (hτ2 : 1 ≤ τ 2) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (padicEpoch τ p k).D = (exactPadicEpoch τ p k).epoch ∧
    (padicEpoch τ p k).d = (exactPadicEpoch τ p k).deg ∧
    (padicEpoch τ p k).qLow = (exactPadicEpoch τ p k).qLow ∧
    (padicEpoch τ p k).HLow = (exactPadicEpoch τ p k).hLow ∧
    (padicEpoch τ p k).qHigh = (exactPadicEpoch τ p k).qHigh ∧
    (padicEpoch τ p k).HHigh = (exactPadicEpoch τ p k).hHigh := by
  induction k with
  | zero =>
    simp [padicEpoch, padicEpochInit, exactPadicEpoch, padicE1_eq_exactPadicE1 p,
      padicU_eq_exactPadicU p]
  | succ k ih =>
    rcases ih with ⟨hD, hd, hqL, hHL, hqH, hHH⟩
    have hD2 : 2 ≤ (padicEpoch τ p k).D :=
      le_trans (padicEpoch_deg_bounds τ p k).1 (padicEpoch_deg_bounds τ p k).2
    have hT : padicT τ p ((padicEpoch τ p k).D + 1) =
        exactPadicT τ p ((exactPadicEpoch τ p k).epoch + 1) := by
      rw [← hD]
      exact padicT_eq_exactPadicT hτ2 p (by omega)
    simp only [padicEpoch, padicEpochStep, exactPadicEpoch, exactPadicEpochStep,
      hD, hd, hqL, hHL, hqH, hHH]
    rw [hD] at hT
    rw [hT]
    split_ifs <;> simp [padicU_eq_exactPadicU p]

lemma padicK0_eq_exactPadicK0 (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    padicK0 τ hτ p n hn = exactPadicK0 τ p n := by
  have hτ2 : 1 ≤ τ 2 := by have := hτ 2 le_rfl; omega
  have hne : { k : ℕ | (exactPadicEpoch τ p k).deg = n + 1 }.Nonempty := by
    refine ⟨padicK0 τ hτ p n hn, ?_⟩
    show (exactPadicEpoch τ p (padicK0 τ hτ p n hn)).deg = n + 1
    rw [← (padicEpoch_eq_exactPadicEpoch τ hτ2 p _).2.1]
    exact padicK0_deg τ hτ p hn
  unfold exactPadicK0
  apply le_antisymm
  · unfold padicK0
    have hmem : (exactPadicEpoch τ p _).deg = n + 1 := Nat.sInf_mem hne
    exact Nat.find_min' _ ⟨Nat.zero_le _, by
      show (padicEpoch τ p _).d = n + 1
      rwa [(padicEpoch_eq_exactPadicEpoch τ hτ2 p _).2.1]⟩
  · exact Nat.sInf_le (by
      show (exactPadicEpoch τ p (padicK0 τ hτ p n hn)).deg = n + 1
      rw [← (padicEpoch_eq_exactPadicEpoch τ hτ2 p _).2.1]
      exact padicK0_deg τ hτ p hn)

lemma padicCConst_eq_exactPadicc (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    let τ' := padicTauTilde τ
    have hτ' : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ' d := fun d hd => padicTauTilde_ge_four_sq τ hτ hd
    padicCConst τ' hτ' p n = exactPadicc τ p n := by
  intro τ' hτ'
  have hτ'2 : 1 ≤ τ' 2 := by have := hτ' 2 le_rfl; omega
  unfold padicCConst exactPadicc
  rw [dif_pos hn]
  have htau : τ' = tauTilde τ := rfl
  have hM : padicMStar τ' p n =
      max (p ^ 4) ((Finset.Icc 2 n).sup fun d => p ^ 4 * (2 * exactPadicU p d * 2 ^ d) ^ (τ' d)) := by
    unfold padicMStar
    congr 1
    exact Finset.sup_congr rfl fun d _ => by rw [padicU_eq_exactPadicU p d]
  have hK1 : padicK1 τ' p n =
      (p ^ 4) ^ (exactExpE τ n) *
        (max (p ^ 4) ((Finset.Icc 2 n).sup fun d => p ^ 4 * (2 * exactPadicU p d * 2 ^ d) ^ (τ' d))) ^
          (n * exactExpE τ n) := by
    unfold padicK1
    rw [hM]; rfl
  have hK0 := padicK0_eq_exactPadicK0 τ' hτ' p hn
  have hqH : padicQHigh τ' p (padicK0 τ' hτ' p n hn) =
      (exactPadicEpoch τ' p (exactPadicK0 τ' p n)).qHigh := by
    rw [hK0]
    exact (padicEpoch_eq_exactPadicEpoch τ' hτ'2 p _).2.2.2.2.1
  dsimp only
  rw [← htau, c2Padic_eq_exactC2Padic p n (n + 1), hqH, hK1]

/-- Exact positive integer `D_n^{(p)}` such that `padicCConst τ hτ p n = (Real.sqrt D_n^{(p)})⁻¹`. -/
def padicCDen (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) : ℕ :=
  c2PadicInvSq p n (n + 1) *
    (max (padicQHigh τ p (padicK0 τ hτ p n hn)) (padicK1 τ p n)) ^ (n * (2 * n + 3))

lemma padicCDen_pos (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ padicCDen τ hτ p n hn := by
  unfold padicCDen
  have hc2 : 0 < c2PadicInvSq p n (n + 1) := c2PadicInvSq_pos p n (n + 1)
  have hK1 : 0 < padicK1 τ p n := padicK1_pos τ hτ p n
  have hmax : 0 < max (padicQHigh τ p (padicK0 τ hτ p n hn)) (padicK1 τ p n) :=
    lt_of_lt_of_le hK1 (le_max_right _ _)
  exact Nat.succ_le_of_lt (by positivity)

private lemma padicQHigh_pos_u (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    1 ≤ padicQHigh τ p k := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hboth : 1 ≤ (padicEpoch τ p k).qHigh ∧ 1 ≤ (padicEpoch τ p k).HHigh := by
    induction k with
    | zero =>
      simp only [padicEpoch, padicEpochInit]
      have hu := padicU_pos p 2
      exact ⟨Nat.succ_le_of_lt (by positivity), Nat.succ_le_of_lt (by positivity)⟩
    | succ k ih =>
      simp only [padicEpoch, padicEpochStep]
      have hq : 1 ≤ p ^ 4 * (padicEpoch τ p k).HHigh ^ τ (padicEpoch τ p k).d :=
        Nat.succ_le_of_lt (Nat.mul_pos (pow_pos hp 4) (pow_pos ih.2 _))
      have hu := padicU_pos p (if (padicEpoch τ p k).d < (padicEpoch τ p k).D then ((padicEpoch τ p k).D, (padicEpoch τ p k).d + 1)
        else if (padicEpoch τ p k).HLow < padicT τ p ((padicEpoch τ p k).D + 1) then ((padicEpoch τ p k).D, 2)
        else ((padicEpoch τ p k).D + 1, 2)).2
      exact ⟨hq, Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by norm_num) hu) (pow_pos (by omega) _))⟩
  exact hboth.1

lemma padicCConst_eq_inv_sqrt (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    padicCConst τ hτ p n = (Real.sqrt (padicCDen τ hτ p n hn : ℝ))⁻¹ := by
  have hc2_pos : 0 < c2Padic p n (n + 1) := c2Padic_pos p n (n + 1)
  have hqH_pos : (0 : ℝ) < (padicQHigh τ p (padicK0 τ hτ p n hn) : ℝ) :=
    by exact_mod_cast padicQHigh_pos_u τ p _
  have hK1_pos : (0 : ℝ) < (padicK1 τ p n : ℝ) := by exact_mod_cast padicK1_pos τ hτ p n
  have hmin : min ((padicQHigh τ p (padicK0 τ hτ p n hn) : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))))
      ((padicK1 τ p n : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2)))) =
      ((max (padicQHigh τ p (padicK0 τ hτ p n hn)) (padicK1 τ p n) : ℕ) : ℝ) ^
        (-((n : ℝ) * ((n : ℝ) + 3 / 2))) := by
    push_cast
    rcases le_total (padicQHigh τ p (padicK0 τ hτ p n hn) : ℝ) (padicK1 τ p n : ℝ) with h | h
    · have he : -((n : ℝ) * ((n : ℝ) + 3 / 2)) ≤ 0 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
      rw [max_eq_right h, min_eq_right (Real.rpow_le_rpow_of_nonpos hqH_pos h he)]
    · have he : -((n : ℝ) * ((n : ℝ) + 3 / 2)) ≤ 0 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
      rw [max_eq_left h, min_eq_left (Real.rpow_le_rpow_of_nonpos hK1_pos h he)]
  have hc_pos : 0 < padicCConst τ hτ p n := padicCConst_pos τ hτ p hn
  apply inv_injective
  rw [inv_inv]
  have hsq : ((padicCConst τ hτ p n)⁻¹) ^ 2 = (padicCDen τ hτ p n hn : ℝ) := by
    unfold padicCConst padicCDen
    rw [dif_pos hn, hmin, mul_inv, mul_pow, c2Padic_inv_sq_eq p n (n + 1),
      Real.rpow_neg (by positivity), inv_inv, ← Real.rpow_natCast (_ ^ _),
      ← Real.rpow_mul (by positivity)]
    have hexp : (n : ℝ) * ((n : ℝ) + 3 / 2) * (2 : ℕ) = ((n * (2 * n + 3) : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_natCast]
    push_cast
    ring
  rw [← Real.sqrt_sq (inv_nonneg.mpr hc_pos.le), hsq]

/-! ### Finite-Prefix Dependence in `τ` -/

lemma padicEpoch_D_le (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (padicEpoch τ p k).D ≤ k + 2 := by
  induction k with
  | zero => simp [padicEpoch, padicEpochInit]
  | succ k ih =>
    simp only [padicEpoch, padicEpochStep]
    split_ifs <;> simp <;> omega

lemma padicEpoch_congr_lt {τ₁ τ₂ : ℕ → ℕ} (p : ℕ) [Fact p.Prime] {B : ℕ} (hB : 2 ≤ B)
    (h : ∀ d, 2 ≤ d → d ≤ B → τ₁ d = τ₂ d) {k : ℕ}
    (hk : ∀ j < k, (padicEpoch τ₁ p j).d ≤ B) :
    padicEpoch τ₁ p k = padicEpoch τ₂ p k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev := ih fun j hj => hk j (Nat.lt_succ_of_lt hj)
    have hd_lo : 2 ≤ (padicEpoch τ₁ p k).d := (padicEpoch_deg_bounds τ₁ p k).1
    have hd_hi : (padicEpoch τ₁ p k).d ≤ B := hk k (Nat.lt_succ_self k)
    have hT : padicT τ₁ p ((padicEpoch τ₁ p k).D + 1) = padicT τ₂ p ((padicEpoch τ₁ p k).D + 1) := by
      unfold padicT
      rw [h 2 le_rfl hB]
    simp only [padicEpoch, ← hprev, padicEpochStep, hT, h _ hd_lo hd_hi]

lemma padicDeg_le_of_lt_K0 (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] {n j : ℕ} (hn : 1 ≤ n) (hj : j < padicK0 τ hτ p n hn) :
    (padicEpoch τ p j).d ≤ n := by
  have hne : ∀ m < padicK0 τ hτ p n hn, (padicEpoch τ p m).d ≠ n + 1 := by
    intro m hm hdeg
    exact Nat.find_min (padicDeg_frequently_eq τ hτ p (by omega : 2 ≤ n + 1) 0) hm
      ⟨Nat.zero_le m, hdeg⟩
  induction j with
  | zero =>
    have h0 := hne 0 hj
    change 2 ≤ n
    change 2 ≠ n + 1 at h0
    omega
  | succ j ih =>
    have hprev := ih (Nat.lt_of_succ_lt hj)
    have hcur := hne (j + 1) hj
    simp only [padicEpoch, padicEpochStep] at hcur ⊢
    split_ifs at hcur ⊢ <;> simp at hcur ⊢ <;> omega

lemma padicK0_congr_tau {τ₁ τ₂ : ℕ → ℕ} (hτ₁ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ₁ d)
    (hτ₂ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ₂ d) (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ d, 2 ≤ d → d ≤ n → τ₁ d = τ₂ d) :
    padicK0 τ₁ hτ₁ p n hn = padicK0 τ₂ hτ₂ p n hn ∧
    padicEpoch τ₁ p (padicK0 τ₁ hτ₁ p n hn) = padicEpoch τ₂ p (padicK0 τ₂ hτ₂ p n hn) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hk1 : padicK0 τ₁ hτ₁ p 1 le_rfl = 0 :=
      Nat.eq_zero_of_le_zero (Nat.find_min' _ ⟨le_rfl, rfl⟩)
    have hk2 : padicK0 τ₂ hτ₂ p 1 le_rfl = 0 :=
      Nat.eq_zero_of_le_zero (Nat.find_min' _ ⟨le_rfl, rfl⟩)
    rw [hk1, hk2]
    exact ⟨rfl, rfl⟩
  · have hn2 : 2 ≤ n := by omega
    have henv : ∀ m ≤ padicK0 τ₁ hτ₁ p n hn, padicEpoch τ₁ p m = padicEpoch τ₂ p m := fun m hm =>
      padicEpoch_congr_lt p hn2 h fun j hj => padicDeg_le_of_lt_K0 τ₁ hτ₁ p hn (lt_of_lt_of_le hj hm)
    have hk_eq : padicK0 τ₁ hτ₁ p n hn = padicK0 τ₂ hτ₂ p n hn := by
      unfold padicK0
      apply le_antisymm
      · apply Nat.find_min'
        have hle : Nat.find (padicDeg_frequently_eq τ₂ hτ₂ p (by omega : 2 ≤ n + 1) 0) ≤
            padicK0 τ₁ hτ₁ p n hn :=
          Nat.find_min' _ ⟨Nat.zero_le _, by
            change (padicEpoch τ₂ p _).d = n + 1
            rw [← henv _ le_rfl]
            exact padicK0_deg τ₁ hτ₁ p hn⟩
        exact ⟨Nat.zero_le _, by
          change (padicEpoch τ₁ p _).d = n + 1
          rw [henv _ hle]
          exact (Nat.find_spec (padicDeg_frequently_eq τ₂ hτ₂ p (by omega : 2 ≤ n + 1) 0)).2⟩
      · have hdeg1 : (padicEpoch τ₂ p (padicK0 τ₁ hτ₁ p n hn)).d = n + 1 := by
          rw [← henv _ le_rfl]; exact padicK0_deg τ₁ hτ₁ p hn
        exact Nat.find_min' _ ⟨Nat.zero_le _, hdeg1⟩
    refine ⟨hk_eq, ?_⟩
    rw [← hk_eq]
    exact henv _ le_rfl

lemma padicK1_congr_tau {τ₁ τ₂ : ℕ → ℕ} (p : ℕ) [Fact p.Prime] {n : ℕ}
    (h : ∀ d, 2 ≤ d → d ≤ n → τ₁ d = τ₂ d) :
    padicK1 τ₁ p n = padicK1 τ₂ p n := by
  have hE : padicExpE τ₁ n = padicExpE τ₂ n :=
    Finset.prod_congr rfl fun d hd => by
      have := Finset.mem_Icc.mp hd; rw [h d this.1 this.2]
  have hM : padicMStar τ₁ p n = padicMStar τ₂ p n := by
    unfold padicMStar; congr 1
    exact Finset.sup_congr rfl fun d hd => by
      have := Finset.mem_Icc.mp hd; rw [h d this.1 this.2]
  unfold padicK1
  rw [hE, hM]

lemma padicTree_congr_tau {τ₁ τ₂ : ℕ → ℕ} (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) {k : ℕ}
    (h : ∀ d, 2 ≤ d → d < k + 2 → τ₁ d = τ₂ d) :
    padicTree τ₁ p ε k = padicTree τ₂ p ε k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev := ih fun d hd1 hd2 => h d hd1 (by omega)
    have hB : 2 ≤ k + 2 := by omega
    have hle : ∀ d, 2 ≤ d → d ≤ k + 2 → τ₁ d = τ₂ d := fun d hd1 hd2 => h d hd1 (by omega)
    have henv_k : padicEpoch τ₁ p k = padicEpoch τ₂ p k :=
      padicEpoch_congr_lt p hB hle fun j hj =>
        le_trans (padicEpoch_deg_bounds τ₁ p j).2 (le_trans (padicEpoch_D_le τ₁ p j) (by omega))
    have henv_k1 : padicEpoch τ₁ p (k + 1) = padicEpoch τ₂ p (k + 1) :=
      padicEpoch_congr_lt p hB hle fun j hj =>
        le_trans (padicEpoch_deg_bounds τ₁ p j).2 (le_trans (padicEpoch_D_le τ₁ p j) (by omega))
    have hdeg_k : 2 ≤ (padicEpoch τ₁ p k).d ∧ (padicEpoch τ₁ p k).d ≤ k + 2 :=
      ⟨(padicEpoch_deg_bounds τ₁ p k).1,
        le_trans (padicEpoch_deg_bounds τ₁ p k).2 (padicEpoch_D_le τ₁ p k)⟩
    simp only [padicTree, padicTreeStep, padicDeg, hprev, henv_k, henv_k1]
    rw [← henv_k, h _ hdeg_k.1 (by omega)]

/-! ### Uniform-in-`(τ, p)` Total Prefix Functionals and Computability -/

private abbrev PEpochTupleU := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev PTreeTupleU := ℕ × ℤ × ℕ

private def padicEpochToTupleU (s : PadicEpochState) : PEpochTupleU :=
  (s.D, s.d, s.qLow, s.HLow, s.qHigh, s.HHigh)

private def padicEpochInitUT (p : ℕ) : PEpochTupleU :=
  let q1 := p ^ padicE1U p
  (2, 2, q1, q1 ^ 2, q1, 2 * padicU_UU p 2 * (2 * q1) ^ 2)

private def padicEpochStepUT (τPref : List ℕ) (p : ℕ) (t : PEpochTupleU) : PEpochTupleU :=
  let D := t.1
  let d := t.2.1
  let HLow := t.2.2.2.1
  let HHigh := t.2.2.2.2.2
  let t2 := clampTauMono τPref 2
  let td := clampTauMono τPref d
  let nextPair : ℕ × ℕ :=
    if d < D then (D, d + 1)
    else if HLow < padicTU3 t2 p (D + 1) then (D, 2)
    else (D + 1, 2)
  let D' := nextPair.1
  let d' := nextPair.2
  let qL' := p ^ 3 * HLow ^ td
  let qH' := p ^ 4 * HHigh ^ td
  (D', d', qL', qL' ^ d', qH', 2 * padicU_UU p d' * (2 * qH') ^ d')

private def padicEpochUT (τPref : List ℕ) (p k : ℕ) : PEpochTupleU :=
  Nat.rec (padicEpochInitUT p) (fun _ ih => padicEpochStepUT τPref p ih) k

private lemma padicTU3_eq_padicT (τ : ℕ → ℕ) {p : ℕ} (hp : p.Prime) (D : ℕ) :
    padicTU3 (τ 2) p D = padicT τ p D := by
  unfold padicTU3 padicT
  congr 1
  exact Finset.sup_congr rfl fun n _ => padicTTermU_eq (τ 2) hp D n

private lemma padicEpochUT_eq (τPref : List ℕ) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    padicEpochUT τPref p k = padicEpochToTupleU (padicEpoch (clampTauMono τPref) p k) := by
  have hp : p.Prime := Fact.out
  induction k with
  | zero =>
    simp [padicEpochUT, padicEpochInitUT, padicEpochToTupleU, padicEpoch, padicEpochInit,
      padicE1U_eq hp, padicU_UU_eq hp]
  | succ k ih =>
    change padicEpochStepUT τPref p (padicEpochUT τPref p k) = _
    rw [ih]
    simp only [padicEpochStepUT, padicEpochToTupleU, padicEpoch, padicEpochStep,
      padicTU3_eq_padicT _ hp, padicU_UU_eq hp]

private lemma computable_clampTauMonoP : Computable₂ clampTauMono := by
  unfold clampTauMono
  exact padicU_computable_sup_Icc
    (primrec₂_clampTau.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd)
    (Computable.const 2) Computable.snd

private def pEpNextPairU (x : (List ℕ × ℕ) × PEpochTupleU) : ℕ × ℕ :=
  if x.2.2.1 < x.2.1 then (x.2.1, x.2.2.1 + 1)
  else if x.2.2.2.2.1 < padicTU3 (clampTauMono x.1.1 2) x.1.2 (x.2.1 + 1) then (x.2.1, 2)
  else (x.2.1 + 1, 2)

private lemma computable_pEpNextPairU : Computable pEpNextPairU := by
  let SIn := (List ℕ × ℕ) × PEpochTupleU
  have hτ : Computable (fun x : SIn => x.1.1) := Computable.fst.comp Computable.fst
  have hp : Computable (fun x : SIn => x.1.2) := Computable.snd.comp Computable.fst
  have ht : Computable (fun x : SIn => x.2) := Computable.snd
  have ht1 : Computable (fun x : SIn => x.2.2) := @Computable.comp _ _ _ _ _ _ Prod.snd _ Computable.snd ht
  have ht2p : Computable (fun x : SIn => x.2.2.2) := @Computable.comp _ _ _ _ _ _ Prod.snd _ Computable.snd ht1
  have hD : Computable (fun x : SIn => x.2.1) := @Computable.comp _ _ _ _ _ _ Prod.fst _ Computable.fst ht
  have hd : Computable (fun x : SIn => x.2.2.1) := @Computable.comp _ _ _ _ _ _ Prod.fst _ Computable.fst ht1
  have ht3p : Computable (fun x : SIn => x.2.2.2.2) := @Computable.comp _ _ _ _ _ _ Prod.snd _ Computable.snd ht2p
  have hHL : Computable (fun x : SIn => x.2.2.2.2.1) := @Computable.comp _ _ _ _ _ _ Prod.fst _ Computable.fst ht3p
  have ht2 : Computable (fun x : SIn => clampTauMono x.1.1 2) :=
    computable_clampTauMonoP.comp hτ (Computable.const 2)
  have hD1 : Computable (fun x : SIn => x.2.1 + 1) :=
    (Primrec.succ.to_comp.comp hD).of_eq fun _ => rfl
  have hd1 : Computable (fun x : SIn => x.2.2.1 + 1) :=
    (Primrec.succ.to_comp.comp hd).of_eq fun _ => rfl
  have hTarg : Computable (fun x : SIn => (clampTauMono x.1.1 2, x.1.2, x.2.1 + 1)) :=
    ht2.pair (hp.pair hD1)
  have hT_raw := @Computable.comp _ _ _ _ _ _ (fun y : ℕ × ℕ × ℕ => padicTU3 y.1 y.2.1 y.2.2) _ computable_padicTU3 hTarg
  have hT : Computable (fun x : SIn => padicTU3 (clampTauMono x.1.1 2) x.1.2 (x.2.1 + 1)) :=
    hT_raw.of_eq fun ⟨⟨_, _⟩, _⟩ => rfl
  have hlt1 := padicU_computable_nat_lt hd hD
  have hlt2 := padicU_computable_nat_lt hHL hT
  exact padicU_computable_ite hlt1 (hD.pair hd1)
    (padicU_computable_ite hlt2 (hD.pair (Computable.const 2)) (hD1.pair (Computable.const 2)))

private lemma computable_padicEpochStepUT :
    Computable (fun x : (List ℕ × ℕ) × PEpochTupleU => padicEpochStepUT x.1.1 x.1.2 x.2) := by
  let SIn := (List ℕ × ℕ) × PEpochTupleU
  have hpow : Computable₂ (fun a b : ℕ => a ^ b) := padicU_primrec_nat_pow.to_comp
  have hmul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
  have hτ : Computable (fun x : SIn => x.1.1) := Computable.fst.comp Computable.fst
  have hp : Computable (fun x : SIn => x.1.2) := Computable.snd.comp Computable.fst
  have ht : Computable (fun x : SIn => x.2) := Computable.snd
  have ht1 : Computable (fun x : SIn => x.2.2) := @Computable.comp _ _ _ _ _ _ Prod.snd _ Computable.snd ht
  have ht2p : Computable (fun x : SIn => x.2.2.2) := @Computable.comp _ _ _ _ _ _ Prod.snd _ Computable.snd ht1
  have ht3p : Computable (fun x : SIn => x.2.2.2.2) := @Computable.comp _ _ _ _ _ _ Prod.snd _ Computable.snd ht2p
  have hd : Computable (fun x : SIn => x.2.2.1) := @Computable.comp _ _ _ _ _ _ Prod.fst _ Computable.fst ht1
  have ht4p : Computable (fun x : SIn => x.2.2.2.2.2) := @Computable.comp _ _ _ _ _ _ Prod.snd _ Computable.snd ht3p
  have hHL : Computable (fun x : SIn => x.2.2.2.2.1) := @Computable.comp _ _ _ _ _ _ Prod.fst _ Computable.fst ht3p
  have hHH : Computable (fun x : SIn => x.2.2.2.2.2.2) := @Computable.comp _ _ _ _ _ _ Prod.snd _ Computable.snd ht4p
  have htd : Computable (fun x : SIn => clampTauMono x.1.1 x.2.2.1) :=
    computable_clampTauMonoP.comp hτ hd
  have hD' : Computable (fun x : SIn => (pEpNextPairU x).1) :=
    @Computable.comp _ _ _ _ _ _ Prod.fst pEpNextPairU Computable.fst computable_pEpNextPairU
  have hd' : Computable (fun x : SIn => (pEpNextPairU x).2) :=
    @Computable.comp _ _ _ _ _ _ Prod.snd pEpNextPairU Computable.snd computable_pEpNextPairU
  let fQL : SIn → ℕ := fun x => x.1.2 ^ 3 * x.2.2.2.2.1 ^ clampTauMono x.1.1 x.2.2.1
  let fQH : SIn → ℕ := fun x => x.1.2 ^ 4 * x.2.2.2.2.2.2 ^ clampTauMono x.1.1 x.2.2.1
  have hqL' : Computable fQL := hmul.comp (hpow.comp hp (Computable.const 3)) (hpow.comp hHL htd)
  have hqH' : Computable fQH := hmul.comp (hpow.comp hp (Computable.const 4)) (hpow.comp hHH htd)
  let fHL : SIn → ℕ := fun x => fQL x ^ (pEpNextPairU x).2
  let fHH : SIn → ℕ := fun x => 2 * padicU_UU x.1.2 (pEpNextPairU x).2 * (2 * fQH x) ^ (pEpNextPairU x).2
  have hHL' : Computable fHL := hpow.comp hqL' hd'
  have hu' : Computable (fun x : SIn => padicU_UU x.1.2 (pEpNextPairU x).2) := padicU_computable_UU.comp hp hd'
  have hHH' : Computable fHH :=
    hmul.comp (hmul.comp (Computable.const 2) hu') (hpow.comp (hmul.comp (Computable.const 2) hqH') hd')
  have hp4 : Computable (fun x : SIn => (fQH x, fHH x)) := hqH'.pair hHH'
  have hp3 : Computable (fun x : SIn => (fHL x, fQH x, fHH x)) := hHL'.pair hp4
  have hp2 : Computable (fun x : SIn => (fQL x, fHL x, fQH x, fHH x)) := hqL'.pair hp3
  have hp1 : Computable (fun x : SIn => ((pEpNextPairU x).2, fQL x, fHL x, fQH x, fHH x)) := hd'.pair hp2
  exact (hD'.pair hp1).of_eq fun x => by
    unfold padicEpochStepUT
    rfl

private lemma computable_padicEpochUT :
    Computable (fun x : List ℕ × ℕ × ℕ => padicEpochUT x.1 x.2.1 x.2.2) := by
  have hpow : Computable₂ (fun a b : ℕ => a ^ b) := padicU_primrec_nat_pow.to_comp
  have hmul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
  have hinit : Computable (fun a : (List ℕ × ℕ) × ℕ => padicEpochInitUT a.1.2) := by
    have hp : Computable (fun a : (List ℕ × ℕ) × ℕ => a.1.2) := Computable.snd.comp Computable.fst
    have hq1 := hpow.comp hp (computable_padicE1U.comp hp)
    have hq1sq := hpow.comp hq1 (Computable.const 2)
    have hu2 := padicU_computable_UU.comp hp (Computable.const 2)
    have hHH := hmul.comp (hmul.comp (Computable.const 2) hu2) (hpow.comp (hmul.comp (Computable.const 2) hq1) (Computable.const 2))
    exact (Computable.const 2).pair ((Computable.const 2).pair (hq1.pair (hq1sq.pair (hq1.pair hHH))))
  have harg : Computable (fun x : ((List ℕ × ℕ) × ℕ) × (ℕ × PEpochTupleU) => (x.1.1, x.2.2)) :=
    (Computable.fst.comp Computable.fst).pair (Computable.snd.comp Computable.snd)
  let gStep : (List ℕ × ℕ) × PEpochTupleU → PEpochTupleU := fun y => padicEpochStepUT y.1.1 y.1.2 y.2
  have hstep : Computable (fun x : ((List ℕ × ℕ) × ℕ) × (ℕ × PEpochTupleU) => gStep (x.1.1, x.2.2)) :=
    @Computable.comp _ _ _ _ _ _ gStep _ computable_padicEpochStepUT harg
  have hf : Computable (fun x : (List ℕ × ℕ) × ℕ => padicEpochUT x.1.1 x.1.2 x.2) :=
    (@Computable.nat_rec ((List ℕ × ℕ) × ℕ) PEpochTupleU _ _
      (fun x => x.2) (fun a => padicEpochInitUT a.1.2) (fun a ih => gStep (a.1, ih.2))
      Computable.snd hinit hstep).of_eq fun ⟨⟨τPref, p⟩, k⟩ => by
        induction k with
        | zero => rfl
        | succ k ih => exact congrArg (padicEpochStepUT τPref p) ih
  have hre : Computable (fun x : List ℕ × ℕ × ℕ => ((x.1, x.2.1), x.2.2)) :=
    (Computable.fst.pair (Computable.fst.comp Computable.snd)).pair (Computable.snd.comp Computable.snd)
  exact (@Computable.comp _ _ _ _ _ _ (fun x : (List ℕ × ℕ) × ℕ => padicEpochUT x.1.1 x.1.2 x.2) _ hf hre).of_eq fun ⟨_, _, _⟩ => rfl

private abbrev padicK0UTPred (x : List ℕ × ℕ × ℕ) (k : ℕ) : Prop :=
  if x.2.1.Prime ∧ 1 ≤ x.2.2 then (padicEpochUT x.1 x.2.1 k).2.1 = x.2.2 + 1 else k = 0

private lemma padicK0UT_exists (x : List ℕ × ℕ × ℕ) : ∃ k, padicK0UTPred x k := by
  rcases x with ⟨τPref, p, n⟩
  by_cases h : p.Prime ∧ 1 ≤ n
  · haveI : Fact p.Prime := ⟨h.1⟩
    rcases padicDeg_frequently_eq (clampTauMono τPref) (clampTauMono_ge τPref) p
        (by omega : 2 ≤ n + 1) 0 with ⟨k, _, hdeg⟩
    refine ⟨k, ?_⟩
    simp only [padicK0UTPred, h, and_self, ↓reduceIte, padicEpochUT_eq]
    exact hdeg
  · exact ⟨0, by simp [padicK0UTPred, h]⟩

private def padicK0UT (τPref : List ℕ) (p n : ℕ) : ℕ :=
  Nat.find (padicK0UT_exists (τPref, p, n))

private lemma padicK0UT_eq (τPref : List ℕ) (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    padicK0UT τPref p n = padicK0 (clampTauMono τPref) (clampTauMono_ge τPref) p n hn := by
  have hp : p.Prime := Fact.out
  unfold padicK0UT padicK0
  exact Nat.find_congr' fun {k} => by
    simp [padicK0UTPred, hp, hn, padicEpochUT_eq, padicEpochToTupleU, padicDeg]

private def padicK1UT (τPref : List ℕ) (p n : ℕ) : ℕ :=
  let τ := clampTauMono τPref
  let E := padicExpE τ n
  let MStar := max (p ^ 4) ((Finset.Icc 2 n).sup fun d => p ^ 4 * (2 * padicU_UU p d * 2 ^ d) ^ (τ d))
  (p ^ 4) ^ E * MStar ^ (n * E)

private lemma padicK1UT_eq (τPref : List ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicK1UT τPref p n = padicK1 (clampTauMono τPref) p n := by
  have hp : p.Prime := Fact.out
  unfold padicK1UT padicK1 padicMStar
  have hM : (Finset.Icc 2 n).sup (fun d => p ^ 4 * (2 * padicU_UU p d * 2 ^ d) ^ clampTauMono τPref d) =
      (Finset.Icc 2 n).sup (fun d => p ^ 4 * (2 * padicU p d * 2 ^ d) ^ clampTauMono τPref d) :=
    Finset.sup_congr rfl fun d _ => by rw [padicU_UU_eq hp d]
  dsimp only; rw [hM]

private def padicCDenUT (τPref : List ℕ) (p n : ℕ) : ℕ :=
  c2PadicInvSqU p n (n + 1) *
    (max (padicEpochUT τPref p (padicK0UT τPref p n)).2.2.2.2.1 (padicK1UT τPref p n)) ^
      (n * (2 * n + 3))

private def padicTreeInitUT (p : ℕ) : PTreeTupleU :=
  let e0 := padicE1U p
  (e0, 0, polyHeight (padicTranslatePolyComp 2 (padicU_UU p 2) (p ^ e0) 0))

private abbrev PTreeStepInU := (List ℕ × ℕ × List Bool) × (ℕ × PTreeTupleU)

private def pStepE1UT (x : PTreeStepInU) : ℕ :=
  let dk := (padicEpochUT x.1.1 x.1.2.1 x.2.1).2.1
  Nat.clog x.1.2.1 (x.1.2.1 ^ 3 * x.2.2.2.2 ^ clampTauMono x.1.1 dk)

private def pStepA1UT (x : PTreeStepInU) : ℤ :=
  let p := x.1.2.1
  let dk := (padicEpochUT x.1.1 p x.2.1).2.1
  let e1 := pStepE1UT x
  let b : ℤ := if x.1.2.2.getD x.2.1 false then 1 else 0
  let approx := padicBinomApprox p dk (padicU_KU p dk) (padicU_VU p dk) e1
  let raw : ℤ := x.2.2.2.1 + ((p ^ x.2.2.1 : ℕ) : ℤ) * approx + (1 + b) * ((p ^ (e1 - 2) : ℕ) : ℤ)
  raw % ((p ^ e1 : ℕ) : ℤ)

private def pStepH1UT (x : PTreeStepInU) : ℕ :=
  let p := x.1.2.1
  let dk1 := (padicEpochUT x.1.1 p (x.2.1 + 1)).2.1
  polyHeight (padicTranslatePolyComp dk1 (padicU_UU p dk1) (p ^ pStepE1UT x) (pStepA1UT x))

private def padicTreeUT (τPref : List ℕ) (p : ℕ) (bits : List Bool) (k : ℕ) : PTreeTupleU :=
  Nat.rec (padicTreeInitUT p)
    (fun y ih => (pStepE1UT ((τPref, p, bits), (y, ih)),
                  pStepA1UT ((τPref, p, bits), (y, ih)),
                  pStepH1UT ((τPref, p, bits), (y, ih)))) k

private lemma padicTreeUT_eq (τPref : List ℕ) (p : ℕ) [Fact p.Prime] (bits : List Bool) (k : ℕ) :
    let t := padicTree (clampTauMono τPref) p (fun i => bits.getD i false) k
    padicTreeUT τPref p bits k = (t.e, t.a, t.H) := by
  have hp : p.Prime := Fact.out
  induction k with
  | zero =>
    simp [padicTreeUT, padicTreeInitUT, padicTree, padicTreeInit, padicE1U_eq hp, padicU_UU_eq hp]
  | succ k ih =>
    change (pStepE1UT ((τPref, p, bits), (k, padicTreeUT τPref p bits k)),
            pStepA1UT ((τPref, p, bits), (k, padicTreeUT τPref p bits k)),
            pStepH1UT ((τPref, p, bits), (k, padicTreeUT τPref p bits k))) = _
    rw [ih]
    simp only [pStepE1UT, pStepA1UT, pStepH1UT, padicTree, padicTreeStep, padicDeg,
      padicEpochUT_eq, padicEpochToTupleU, padicU_KU_eq hp, padicU_VU_eq hp, padicU_UU_eq hp]

/-- Uniform rational approximant to `exactPadicc τ p n` within `2^{-M}`, satisfying
`0 < q ≤ exactPadicc τ p n`. -/
def padicCApproxUniform (τPref : List ℕ) (p n M : ℕ) : ℚ :=
  invSqrtApprox (padicCDenUT τPref p n) M

/-- Uniform exact evaluator for `exactPadicC τ n` (equation (6.19)). -/
def padicCFUniform (τPref : List ℕ) (n : ℕ) : ℚ :=
  padicCExpRat (clampTauMono τPref) n

/-- Uniform finite-prefix integer approximant to `Φ_p ε` within `p^{-M}`. -/
def padicBFUniform (τPref : List ℕ) (p : ℕ) (bits : List Bool) (M : ℕ) : ℤ :=
  (padicTreeUT τPref p bits M).2.1

private lemma computableRat_invSqrtApproxP :
    ComputableRat (fun x : ℕ × ℕ => invSqrtApprox x.1 x.2) := by
  have hD : Computable (fun x : ℕ × ℕ => x.1) := Computable.fst
  have hM : Computable (fun x : ℕ × ℕ => x.2) := Computable.snd
  have hk : Computable (fun x : ℕ × ℕ => Nat.sqrt (4 ^ x.2 / x.1)) :=
    Primrec.nat_sqrt.to_comp.comp
      (Primrec.nat_div.to_comp.comp
        ((padicU_primrec_nat_pow.to_comp).comp (Computable.const 4) hM) hD)
  let numF : ℕ × ℕ → ℤ := fun x =>
    if x.1 = 0 then 1
    else if Nat.sqrt (4 ^ x.2 / x.1) = 0 then 1
    else (Nat.sqrt (4 ^ x.2 / x.1) : ℤ)
  let denF : ℕ × ℕ → ℕ := fun x =>
    if x.1 = 0 then 1
    else if Nat.sqrt (4 ^ x.2 / x.1) = 0 then Nat.sqrt x.1 + 1
    else 2 ^ x.2
  have hnum : Computable numF :=
    padicU_computable_ite (padicU_computable_eq hD (Computable.const 0)) (Computable.const 1)
      (padicU_computable_ite (padicU_computable_eq hk (Computable.const 0)) (Computable.const 1)
        (padicU_primrec_int_ofNat.to_comp.comp hk))
  have hden : Computable denF :=
    padicU_computable_ite (padicU_computable_eq hD (Computable.const 0)) (Computable.const 1)
      (padicU_computable_ite (padicU_computable_eq hk (Computable.const 0))
        (Primrec.succ.to_comp.comp (Primrec.nat_sqrt.to_comp.comp hD))
        ((padicU_primrec_nat_pow.to_comp).comp (Computable.const 2) hM))
  have hr := padicU_computableRat_int_div_nat hnum hden
  have heq : (fun x : ℕ × ℕ => invSqrtApprox x.1 x.2) = fun x => (numF x : ℚ) / (denF x : ℚ) := by
    funext ⟨D, M⟩
    unfold invSqrtApprox numF denF
    dsimp only
    split_ifs <;> simp
  rw [heq]
  exact hr

private lemma computable_padicK0UT :
    Computable (fun x : List ℕ × ℕ × ℕ => padicK0UT x.1 x.2.1 x.2.2) := by
  let In3 := List ℕ × ℕ × ℕ
  have hP : Computable₂ (fun (x : In3) (k : ℕ) => decide (padicK0UTPred x k)) := by
    have hτ : Computable (fun a : In3 × ℕ => a.1.1) := Computable.fst.comp Computable.fst
    have hp : Computable (fun a : In3 × ℕ => a.1.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.fst)
    have hn : Computable (fun a : In3 × ℕ => a.1.2.2) :=
      Computable.snd.comp (Computable.snd.comp Computable.fst)
    have hcond : Computable (fun a : In3 × ℕ => decide (a.1.2.1.Prime ∧ 1 ≤ a.1.2.2)) :=
      (Primrec.and.to_comp.comp (padicU_computable_decide_prime.comp hp)
        (padicU_computable_nat_le (Computable.const 1) hn)).of_eq fun a => by simp
    have hearg : Computable (fun a : In3 × ℕ => (a.1.1, a.1.2.1, a.2)) :=
      hτ.pair (hp.pair Computable.snd)
    have hep := @Computable.comp _ _ _ _ _ _ (fun y : List ℕ × ℕ × ℕ => padicEpochUT y.1 y.2.1 y.2.2) _ computable_padicEpochUT hearg
    have hdeg : Computable (fun a : In3 × ℕ => (padicEpochUT a.1.1 a.1.2.1 a.2).2.1) :=
      (Computable.fst.comp Computable.snd).comp hep
    refine (padicU_computable_ite hcond
      (padicU_computable_eq hdeg ((Primrec.succ.to_comp.comp hn).of_eq fun _ => rfl))
      (padicU_computable_eq Computable.snd (Computable.const 0))).of_eq fun a => ?_
    by_cases h : a.1.2.1.Prime ∧ 1 ≤ a.1.2.2 <;> simp [padicK0UTPred, h]
  exact padicU_computable_nat_find hP padicK0UT_exists

private lemma computable_padicK1UT :
    Computable (fun x : List ℕ × ℕ × ℕ => padicK1UT x.1 x.2.1 x.2.2) := by
  let In3 := List ℕ × ℕ × ℕ
  have hpow : Computable₂ (fun a b : ℕ => a ^ b) := padicU_primrec_nat_pow.to_comp
  have hmul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
  have hτ : Computable (fun x : In3 => x.1) := Computable.fst
  have hp : Computable (fun x : In3 => x.2.1) := Computable.fst.comp Computable.snd
  have hn : Computable (fun x : In3 => x.2.2) := Computable.snd.comp Computable.snd
  have hE : Computable (fun x : In3 => padicExpE (clampTauMono x.1) x.2.2) := by
    unfold padicExpE
    have hbody : Computable₂ (fun (x : In3) (d : ℕ) => d * clampTauMono x.1 d) :=
      hmul.comp Computable.snd (computable_clampTauMonoP.comp (hτ.comp Computable.fst) Computable.snd)
    exact padicU_computable_prod_Icc hbody (Computable.const 2) hn
  have hp4 : Computable (fun x : In3 => x.2.1 ^ 4) := hpow.comp hp (Computable.const 4)
  have hMStar : Computable (fun x : In3 =>
      max (x.2.1 ^ 4) ((Finset.Icc 2 x.2.2).sup
        fun d => x.2.1 ^ 4 * (2 * padicU_UU x.2.1 d * 2 ^ d) ^ clampTauMono x.1 d)) := by
    have hu := padicU_computable_UU.comp (hp.comp Computable.fst) Computable.snd
    have h2d : Computable (fun a : In3 × ℕ => 2 ^ a.2) := hpow.comp (Computable.const 2) Computable.snd
    have htd := computable_clampTauMonoP.comp (hτ.comp Computable.fst) Computable.snd
    have hbody : Computable₂ (fun (x : In3) (d : ℕ) =>
        x.2.1 ^ 4 * (2 * padicU_UU x.2.1 d * 2 ^ d) ^ clampTauMono x.1 d) :=
      hmul.comp (hp4.comp Computable.fst) (hpow.comp (hmul.comp (hmul.comp (Computable.const 2) hu) h2d) htd)
    exact padicU_primrec_nat_max.to_comp.comp hp4 (padicU_computable_sup_Icc hbody (Computable.const 2) hn)
  exact hmul.comp (hpow.comp hp4 hE) (hpow.comp hMStar (hmul.comp hn hE))

private lemma computable_padicCDenUT :
    Computable (fun x : List ℕ × ℕ × ℕ => padicCDenUT x.1 x.2.1 x.2.2) := by
  let In3 := List ℕ × ℕ × ℕ
  have hpow : Computable₂ (fun a b : ℕ => a ^ b) := padicU_primrec_nat_pow.to_comp
  have hmul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
  have hτ : Computable (fun x : In3 => x.1) := Computable.fst
  have hp : Computable (fun x : In3 => x.2.1) := Computable.fst.comp Computable.snd
  have hn : Computable (fun x : In3 => x.2.2) := Computable.snd.comp Computable.snd
  have hearg : Computable (fun x : In3 => (x.1, x.2.1, padicK0UT x.1 x.2.1 x.2.2)) :=
    hτ.pair (hp.pair computable_padicK0UT)
  have hep := @Computable.comp _ _ _ _ _ _ (fun y : List ℕ × ℕ × ℕ => padicEpochUT y.1 y.2.1 y.2.2) _ computable_padicEpochUT hearg
  have hqH : Computable (fun x : In3 => (padicEpochUT x.1 x.2.1 (padicK0UT x.1 x.2.1 x.2.2)).2.2.2.2.1) :=
    (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.snd.comp Computable.snd)))).comp hep
  have hc2arg : Computable (fun x : In3 => (x.2.1, x.2.2, x.2.2 + 1)) :=
    hp.pair (hn.pair ((Primrec.succ.to_comp.comp hn).of_eq fun _ => rfl))
  have hc2_raw := @Computable.comp _ _ _ _ _ _ (fun y : ℕ × ℕ × ℕ => c2PadicInvSqU y.1 y.2.1 y.2.2) _ computable_c2PadicInvSqU hc2arg
  have hc2 : Computable (fun x : In3 => c2PadicInvSqU x.2.1 x.2.2 (x.2.2 + 1)) :=
    hc2_raw.of_eq fun ⟨_, _, _⟩ => rfl
  have hexp : Computable (fun x : In3 => x.2.2 * (2 * x.2.2 + 3)) :=
    hmul.comp hn (Primrec.nat_add.to_comp.comp (hmul.comp (Computable.const 2) hn) (Computable.const 3))
  have hmax := padicU_primrec_nat_max.to_comp.comp hqH computable_padicK1UT
  exact (hmul.comp hc2 (hpow.comp hmax hexp)).of_eq fun ⟨_, _, _⟩ => rfl

theorem computableRat_padicCApproxUniform :
    ComputableRat (fun x : List ℕ × ℕ × ℕ × ℕ => padicCApproxUniform x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let In4 := List ℕ × ℕ × ℕ × ℕ
  have hproj : Computable (fun x : In4 => (x.1, x.2.1, x.2.2.1)) :=
    Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
      (Computable.fst.comp (Computable.snd.comp Computable.snd)))
  let gD : List ℕ × ℕ × ℕ → ℕ := fun y => padicCDenUT y.1 y.2.1 y.2.2
  have hD4 := @Computable.comp _ _ _ _ _ _ gD _ computable_padicCDenUT hproj
  have harg : Computable (fun x : In4 => (gD (x.1, x.2.1, x.2.2.1), x.2.2.2)) :=
    hD4.pair (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hnum := @Computable.comp _ _ _ _ _ _ (fun y : ℕ × ℕ => (invSqrtApprox y.1 y.2).num) _ computableRat_invSqrtApproxP.1 harg
  have hden := @Computable.comp _ _ _ _ _ _ (fun y : ℕ × ℕ => (invSqrtApprox y.1 y.2).den) _ computableRat_invSqrtApproxP.2 harg
  exact ⟨hnum.of_eq fun ⟨_, _, _, _⟩ => rfl, hden.of_eq fun ⟨_, _, _, _⟩ => rfl⟩

theorem computableRat₂_padicCFUniform : ComputableRat₂ padicCFUniform := by
  have hE : Computable (fun x : List ℕ × ℕ => padicExpE (clampTauMono x.1) x.2) := by
    unfold padicExpE
    exact padicU_computable_prod_Icc
      ((Primrec.nat_mul.to_comp).comp Computable.snd
        (computable_clampTauMonoP.comp (Computable.fst.comp Computable.fst) Computable.snd))
      (Computable.const 2) Computable.snd
  have hnum : Computable (fun x : List ℕ × ℕ =>
      ((x.2 * (2 * x.2 + 3) ^ 2 * padicExpE (clampTauMono x.1) x.2 + 2 * x.2 + 5 : ℕ) : ℤ)) :=
    padicU_primrec_int_ofNat.to_comp.comp
      ((Primrec.nat_add.to_comp).comp
        ((Primrec.nat_add.to_comp).comp
          ((Primrec.nat_mul.to_comp).comp
            ((Primrec.nat_mul.to_comp).comp Computable.snd
              ((padicU_primrec_nat_pow.to_comp).comp
                ((Primrec.nat_add.to_comp).comp
                  ((Primrec.nat_mul.to_comp).comp (Computable.const 2) Computable.snd)
                  (Computable.const 3))
                (Computable.const 2)))
            hE)
          ((Primrec.nat_mul.to_comp).comp (Computable.const 2) Computable.snd))
        (Computable.const 5))
  have hr := padicU_computableRat_int_div_nat hnum (Computable.const 2)
  have heq : (fun x : List ℕ × ℕ => padicCFUniform x.1 x.2) =
      fun x => (((x.2 * (2 * x.2 + 3) ^ 2 * padicExpE (clampTauMono x.1) x.2 + 2 * x.2 + 5 : ℕ) : ℤ) : ℚ) / 2 := by
    funext ⟨τPref, n⟩
    unfold padicCFUniform padicCExpRat
    push_cast
    ring
  exact ⟨hr.1.of_eq fun x => congrArg Rat.num (congrFun heq.symm x),
         hr.2.of_eq fun x => congrArg Rat.den (congrFun heq.symm x)⟩

theorem computable_padicBFUniform :
    Computable (fun x : List ℕ × ℕ × List Bool × ℕ => padicBFUniform x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let Out := List ℕ × ℕ × List Bool
  have hinit : Computable (fun a : Out => padicTreeInitUT a.2.1) := by
    have hp : Computable (fun a : Out => a.2.1) := Computable.fst.comp Computable.snd
    have he0 := computable_padicE1U.comp hp
    have hq0 := (padicU_primrec_nat_pow.to_comp).comp hp he0
    have hu2 := padicU_computable_UU.comp hp (Computable.const 2)
    have harg0 : Computable (fun a : Out => (2, padicU_UU a.2.1 2, a.2.1 ^ padicE1U a.2.1, (0 : ℤ))) :=
      (Computable.const 2).pair (hu2.pair (hq0.pair (Computable.const (0 : ℤ))))
    have hH0_raw := @Computable.comp _ _ _ _ _ _ (fun x : ℕ × ℕ × ℕ × ℤ => polyHeight (padicTranslatePolyComp x.1 x.2.1 x.2.2.1 x.2.2.2)) _ padicU_computable_polyHeight harg0
    have hH0 : Computable (fun a : Out => polyHeight (padicTranslatePolyComp 2 (padicU_UU a.2.1 2) (a.2.1 ^ padicE1U a.2.1) 0)) :=
      hH0_raw.of_eq fun ⟨_, _, _⟩ => rfl
    exact (he0.pair ((Computable.const (0 : ℤ)).pair hH0)).of_eq fun ⟨_, _, _⟩ => rfl
  have hτ : Computable (fun x : PTreeStepInU => x.1.1) := Computable.fst.comp Computable.fst
  have hp : Computable (fun x : PTreeStepInU => x.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hbits : Computable (fun x : PTreeStepInU => x.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hk : Computable (fun x : PTreeStepInU => x.2.1) := Computable.fst.comp Computable.snd
  have hePrev : Computable (fun x : PTreeStepInU => x.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have haPrev : Computable (fun x : PTreeStepInU => x.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hHPrev : Computable (fun x : PTreeStepInU => x.2.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hdkarg : Computable (fun x : PTreeStepInU => (x.1.1, x.1.2.1, x.2.1)) := hτ.pair (hp.pair hk)
  have hdk_raw := @Computable.comp _ _ _ _ _ _ (fun y : List ℕ × ℕ × ℕ => padicEpochUT y.1 y.2.1 y.2.2) _ computable_padicEpochUT hdkarg
  have hdk : Computable (fun x : PTreeStepInU => (padicEpochUT x.1.1 x.1.2.1 x.2.1).2.1) :=
    ((Computable.fst.comp Computable.snd).comp hdk_raw).of_eq fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ => rfl
  have hdk1arg : Computable (fun x : PTreeStepInU => (x.1.1, x.1.2.1, x.2.1 + 1)) :=
    hτ.pair (hp.pair ((Primrec.succ.to_comp.comp hk).of_eq fun _ => rfl))
  have hdk1_raw := @Computable.comp _ _ _ _ _ _ (fun y : List ℕ × ℕ × ℕ => padicEpochUT y.1 y.2.1 y.2.2) _ computable_padicEpochUT hdk1arg
  have hdk1 : Computable (fun x : PTreeStepInU => (padicEpochUT x.1.1 x.1.2.1 (x.2.1 + 1)).2.1) :=
    ((Computable.fst.comp Computable.snd).comp hdk1_raw).of_eq fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ => rfl
  have hτd := computable_clampTauMonoP.comp hτ hdk
  have he1 : Computable pStepE1UT :=
    ((padicU_primrec_nat_clog.to_comp).comp hp
      ((Primrec.nat_mul.to_comp).comp
        ((padicU_primrec_nat_pow.to_comp).comp hp (Computable.const 3))
        ((padicU_primrec_nat_pow.to_comp).comp hHPrev hτd))).of_eq fun _ => rfl
  have hb : Computable (fun x : PTreeStepInU => if x.1.2.2.getD x.2.1 false then (1 : ℤ) else 0) :=
    Computable.cond (primrec₂_list_getD_bool.to_comp.comp hbits hk)
      (Computable.const (1 : ℤ)) (Computable.const (0 : ℤ))
    |>.of_eq fun x => by cases x.1.2.2.getD x.2.1 false <;> rfl
  have hkU := padicU_computable_KU.comp hp hdk
  have hvU := padicU_computable_VU.comp hp hdk
  have hapArg : Computable (fun x : PTreeStepInU =>
      (x.1.2.1, (padicEpochUT x.1.1 x.1.2.1 x.2.1).2.1,
       padicU_KU x.1.2.1 (padicEpochUT x.1.1 x.1.2.1 x.2.1).2.1,
       padicU_VU x.1.2.1 (padicEpochUT x.1.1 x.1.2.1 x.2.1).2.1, pStepE1UT x)) :=
    hp.pair (hdk.pair (hkU.pair (hvU.pair he1)))
  have hapRaw := @Computable.comp _ _ _ _ _ _ (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => padicBinomApprox x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) _ padicU_computable_binomApprox hapArg
  have happrox : Computable (fun x : PTreeStepInU =>
      padicBinomApprox x.1.2.1 (padicEpochUT x.1.1 x.1.2.1 x.2.1).2.1
        (padicU_KU x.1.2.1 (padicEpochUT x.1.1 x.1.2.1 x.2.1).2.1)
        (padicU_VU x.1.2.1 (padicEpochUT x.1.1 x.1.2.1 x.2.1).2.1) (pStepE1UT x)) :=
    hapRaw.of_eq fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ => rfl
  have hterm1 := (padicU_primrec_int_mul.to_comp).comp
    (padicU_primrec_int_ofNat.to_comp.comp ((padicU_primrec_nat_pow.to_comp).comp hp hePrev))
    happrox
  have hterm2 := (padicU_primrec_int_mul.to_comp).comp
    ((padicU_primrec_int_add.to_comp).comp (Computable.const (1 : ℤ)) hb)
    (padicU_primrec_int_ofNat.to_comp.comp
      ((padicU_primrec_nat_pow.to_comp).comp hp
        ((Primrec.nat_sub.to_comp).comp he1 (Computable.const 2))))
  have hraw := (padicU_primrec_int_add.to_comp).comp
    ((padicU_primrec_int_add.to_comp).comp haPrev hterm1) hterm2
  have hq1 := (padicU_primrec_nat_pow.to_comp).comp hp he1
  have ha1 : Computable pStepA1UT :=
    ((padicU_primrec_int_emod_nat.to_comp).comp hraw hq1).of_eq fun _ => rfl
  have hargH : Computable (fun x : PTreeStepInU =>
      ((padicEpochUT x.1.1 x.1.2.1 (x.2.1 + 1)).2.1,
        padicU_UU x.1.2.1 (padicEpochUT x.1.1 x.1.2.1 (x.2.1 + 1)).2.1,
        x.1.2.1 ^ pStepE1UT x, pStepA1UT x)) :=
    hdk1.pair ((padicU_computable_UU.comp hp hdk1).pair (hq1.pair ha1))
  have hH1Raw := @Computable.comp _ _ _ _ _ _ (fun x : ℕ × ℕ × ℕ × ℤ => polyHeight (padicTranslatePolyComp x.1 x.2.1 x.2.2.1 x.2.2.2)) _ padicU_computable_polyHeight hargH
  have hH1 : Computable pStepH1UT := hH1Raw.of_eq fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ => rfl
  let gStep : PTreeStepInU → PTreeTupleU := fun x => (pStepE1UT x, pStepA1UT x, pStepH1UT x)
  have hgStep : Computable gStep := he1.pair (ha1.pair hH1)
  have hsarg : Computable (fun x : (Out × ℕ) × (ℕ × PTreeTupleU) => (x.1.1, x.2)) :=
    (Computable.fst.comp Computable.fst).pair Computable.snd
  have hstep_raw := @Computable.comp _ _ _ _ _ _ gStep _ hgStep hsarg
  have hstep : Computable (fun x : (Out × ℕ) × (ℕ × PTreeTupleU) => gStep (x.1.1, x.2)) :=
    hstep_raw.of_eq fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  have hinit2_raw := @Computable.comp _ _ _ _ _ _ (fun a : Out => padicTreeInitUT a.2.1) (fun a : Out × ℕ => a.1) hinit Computable.fst
  have hinit2 : Computable (fun a : Out × ℕ => padicTreeInitUT a.1.2.1) :=
    hinit2_raw.of_eq fun ⟨⟨_, _, _⟩, _⟩ => rfl
  have hrec := @Computable.nat_rec (Out × ℕ) PTreeTupleU _ _
    (fun x => x.2) (fun a => padicTreeInitUT a.1.2.1) (fun a ih => gStep (a.1, ih))
    Computable.snd hinit2 hstep
  have hf : Computable (fun x : Out × ℕ => padicTreeUT x.1.1 x.1.2.1 x.1.2.2 x.2) :=
    hrec.of_eq fun ⟨⟨τPref, p, bits⟩, k⟩ => by
      induction k with
      | zero => rfl
      | succ k ih => exact congrArg (fun prev => gStep ((τPref, p, bits), (k, prev))) ih
  let In4 := List ℕ × ℕ × List Bool × ℕ
  have hre : Computable (fun x : In4 => ((x.1, x.2.1, x.2.2.1), x.2.2.2)) :=
    (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
      (Computable.fst.comp (Computable.snd.comp Computable.snd)))).pair
      (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have h4 := @Computable.comp _ _ _ _ _ _ (fun x : Out × ℕ => padicTreeUT x.1.1 x.1.2.1 x.1.2.2 x.2) (fun x : In4 => ((x.1, x.2.1, x.2.2.1), x.2.2.2)) hf hre
  exact ((Computable.fst.comp Computable.snd).comp h4).of_eq fun ⟨_, _, _, _⟩ => rfl

/-! ### Specification Lemmas at Finite Prefixes -/

lemma padicCApproxUniform_spec (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    let q := padicCApproxUniform (List.ofFn (fun i : Fin (n + 1) => τ i)) p n M
    (0 : ℚ) < q ∧ (q : ℝ) ≤ exactPadicc τ p n ∧
      |exactPadicc τ p n - (q : ℝ)| < (2 : ℝ)⁻¹ ^ M := by
  haveI : Fact p.Prime := ⟨hp⟩
  let τPref := List.ofFn (fun i : Fin (n + 1) => τ i)
  let τ₁ := clampTauMono τPref
  let τ₂ := padicTauTilde τ
  have hτ₁ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ₁ d := clampTauMono_ge τPref
  have hτ₂ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ₂ d := fun d hd => padicTauTilde_ge_four_sq τ hτ hd
  have hagree : ∀ d, 2 ≤ d → d ≤ n → τ₁ d = τ₂ d := fun d _ hdn =>
    clampTauMono_eq_of_lt hτ (by omega)
  have hK0 := padicK0_congr_tau hτ₁ hτ₂ p hn hagree
  have hK1 := padicK1_congr_tau p hagree
  have hD_eq : padicCDenUT τPref p n = padicCDen τ₂ hτ₂ p n hn := by
    unfold padicCDenUT padicCDen
    rw [c2PadicInvSqU_eq hp n (n + 1), padicK0UT_eq τPref p hn, padicEpochUT_eq,
      padicEpochToTupleU, padicK1UT_eq τPref p n]
    change c2PadicInvSq p n (n + 1) *
      (max (padicEpoch τ₁ p (padicK0 τ₁ hτ₁ p n hn)).qHigh (padicK1 τ₁ p n)) ^ (n * (2 * n + 3)) = _
    rw [hK0.2, hK1]
    rfl
  have hD_pos : 1 ≤ padicCDen τ₂ hτ₂ p n hn := padicCDen_pos τ₂ hτ₂ p hn
  have hc_eq : exactPadicc τ p n = (Real.sqrt (padicCDen τ₂ hτ₂ p n hn : ℝ))⁻¹ := by
    rw [← padicCConst_eq_exactPadicc τ hτ p hn, padicCConst_eq_inv_sqrt τ₂ hτ₂ p hn]
  dsimp only [padicCApproxUniform]
  change (0 : ℚ) < invSqrtApprox (padicCDenUT τPref p n) M ∧ _
  rw [hD_eq, hc_eq]
  exact ⟨invSqrtApprox_pos hD_pos M, invSqrtApprox_le hD_pos M, invSqrtApprox_abs_sub_lt hD_pos M⟩

lemma padicCFUniform_eq (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (n : ℕ) :
    padicCFUniform (List.ofFn (fun i : Fin (n + 1) => τ i)) n = exactPadicC τ n := by
  unfold padicCFUniform padicCExpRat exactPadicC exactExpE padicExpE tauTilde
  have hE : ∏ d ∈ Finset.Icc 2 n, d * clampTauMono (List.ofFn (fun i : Fin (n + 1) => τ i)) d =
      ∏ d ∈ Finset.Icc 2 n, d * (Finset.Icc 2 d).sup τ :=
    Finset.prod_congr rfl fun d hd => by
      rw [clampTauMono_eq_of_lt hτ (by have := (Finset.mem_Icc.mp hd).2; omega)]
  rw [hE]

lemma padicBFUniform_eq (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) (M : ℕ) :
    padicBFUniform (List.ofFn (fun i : Fin (M + 2) => τ i)) p
      (List.ofFn (fun i : Fin M => ε i)) M =
    padicA (padicTauTilde τ) p ε M := by
  unfold padicBFUniform
  rw [padicTreeUT_eq]
  change padicAPrefix (clampTauMono (List.ofFn (fun i : Fin (M + 2) => τ i))) p
    (List.ofFn (fun i : Fin M => ε i)) M = padicA (padicTauTilde τ) p ε M
  erw [padicAPrefix_eq]
  unfold padicA
  rw [padicTree_congr_tau p ε (τ₂ := padicTauTilde τ) fun d _ hd => clampTauMono_eq_of_lt hτ hd]

end EffectiveMahlerTNumbers
