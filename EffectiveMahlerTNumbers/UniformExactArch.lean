import EffectiveMahlerTNumbers.ComputabilityArch
import EffectiveMahlerTNumbers.UniformHelpers

/-!
# Uniform-in-`τ` Computability and Exact Constant Matching (Archimedean)

Establishes:
1. Equality between `archc (archTauMono τ) _ n` and the exact manuscript constant `exactArchc τ n`
   (equation (5.6)), and the exact representation `archc τ hτ n = (Real.sqrt (archCDen τ hτ n))⁻¹`.
2. Sharp finite-prefix dependence in `τ` for `archEnv`, `archK0`, `archK1`, `archCRat`, and
   `archTreeData` (`n + 1` entries for `c_n` and `C_n`; `M + 2` entries for `r_M`).
3. Single fixed total Mathlib Turing-computable functionals `archCApproxUniform`, `archCFUniform`,
   and `archRFUniform` quantified uniformly over `τ`, `ε`, `n`, and `M`.
-/

namespace EffectiveMahlerTNumbers

/-! ### Exact Constant Identification and Inverse-Square-Root Representation -/

lemma archEnv_eq_exactArchEnv (τ : ℕ → ℕ) (hτ2 : 1 ≤ τ 2) (k : ℕ) :
    (archEnv τ k).epoch = (exactArchEnv τ k).epoch ∧
    (archEnv τ k).deg = (exactArchEnv τ k).deg ∧
    (archEnv τ k).qLow = (exactArchEnv τ k).qLow ∧
    (archEnv τ k).qHigh = (exactArchEnv τ k).qHigh ∧
    (archEnv τ k).hLow = (exactArchEnv τ k).hLow ∧
    (archEnv τ k).hHigh = (exactArchEnv τ k).hHigh := by
  induction k with
  | zero =>
    simp [archEnv, archEnvInit, exactArchEnv, archE1_eq_exactArchE1]
    rfl
  | succ k ih =>
    rcases ih with ⟨hep, hdg, hqL, hqH, hhL, hhH⟩
    have hep2 : 2 ≤ (archEnv τ k).epoch := (archEnv_deg_bounds τ k).2.trans' (archEnv_deg_bounds τ k).1
    have hT : archT τ ((archEnv τ k).epoch + 1) = exactArchT τ ((exactArchEnv τ k).epoch + 1) := by
      rw [← hep]
      exact archT_eq_exactArchT hτ2 (by omega)
    simp only [archEnv, archEnvStep, exactArchEnv, exactArchEnvStep]
    rw [hT, hep, hdg, hhL, hhH]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma archK0_eq_exactArchK0 (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) {n : ℕ} (hn : 1 ≤ n) :
    archK0 τ hτ n = exactArchK0 τ n := by
  have hτ2 : 1 ≤ τ 2 := by have := hτ 2 le_rfl; omega
  have hne : { k : ℕ | (exactArchEnv τ k).deg = n + 1 }.Nonempty := by
    refine ⟨archK0 τ hτ n, ?_⟩
    show (exactArchEnv τ (archK0 τ hτ n)).deg = n + 1
    rw [← (archEnv_eq_exactArchEnv τ hτ2 _).2.1]
    exact archK0_deg hτ hn
  unfold exactArchK0
  apply le_antisymm
  · unfold archK0
    rw [dif_pos hn]
    have hmem : (exactArchEnv τ _).deg = n + 1 := Nat.sInf_mem hne
    exact Nat.find_min' _ ⟨Nat.zero_le _, by rwa [(archEnv_eq_exactArchEnv τ hτ2 _).2.1]⟩
  · exact Nat.sInf_le (by
      show (exactArchEnv τ (archK0 τ hτ n)).deg = n + 1
      rw [← (archEnv_eq_exactArchEnv τ hτ2 _).2.1]
      exact archK0_deg hτ hn)

lemma archc_eq_exactArchc (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) {n : ℕ} (hn : 1 ≤ n) :
    let τ' := archTauMono τ
    have hτ' : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ' d := fun d hd =>
      le_trans (hτ d hd) (Finset.le_sup (f := τ) (Finset.mem_Icc.mpr ⟨hd, le_rfl⟩))
    archc τ' hτ' n = exactArchc τ n := by
  intro τ' hτ'
  have hτ'2 : 1 ≤ τ' 2 := by have := hτ' 2 le_rfl; omega
  unfold archc exactArchc
  have htau : τ' = tauTilde τ := rfl
  have hE : archE τ' n = exactExpE τ n := rfl
  have hM : archMStar τ' n =
      max 64 ((Finset.Icc 2 n).sup fun d => 64 * (2 * exactArchM d * 4 ^ d) ^ (τ' d)) := rfl
  have hK1 : archK1 τ' n =
      64 ^ (exactExpE τ n) *
        (max 64 ((Finset.Icc 2 n).sup fun d => 64 * (2 * exactArchM d * 4 ^ d) ^ (τ' d))) ^
          (n * exactExpE τ n) := rfl
  have hc2 : c2Arch n (n + 1) = exactC2Arch n (n + 1) := rfl
  have hK0 : archK0 τ' hτ' n = exactArchK0 τ' n := archK0_eq_exactArchK0 τ' hτ' hn
  have hqH : (archEnv τ' (archK0 τ' hτ' n)).qHigh = (exactArchEnv τ' (exactArchK0 τ' n)).qHigh := by
    rw [hK0]
    exact (archEnv_eq_exactArchEnv τ' hτ'2 _).2.2.2.1
  dsimp only
  rw [← htau, hqH, ← hK1, hc2]

/-- Exact positive integer `D_n` such that `archc τ hτ n = (Real.sqrt D_n)⁻¹`. -/
def archCDen (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (n : ℕ) : ℕ :=
  4 * c2ArchInvSq n (n + 1) * (max (archEnv τ (archK0 τ hτ n)).qHigh (archK1 τ n)) ^ (n * (2 * n + 3))

private lemma archEnv_qHigh_pos (τ : ℕ → ℕ) (k : ℕ) : 1 ≤ (archEnv τ k).qHigh := by
  have hboth : 1 ≤ (archEnv τ k).qHigh ∧ 1 ≤ (archEnv τ k).hHigh := by
    induction k with
    | zero =>
      simp only [archEnv, archEnvInit]
      have hm := archM_ge_two 2
      have hq : 1 ≤ 2 ^ archE1 := Nat.one_le_pow _ _ (by norm_num)
      exact ⟨Nat.one_le_pow _ _ (by norm_num), Nat.succ_le_of_lt (by positivity)⟩
    | succ k ih =>
      simp only [archEnv, archEnvStep]
      have hm := archM_ge_two (if (archEnv τ k).deg < (archEnv τ k).epoch then (archEnv τ k).deg + 1 else 2)
      have h1 : 0 < (archEnv τ k).hHigh := ih.2
      exact ⟨Nat.succ_le_of_lt (by positivity), Nat.succ_le_of_lt (by positivity)⟩
  exact hboth.1

lemma archCDen_pos (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ archCDen τ hτ n := by
  unfold archCDen
  have hc2 : 0 < c2ArchInvSq n (n + 1) := c2ArchInvSq_pos hn (n + 1)
  have hK1 : 0 < archK1 τ n := archK1_pos hτ n
  have hmax : 0 < max (archEnv τ (archK0 τ hτ n)).qHigh (archK1 τ n) := lt_of_lt_of_le hK1 (le_max_right _ _)
  exact Nat.succ_le_of_lt (by positivity)

lemma archc_eq_inv_sqrt (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) {n : ℕ} (hn : 1 ≤ n) :
    archc τ hτ n = (Real.sqrt (archCDen τ hτ n : ℝ))⁻¹ := by
  have hc2_pos : 0 < c2Arch n (n + 1) := c2Arch_pos n (n + 1) hn
  have hqH_pos : (0 : ℝ) < ((archEnv τ (archK0 τ hτ n)).qHigh : ℝ) :=
    by exact_mod_cast archEnv_qHigh_pos τ _
  have hK1_pos : (0 : ℝ) < (archK1 τ n : ℝ) := by exact_mod_cast archK1_pos hτ n
  have hD_pos : (0 : ℝ) < (archCDen τ hτ n : ℝ) := by exact_mod_cast archCDen_pos τ hτ hn
  have he_nonneg : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 3 / 2) := by positivity
  have hmin : min (((archEnv τ (archK0 τ hτ n)).qHigh : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))))
      ((archK1 τ n : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2)))) =
      ((max (archEnv τ (archK0 τ hτ n)).qHigh (archK1 τ n) : ℕ) : ℝ) ^
        (-((n : ℝ) * ((n : ℝ) + 3 / 2))) := by
    push_cast
    rcases le_total ((archEnv τ (archK0 τ hτ n)).qHigh : ℝ) (archK1 τ n : ℝ) with h | h
    · rw [max_eq_right h, min_eq_right (Real.rpow_le_rpow_of_nonpos hqH_pos h (by linarith))]
    · rw [max_eq_left h, min_eq_left (Real.rpow_le_rpow_of_nonpos hK1_pos h (by linarith))]
  have hmax_pos : (0 : ℝ) < ((max (archEnv τ (archK0 τ hτ n)).qHigh (archK1 τ n) : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (archK1_pos hτ n) (le_max_right _ _)
  have hc_pos : 0 < archc τ hτ n := by
    unfold archc; rw [hmin]; exact mul_pos (by positivity) (Real.rpow_pos_of_pos hmax_pos _)
  apply inv_injective
  rw [inv_inv]
  have hsq : ((archc τ hτ n)⁻¹) ^ 2 = (archCDen τ hτ n : ℝ) := by
    unfold archc archCDen
    rw [hmin, mul_inv, mul_inv, mul_pow, mul_pow, c2Arch_inv_sq_eq hn (n + 1),
      Real.rpow_neg (by positivity), inv_inv, ← Real.rpow_natCast (_ ^ _),
      ← Real.rpow_mul (by positivity)]
    have hexp : (n : ℝ) * ((n : ℝ) + 3 / 2) * (2 : ℕ) = ((n * (2 * n + 3) : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_natCast]
    push_cast
    ring
  rw [← Real.sqrt_sq (inv_nonneg.mpr hc_pos.le), hsq]

/-! ### Finite-Prefix Dependence in `τ` -/

lemma archEnv_epoch_le (τ : ℕ → ℕ) (k : ℕ) : (archEnv τ k).epoch ≤ k + 2 := by
  induction k with
  | zero => simp [archEnv, archEnvInit]
  | succ k ih =>
    simp only [archEnv, archEnvStep]
    split_ifs <;> omega

lemma archEnv_congr_lt {τ₁ τ₂ : ℕ → ℕ} {B : ℕ} (hB : 2 ≤ B)
    (h : ∀ d, 2 ≤ d → d ≤ B → τ₁ d = τ₂ d) {k : ℕ}
    (hk : ∀ j < k, (archEnv τ₁ j).deg ≤ B) :
    archEnv τ₁ k = archEnv τ₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev : archEnv τ₁ k = archEnv τ₂ k := ih fun j hj => hk j (Nat.lt_succ_of_lt hj)
    have hdeg_lo : 2 ≤ (archEnv τ₁ k).deg := (archEnv_deg_bounds τ₁ k).1
    have hdeg_hi : (archEnv τ₁ k).deg ≤ B := hk k (Nat.lt_succ_self k)
    have hT : archT τ₁ ((archEnv τ₁ k).epoch + 1) = archT τ₂ ((archEnv τ₁ k).epoch + 1) := by
      unfold archT
      rw [h 2 le_rfl hB]
    simp only [archEnv, ← hprev, archEnvStep, hT, h _ hdeg_lo hdeg_hi]

lemma archEnv_deg_le_of_lt_K0 (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    {n j : ℕ} (hn : 1 ≤ n) (hj : j < archK0 τ hτ n) :
    (archEnv τ j).deg ≤ n := by
  have hne : ∀ m < archK0 τ hτ n, (archEnv τ m).deg ≠ n + 1 := by
    intro m hm hdeg
    unfold archK0 at hm
    rw [dif_pos hn] at hm
    exact Nat.find_min (lemma_4_2_i hτ (show 2 ≤ n + 1 by omega) 0) hm ⟨Nat.zero_le m, hdeg⟩
  induction j with
  | zero =>
    have h0 := hne 0 hj
    change 2 ≤ n
    change 2 ≠ n + 1 at h0
    omega
  | succ j ih =>
    have hprev := ih (Nat.lt_of_succ_lt hj)
    have hcur := hne (j + 1) hj
    simp only [archEnv, archEnvStep] at hcur ⊢
    split_ifs at hcur ⊢ <;> omega

lemma archK0_congr_tau {τ₁ τ₂ : ℕ → ℕ} (hτ₁ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ₁ d)
    (hτ₂ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ₂ d) {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ d, 2 ≤ d → d ≤ n → τ₁ d = τ₂ d) :
    archK0 τ₁ hτ₁ n = archK0 τ₂ hτ₂ n ∧
    archEnv τ₁ (archK0 τ₁ hτ₁ n) = archEnv τ₂ (archK0 τ₂ hτ₂ n) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hk1 : archK0 τ₁ hτ₁ 1 = 0 := by
      unfold archK0
      rw [dif_pos le_rfl]
      exact Nat.eq_zero_of_le_zero (Nat.find_min' _ ⟨le_rfl, rfl⟩)
    have hk2 : archK0 τ₂ hτ₂ 1 = 0 := by
      unfold archK0
      rw [dif_pos le_rfl]
      exact Nat.eq_zero_of_le_zero (Nat.find_min' _ ⟨le_rfl, rfl⟩)
    rw [hk1, hk2]
    exact ⟨rfl, rfl⟩
  · have hn2 : 2 ≤ n := by omega
    have henv : ∀ m ≤ archK0 τ₁ hτ₁ n, archEnv τ₁ m = archEnv τ₂ m := fun m hm =>
      archEnv_congr_lt hn2 h fun j hj => archEnv_deg_le_of_lt_K0 τ₁ hτ₁ hn (lt_of_lt_of_le hj hm)
    have hk_eq : archK0 τ₁ hτ₁ n = archK0 τ₂ hτ₂ n := by
      unfold archK0
      rw [dif_pos hn, dif_pos hn]
      apply le_antisymm
      · have hdeg1 : (archEnv τ₂ (archK0 τ₁ hτ₁ n)).deg = n + 1 := by
          rw [← henv _ le_rfl]; exact archK0_deg hτ₁ hn
        have hle : Nat.find (lemma_4_2_i hτ₂ (show 2 ≤ n + 1 by omega) 0) ≤ archK0 τ₁ hτ₁ n :=
          Nat.find_min' (lemma_4_2_i hτ₂ (show 2 ≤ n + 1 by omega) 0) ⟨Nat.zero_le _, hdeg1⟩
        exact Nat.find_min' _ ⟨Nat.zero_le _, by
          rw [henv _ hle]
          exact (Nat.find_spec (lemma_4_2_i hτ₂ (show 2 ≤ n + 1 by omega) 0)).2⟩
      · have hdeg1 : (archEnv τ₂ (archK0 τ₁ hτ₁ n)).deg = n + 1 := by
          rw [← henv _ le_rfl]; exact archK0_deg hτ₁ hn
        have : archK0 τ₁ hτ₁ n = Nat.find (lemma_4_2_i hτ₁ (show 2 ≤ n + 1 by omega) 0) := by
          unfold archK0; rw [dif_pos hn]
        rw [← this]
        exact Nat.find_min' _ ⟨Nat.zero_le _, hdeg1⟩
    refine ⟨hk_eq, ?_⟩
    rw [← hk_eq]
    exact henv _ le_rfl

lemma archK1_congr_tau {τ₁ τ₂ : ℕ → ℕ} {n : ℕ} (h : ∀ d, 2 ≤ d → d ≤ n → τ₁ d = τ₂ d) :
    archK1 τ₁ n = archK1 τ₂ n := by
  have hE : archE τ₁ n = archE τ₂ n :=
    Finset.prod_congr rfl fun d hd => by
      have := Finset.mem_Icc.mp hd
      rw [h d this.1 this.2]
  have hM : archMStar τ₁ n = archMStar τ₂ n := by
    unfold archMStar
    congr 1
    exact Finset.sup_congr rfl fun d hd => by
      have := Finset.mem_Icc.mp hd
      rw [h d this.1 this.2]
  unfold archK1
  rw [hE, hM]

lemma archTreeData_congr_tau {τ₁ τ₂ : ℕ → ℕ} (ε : ℕ → Bool) {k : ℕ}
    (h : ∀ d, 2 ≤ d → d < k + 2 → τ₁ d = τ₂ d) :
    archTreeData τ₁ ε k = archTreeData τ₂ ε k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev := ih fun d hd1 hd2 => h d hd1 (by omega)
    have hB : 2 ≤ k + 2 := by omega
    have hle : ∀ d, 2 ≤ d → d ≤ k + 2 → τ₁ d = τ₂ d := fun d hd1 hd2 => h d hd1 (by omega)
    have henv_k : archEnv τ₁ k = archEnv τ₂ k :=
      archEnv_congr_lt hB hle fun j hj =>
        le_trans (archEnv_deg_bounds τ₁ j).2 (le_trans (archEnv_epoch_le τ₁ j) (by omega))
    have henv_k1 : archEnv τ₁ (k + 1) = archEnv τ₂ (k + 1) :=
      archEnv_congr_lt hB hle fun j hj =>
        le_trans (archEnv_deg_bounds τ₁ j).2 (le_trans (archEnv_epoch_le τ₁ j) (by omega))
    have hdeg_k : 2 ≤ (archEnv τ₁ k).deg ∧ (archEnv τ₁ k).deg ≤ k + 2 :=
      ⟨(archEnv_deg_bounds τ₁ k).1,
        le_trans (archEnv_deg_bounds τ₁ k).2 (archEnv_epoch_le τ₁ k)⟩
    simp only [archTreeData, hprev, henv_k, henv_k1]
    rw [← henv_k, h _ hdeg_k.1 (by omega)]

/-! ### Uniform-in-`τ` Total Prefix Functionals and Computability -/

/-- Uniform rational approximant to `exactArchc τ n` within `2^{-M}`, satisfying `0 < q ≤ exactArchc τ n`. -/
def archCApproxUniform (τPref : List ℕ) (n M : ℕ) : ℚ :=
  invSqrtApprox (archCDen (clampTauMono τPref) (clampTauMono_ge τPref) n) M

/-- Uniform exact evaluator for `exactArchC τ n` (equation (5.5)). -/
def archCFUniform (τPref : List ℕ) (n : ℕ) : ℚ :=
  archCRat (clampTauMono τPref) n

/-- Uniform finite-prefix rational approximant to `Φ ε` within `2^{-M}`. -/
def archRFUniform (τPref : List ℕ) (bits : List Bool) (M : ℕ) : ℚ :=
  archRatApproxPrefix (clampTauMono τPref) bits M

lemma computable_clampTauMono : Computable₂ clampTauMono := by
  unfold clampTauMono
  have hf : Computable₂ (fun (x : List ℕ × ℕ) (d : ℕ) => clampTau x.1 d) :=
    primrec₂_clampTau.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd
  exact archU_computable_finset_Icc_sup hf (Computable.snd : Computable (fun x : List ℕ × ℕ => x.2))

private lemma computableRat₂_invSqrtApprox : ComputableRat₂ invSqrtApprox := by
  rw [ComputableRat₂]
  have hcomp : ComputableRat (fun x : ℕ × ℕ => invSqrtApprox x.1 x.2) := by
    rw [archU_computableRat_iff]
    let fPair : ℕ × ℕ → ℤ × ℕ := fun x =>
      if x.1 = 0 then ((1 : ℤ), (1 : ℕ))
      else
        let k := Nat.sqrt (4 ^ x.2 / x.1)
        if k = 0 then archU_ratNorm 1 (Nat.sqrt x.1 + 1)
        else archU_ratNorm (k : ℤ) (2 ^ x.2)
    have hD : Computable (fun x : ℕ × ℕ => x.1) := Computable.fst
    have hM : Computable (fun x : ℕ × ℕ => x.2) := Computable.snd
    have hk : Computable (fun x : ℕ × ℕ => Nat.sqrt (4 ^ x.2 / x.1)) :=
      Primrec.nat_sqrt.to_comp.comp
        (Primrec.nat_div.to_comp.comp
          (archU_primrec₂_nat_pow.to_comp.comp (Computable.const 4) hM) hD)
    have hinner : Computable (fun x : ℕ × ℕ =>
        if Nat.sqrt (4 ^ x.2 / x.1) = 0 then archU_ratNorm 1 (Nat.sqrt x.1 + 1)
        else archU_ratNorm (Nat.sqrt (4 ^ x.2 / x.1) : ℤ) (2 ^ x.2)) :=
      archU_computable_ite
        (Primrec.eq.decide.to_comp.comp hk (Computable.const 0))
        (archU_primrec₂_ratNorm.to_comp.comp (Computable.const 1)
          (Primrec.succ.to_comp.comp (Primrec.nat_sqrt.to_comp.comp hD)))
        (archU_primrec₂_ratNorm.to_comp.comp
          (archU_primrec_int_ofNat.to_comp.comp hk)
          (archU_primrec₂_nat_pow.to_comp.comp (Computable.const 2) hM))
    have hf : Computable fPair :=
      archU_computable_ite (Primrec.eq.decide.to_comp.comp hD (Computable.const 0))
        (Computable.const ((1 : ℤ), (1 : ℕ))) hinner
    refine hf.of_eq fun x => ?_
    unfold invSqrtApprox fPair
    by_cases h0 : x.1 = 0
    · simp [h0]; rfl
    · simp only [h0, ↓reduceIte]
      split_ifs with hk0
      · simpa using archU_ratNorm_eq 1 (Nat.sqrt x.1 + 1)
      · simpa using archU_ratNorm_eq (Nat.sqrt (4 ^ x.2 / x.1) : ℤ) (2 ^ x.2)
  exact hcomp

private abbrev ArchEnvTupleU := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)

private def archEnvToTupleU (s : ArchEnvState) : ArchEnvTupleU :=
  (((s.epoch, s.deg), (s.qLow, s.qHigh)), (s.hLow, s.hHigh))

private def archEnvTupleStepU (τPref : List ℕ) (t : ArchEnvTupleU) : ArchEnvTupleU :=
  let ep := t.1.1.1
  let dg := t.1.1.2
  let hL := t.2.1
  let hH := t.2.2
  let τ := clampTauMono τPref
  let nextEpoch :=
    if dg < ep then ep
    else if archT τ (ep + 1) ≤ hL then ep + 1
    else ep
  let nextDeg := if dg < ep then dg + 1 else 2
  let nextQLow := 32 * hL ^ τ dg
  let nextQHigh := 64 * hH ^ τ dg
  (((nextEpoch, nextDeg), (nextQLow, nextQHigh)),
   (archM nextDeg * nextQLow ^ nextDeg, 2 * archM nextDeg * (4 * nextQHigh) ^ nextDeg))

private lemma computable_archEnvStepU :
    Computable (fun x : List ℕ × ArchEnvTupleU => archEnvTupleStepU x.1 x.2) := by
  let In := List ℕ × ArchEnvTupleU
  have hpow : Computable₂ (fun a b : ℕ => a ^ b) := archU_primrec₂_nat_pow.to_comp
  have hmul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
  have hτ : Computable (fun x : In => x.1) := Computable.fst
  have ht : Computable (fun x : In => x.2) := Computable.snd
  have hep : Computable (fun x : In => x.2.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp (Computable.fst.comp ht))
  have hdg : Computable (fun x : In => x.2.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp (Computable.fst.comp ht))
  have hhL : Computable (fun x : In => x.2.2.1) := Computable.fst.comp (Computable.snd.comp ht)
  have hhH : Computable (fun x : In => x.2.2.2) := Computable.snd.comp (Computable.snd.comp ht)
  have ht2 : Computable (fun x : In => clampTauMono x.1 2) :=
    computable_clampTauMono.comp hτ (Computable.const 2)
  have htd : Computable (fun x : In => clampTauMono x.1 x.2.1.1.2) :=
    computable_clampTauMono.comp hτ hdg
  have hep1 : Computable (fun x : In => x.2.1.1.1 + 1) :=
    (Primrec.succ.to_comp.comp hep).of_eq fun _ => rfl
  have hdg1 : Computable (fun x : In => x.2.1.1.2 + 1) :=
    (Primrec.succ.to_comp.comp hdg).of_eq fun _ => rfl
  have hT : Computable (fun x : In => archT (clampTauMono x.1) (x.2.1.1.1 + 1)) :=
    (computable_archT_uniform.comp ht2 hep1).of_eq fun _ => rfl
  have hlt : Computable (fun x : In => decide (x.2.1.1.2 < x.2.1.1.1)) :=
    Primrec.nat_lt.decide.to_comp.comp hdg hep
  have hgate : Computable (fun x : In => decide (archT (clampTauMono x.1) (x.2.1.1.1 + 1) ≤ x.2.2.1)) :=
    Primrec.nat_le.decide.to_comp.comp hT hhL
  have hnextEp : Computable (fun x : In =>
      if x.2.1.1.2 < x.2.1.1.1 then x.2.1.1.1
      else if archT (clampTauMono x.1) (x.2.1.1.1 + 1) ≤ x.2.2.1 then x.2.1.1.1 + 1
      else x.2.1.1.1) :=
    archU_computable_ite hlt hep (archU_computable_ite hgate hep1 hep)
  have hnextDg : Computable (fun x : In => if x.2.1.1.2 < x.2.1.1.1 then x.2.1.1.2 + 1 else 2) :=
    archU_computable_ite hlt hdg1 (Computable.const 2)
  have hnextQL : Computable (fun x : In => 32 * x.2.2.1 ^ clampTauMono x.1 x.2.1.1.2) :=
    hmul.comp (Computable.const 32) (hpow.comp hhL htd)
  have hnextQH : Computable (fun x : In => 64 * x.2.2.2 ^ clampTauMono x.1 x.2.1.1.2) :=
    hmul.comp (Computable.const 64) (hpow.comp hhH htd)
  have hm : Computable (fun x : In => archM (if x.2.1.1.2 < x.2.1.1.1 then x.2.1.1.2 + 1 else 2)) :=
    primrec_archM.to_comp.comp hnextDg
  have hnextHL := hmul.comp hm (hpow.comp hnextQL hnextDg)
  have hnextHH := hmul.comp (hmul.comp (Computable.const 2) hm)
    (hpow.comp (hmul.comp (Computable.const 4) hnextQH) hnextDg)
  exact ((hnextEp.pair hnextDg).pair (hnextQL.pair hnextQH)).pair (hnextHL.pair hnextHH)

private def archEnvTupleRecU (x : List ℕ × ℕ) : ArchEnvTupleU :=
  Nat.rec (archEnvToTupleU archEnvInit) (fun _ ih => archEnvTupleStepU x.1 ih) x.2

private lemma computable_archEnvTupleRecU : Computable archEnvTupleRecU := by
  have harg : Computable (fun x : (List ℕ × ℕ) × (ℕ × ArchEnvTupleU) => (x.1.1, x.2.2)) :=
    (Computable.fst.comp Computable.fst).pair (Computable.snd.comp Computable.snd)
  let gStep : List ℕ × ArchEnvTupleU → ArchEnvTupleU := fun y => archEnvTupleStepU y.1 y.2
  have hstep2 : Computable (fun x : (List ℕ × ℕ) × (ℕ × ArchEnvTupleU) => gStep (x.1.1, x.2.2)) :=
    @Computable.comp _ _ _ _ _ _ gStep (fun x : (List ℕ × ℕ) × (ℕ × ArchEnvTupleU) => (x.1.1, x.2.2))
      computable_archEnvStepU harg
  have hrec := @Computable.nat_rec (List ℕ × ℕ) ArchEnvTupleU _ _
    (fun x => x.2) (fun _ => archEnvToTupleU archEnvInit) (fun a ih => gStep (a.1, ih.2))
    Computable.snd (Computable.const (archEnvToTupleU archEnvInit)) hstep2
  exact hrec.of_eq fun ⟨τPref, k⟩ => by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (archEnvTupleStepU τPref) ih

private lemma computable_archEnvTupleU :
    Computable₂ (fun τPref k => archEnvToTupleU (archEnv (clampTauMono τPref) k)) := by
  refine computable_archEnvTupleRecU.of_eq fun ⟨τPref, k⟩ => ?_
  induction k with
  | zero => rfl
  | succ k ih =>
    change archEnvTupleStepU τPref (archEnvTupleRecU (τPref, k)) =
      archEnvToTupleU (archEnvStep (clampTauMono τPref) (archEnv (clampTauMono τPref) k))
    rw [ih]
    rfl

private lemma computable_archEnvDegU : Computable₂ (fun τPref k => (archEnv (clampTauMono τPref) k).deg) :=
  (Computable.snd.comp (Computable.fst.comp Computable.fst)).comp computable_archEnvTupleU

private lemma computable_archEnvQHighU : Computable₂ (fun τPref k => (archEnv (clampTauMono τPref) k).qHigh) :=
  (Computable.snd.comp (Computable.snd.comp Computable.fst)).comp computable_archEnvTupleU

private lemma computable_archK0U :
    Computable₂ (fun τPref n => archK0 (clampTauMono τPref) (clampTauMono_ge τPref) n) := by
  let P : (List ℕ × ℕ) → ℕ → Prop := fun x k =>
    if 1 ≤ x.2 then (archEnv (clampTauMono x.1) k).deg = x.2 + 1 else k = 0
  have hex : ∀ x, ∃ k, P x k := by
    intro ⟨τPref, n⟩
    by_cases hn : 1 ≤ n
    · rcases lemma_4_2_i (clampTauMono_ge τPref) (show 2 ≤ n + 1 by omega) 0 with ⟨k, _, hdeg⟩
      exact ⟨k, by simp [P, hn, hdeg]⟩
    · exact ⟨0, by simp [P, hn]⟩
  have hP : Computable₂ (fun x k => decide (P x k)) := by
    have hn : Computable (fun a : (List ℕ × ℕ) × ℕ => a.1.2) := Computable.snd.comp Computable.fst
    have hdg : Computable (fun a : (List ℕ × ℕ) × ℕ => (archEnv (clampTauMono a.1.1) a.2).deg) :=
      computable_archEnvDegU.comp (Computable.fst.comp Computable.fst) Computable.snd
    refine (archU_computable_ite (Primrec.nat_le.decide.to_comp.comp (Computable.const 1) hn)
      (Primrec.eq.decide.to_comp.comp hdg (Primrec.succ.to_comp.comp hn))
      (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const 0))).of_eq fun a => ?_
    by_cases h : 1 ≤ a.1.2 <;> simp [P, h]
  refine (archU_computable_nat_find hP hex).of_eq fun ⟨τPref, n⟩ => ?_
  unfold archK0
  by_cases hn : 1 ≤ n
  · simp only [hn, ↓reduceDIte]
    exact Nat.find_congr' fun {k} => by simp [P, hn]
  · simp only [hn, ↓reduceDIte]
    exact Nat.eq_zero_of_le_zero (Nat.find_min' _ (by simp [P, hn]))

private lemma computable_archEU : Computable (fun x : List ℕ × ℕ => archE (clampTauMono x.1) x.2) := by
  unfold archE
  have hbody : Computable₂ (fun (x : List ℕ × ℕ) (d : ℕ) => d * clampTauMono x.1 d) :=
    Primrec.nat_mul.to_comp.comp Computable.snd
      (computable_clampTauMono.comp (Computable.fst.comp Computable.fst) Computable.snd)
  exact archU_computable_finset_Icc_prod hbody Computable.snd

private lemma computable_archMStarU : Computable (fun x : List ℕ × ℕ => archMStar (clampTauMono x.1) x.2) := by
  unfold archMStar
  have hpow : Computable₂ (fun a b : ℕ => a ^ b) := archU_primrec₂_nat_pow.to_comp
  have hmul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
  have hm : Computable (fun a : (List ℕ × ℕ) × ℕ => archM a.2) := primrec_archM.to_comp.comp Computable.snd
  have h4d : Computable (fun a : (List ℕ × ℕ) × ℕ => 4 ^ a.2) := hpow.comp (Computable.const 4) Computable.snd
  have htd : Computable (fun a : (List ℕ × ℕ) × ℕ => clampTauMono a.1.1 a.2) :=
    computable_clampTauMono.comp (Computable.fst.comp Computable.fst) Computable.snd
  have hbase : Computable (fun a : (List ℕ × ℕ) × ℕ => 2 * archM a.2 * 4 ^ a.2) :=
    hmul.comp (hmul.comp (Computable.const 2) hm) h4d
  have hbody : Computable₂ (fun (x : List ℕ × ℕ) (d : ℕ) => 64 * (2 * archM d * 4 ^ d) ^ clampTauMono x.1 d) :=
    hmul.comp (Computable.const 64) (hpow.comp hbase htd)
  exact archU_primrec₂_nat_max.to_comp.comp (Computable.const 64)
    (archU_computable_finset_Icc_sup hbody Computable.snd)

private lemma computable_archK1U : Computable (fun x : List ℕ × ℕ => archK1 (clampTauMono x.1) x.2) := by
  unfold archK1
  have hpow : Computable₂ (fun a b : ℕ => a ^ b) := archU_primrec₂_nat_pow.to_comp
  have hmul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
  have hE := computable_archEU
  have hM := computable_archMStarU
  exact hmul.comp (hpow.comp (Computable.const 64) hE) (hpow.comp hM (hmul.comp Computable.snd hE))

private lemma computable_archCDenU :
    Computable (fun x : List ℕ × ℕ => archCDen (clampTauMono x.1) (clampTauMono_ge x.1) x.2) := by
  have hpow : Computable₂ (fun a b : ℕ => a ^ b) := archU_primrec₂_nat_pow.to_comp
  have hmul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
  have hqH : Computable (fun x : List ℕ × ℕ =>
      (archEnv (clampTauMono x.1) (archK0 (clampTauMono x.1) (clampTauMono_ge x.1) x.2)).qHigh) :=
    computable_archEnvQHighU.comp Computable.fst computable_archK0U
  have hc2 : Computable (fun x : List ℕ × ℕ => c2ArchInvSq x.2 (x.2 + 1)) :=
    primrec₂_c2ArchInvSq.to_comp.comp Computable.snd ((Primrec.succ.to_comp.comp Computable.snd).of_eq fun _ => rfl)
  have hexp : Computable (fun x : List ℕ × ℕ => x.2 * (2 * x.2 + 3)) :=
    hmul.comp Computable.snd
      (Primrec.nat_add.to_comp.comp (hmul.comp (Computable.const 2) Computable.snd) (Computable.const 3))
  exact hmul.comp (hmul.comp (Computable.const 4) hc2)
    (hpow.comp (archU_primrec₂_nat_max.to_comp.comp hqH computable_archK1U) hexp)

theorem computableRat_archCApproxUniform :
    ComputableRat (fun x : List ℕ × ℕ × ℕ => archCApproxUniform x.1 x.2.1 x.2.2) := by
  have harg : Computable (fun x : List ℕ × ℕ × ℕ => (x.1, x.2.1)) :=
    Computable.fst.pair (Computable.fst.comp Computable.snd)
  let gD : List ℕ × ℕ → ℕ := fun y => archCDen (clampTauMono y.1) (clampTauMono_ge y.1) y.2
  have hD3_raw := @Computable.comp _ _ _ _ _ _ gD (fun x : List ℕ × ℕ × ℕ => (x.1, x.2.1)) computable_archCDenU harg
  have hM3 : Computable (fun x : List ℕ × ℕ × ℕ => x.2.2) := Computable.snd.comp Computable.snd
  have hnum := (computableRat₂_invSqrtApprox.1.comp hD3_raw hM3)
  have hden := (computableRat₂_invSqrtApprox.2.comp hD3_raw hM3)
  exact ⟨hnum.of_eq fun ⟨_, _, _⟩ => rfl, hden.of_eq fun ⟨_, _, _⟩ => rfl⟩

theorem computableRat₂_archCFUniform : ComputableRat₂ archCFUniform := by
  have hE : Computable (fun x : List ℕ × ℕ => archE (clampTauMono x.1) x.2) := by
    unfold archE
    have hbody : Computable₂ (fun (x : List ℕ × ℕ) (d : ℕ) => d * clampTauMono x.1 d) :=
      Primrec.nat_mul.to_comp.comp Computable.snd
        (computable_clampTauMono.comp (Computable.fst.comp Computable.fst) Computable.snd)
    exact archU_computable_finset_Icc_prod hbody Computable.snd
  have hnum : Computable (fun x : List ℕ × ℕ =>
      ((x.2 * (2 * x.2 + 3) ^ 2 * archE (clampTauMono x.1) x.2 + 2 * x.2 + 3 : ℕ) : ℤ)) :=
    archU_primrec_int_ofNat.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_mul.to_comp.comp
            (Primrec.nat_mul.to_comp.comp Computable.snd
              (archU_primrec₂_nat_pow.to_comp.comp
                (Primrec.nat_add.to_comp.comp
                  (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd)
                  (Computable.const 3))
                (Computable.const 2)))
            hE)
          (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd))
        (Computable.const 3))
  have hr : ComputableRat (fun x : List ℕ × ℕ => archCFUniform x.1 x.2) := by
    rw [archU_computableRat_iff]
    refine (archU_primrec₂_ratNorm.to_comp.comp hnum (Computable.const 2)).of_eq fun x => ?_
    rw [archU_ratNorm_eq]
    congr 1
    unfold archCFUniform archCRat
    push_cast
    ring
  exact hr

private abbrev ArchTreeTripleU := (ℕ × ℤ) × ℕ
private abbrev ArchTreeStepInU := (List ℕ × List Bool) × (ℕ × ArchTreeTripleU)

private def archTreeToTripleU (d : ArchTreeData) : ArchTreeTripleU :=
  ((d.exp, d.pInt), d.height)

private def archUStepECur (x : ArchTreeStepInU) : ℕ :=
  let τ := clampTauMono x.1.1
  Nat.clog 2 (32 * x.2.2.2 ^ τ (archEnv τ x.2.1).deg)

private def archUStepEtaPrevHi (x : ArchTreeStepInU) : ℤ × ℕ :=
  let τ := clampTauMono x.1.1
  let prec := archUStepECur x + 2
  archU_ratAddPair (archU_ratPair (approxEta (archEnv τ x.2.1).deg prec))
    (archU_ratPowPair ((1 : ℤ), (2 : ℕ)) prec)

private def archUStepPrevValHi (x : ArchTreeStepInU) : ℤ × ℕ :=
  archU_ratDivPair (archU_ratAddPair (x.2.2.1.2, 1) (archUStepEtaPrevHi x))
    (((2 ^ x.2.2.1.1 : ℕ) : ℤ), 1)

private def archUStepQ (x : ArchTreeStepInU) : ℤ × ℕ :=
  let τ := clampTauMono x.1.1
  let bitQ : ℤ × ℕ := bif x.1.2.getD x.2.1 false then ((1 : ℤ), (1 : ℕ)) else ((0 : ℤ), (1 : ℕ))
  archU_ratMulPair (archU_ratDivPair (archU_ratAddPair (1, 1) (archU_ratMulPair (2, 1) bitQ)) (8, 1))
    (archU_ratInvPair (archU_ratPowPair ((x.2.2.2 : ℤ), 1) (τ (archEnv τ x.2.1).deg)))

private def archUStepPCur (x : ArchTreeStepInU) : ℤ :=
  let τ := clampTauMono x.1.1
  let eCur := archUStepECur x
  let prec := eCur + 2
  let targetHi := archU_ratAddPair (archUStepPrevValHi x) (archUStepQ x)
  let etaCurLo := archU_ratPair (approxEta (archEnv τ (x.2.1 + 1)).deg prec)
  archU_ratFloorPair (archU_ratSubPair (archU_ratMulPair (((2 ^ eCur : ℕ) : ℤ), 1) targetHi) etaCurLo) + 1

private def archUStepHCur (x : ArchTreeStepInU) : ℕ :=
  let τ := clampTauMono x.1.1
  let dCur := (archEnv τ (x.2.1 + 1)).deg
  polyHeight (archTranslatePolyComp dCur (archM dCur) (2 ^ archUStepECur x) (archUStepPCur x))

private def archTreeTripleStepU (tb : List ℕ × List Bool) (p : ℕ × ArchTreeTripleU) :
    ArchTreeTripleU :=
  ((archUStepECur (tb, p), archUStepPCur (tb, p)), archUStepHCur (tb, p))

private lemma ratPair_int (z : ℤ) : (z, (1 : ℕ)) = archU_ratPair (z : ℚ) := rfl

private lemma archTreeToTripleU_step (τPref : List ℕ) (bits : List Bool) (k : ℕ) :
    archTreeToTripleU (archTreeData (clampTauMono τPref) (fun i => bits.getD i false) (k + 1)) =
      archTreeTripleStepU (τPref, bits)
        (k, archTreeToTripleU (archTreeData (clampTauMono τPref) (fun i => bits.getD i false) k)) := by
  set τ := clampTauMono τPref
  set prev := archTreeData τ (fun i => bits.getD i false) k
  set eCur := Nat.clog 2 (32 * prev.height ^ τ (archEnv τ k).deg)
  set prec := eCur + 2
  have hpEq : archUStepPCur ((τPref, bits), (k, archTreeToTripleU prev)) =
      ⌊(2 ^ eCur : ℚ) *
        ((((prev.pInt : ℚ) + (approxEta (archEnv τ k).deg prec + (2 : ℚ)⁻¹ ^ prec)) / (2 ^ prev.exp : ℚ)) +
          ((1 + 2 * (if bits.getD k false then (1 : ℚ) else 0)) / 8) *
            ((prev.height : ℚ) ^ τ (archEnv τ k).deg)⁻¹) -
        approxEta (archEnv τ (k + 1)).deg prec⌋ + 1 := by
    unfold archUStepPCur archUStepPrevValHi archUStepEtaPrevHi archUStepQ archUStepECur archTreeToTripleU
    have h12 : ((1 : ℤ), (2 : ℕ)) = archU_ratPair ((2 : ℚ)⁻¹) := by have h := archU_ratNorm_eq 1 2; rw [show ((1 : ℤ) : ℚ) / ((2 : ℕ) : ℚ) = (2 : ℚ)⁻¹ by norm_num] at h; exact h
    have hbit : (bif bits.getD k false then ((1 : ℤ), (1 : ℕ)) else ((0 : ℤ), (1 : ℕ))) =
        archU_ratPair (if bits.getD k false then (1 : ℚ) else 0) := by
      cases bits.getD k false <;> rfl
    have h8 : ((8 : ℤ), (1 : ℕ)) = archU_ratPair (8 : ℚ) := rfl
    have h2 : ((2 : ℤ), (1 : ℕ)) = archU_ratPair (2 : ℚ) := rfl
    have h1 : ((1 : ℤ), (1 : ℕ)) = archU_ratPair (1 : ℚ) := rfl
    have hpowP : (((2 ^ prev.exp : ℕ) : ℤ), (1 : ℕ)) = archU_ratPair ((2 ^ prev.exp : ℚ)) := by
      rw [ratPair_int]; congr 1; push_cast; rfl
    have hpowC : (((2 ^ eCur : ℕ) : ℤ), (1 : ℕ)) = archU_ratPair ((2 ^ eCur : ℚ)) := by
      rw [ratPair_int]; congr 1; push_cast; rfl
    have hH : ((prev.height : ℤ), (1 : ℕ)) = archU_ratPair ((prev.height : ℚ)) := by
      rw [ratPair_int]; rfl
    have hprevP : (prev.pInt, (1 : ℕ)) = archU_ratPair (prev.pInt : ℚ) := rfl
    change archU_ratFloorPair (archU_ratSubPair (archU_ratMulPair (((2 ^ eCur : ℕ) : ℤ), 1)
      (archU_ratAddPair
        (archU_ratDivPair (archU_ratAddPair (prev.pInt, 1)
          (archU_ratAddPair (archU_ratPair (approxEta (archEnv τ k).deg prec))
            (archU_ratPowPair (1, 2) prec)))
          (((2 ^ prev.exp : ℕ) : ℤ), 1))
        (archU_ratMulPair
          (archU_ratDivPair (archU_ratAddPair (1, 1)
            (archU_ratMulPair (2, 1) (bif bits.getD k false then (1, 1) else (0, 1)))) (8, 1))
          (archU_ratInvPair (archU_ratPowPair ((prev.height : ℤ), 1) (τ (archEnv τ k).deg))))))
      (archU_ratPair (approxEta (archEnv τ (k + 1)).deg prec))) + 1 = _
    rw [h12, hbit, h8, h2, h1, hpowP, hpowC, hH, hprevP]
    rw [archU_ratPowPair_eq, archU_ratAddPair_eq, archU_ratAddPair_eq, archU_ratDivPair_eq,
      archU_ratMulPair_eq, archU_ratAddPair_eq, archU_ratDivPair_eq, archU_ratPowPair_eq,
      archU_ratInvPair_eq, archU_ratMulPair_eq, archU_ratAddPair_eq, archU_ratMulPair_eq,
      archU_ratSubPair_eq, archU_ratFloorPair_eq]
  unfold archTreeTripleStepU archUStepHCur archTreeToTripleU
  dsimp only [archTreeToTripleU] at hpEq
  dsimp only
  have heEq : archUStepECur ((τPref, bits), k, (prev.exp, prev.pInt), prev.height) = eCur := rfl
  rw [heEq, hpEq]
  rfl

private lemma computable_archUStepECur : Computable archUStepECur := by
  have hτ : Computable (fun x : ArchTreeStepInU => x.1.1) := Computable.fst.comp Computable.fst
  have hk : Computable (fun x : ArchTreeStepInU => x.2.1) := Computable.fst.comp Computable.snd
  have hH : Computable (fun x : ArchTreeStepInU => x.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hdg := computable_archEnvDegU.comp hτ hk
  have hτd := computable_clampTauMono.comp hτ hdg
  exact archU_primrec_nat_clog2.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 32)
      (archU_primrec₂_nat_pow.to_comp.comp hH hτd))

private lemma computable_archUStepPCur : Computable archUStepPCur := by
  have hτ : Computable (fun x : ArchTreeStepInU => x.1.1) := Computable.fst.comp Computable.fst
  have hbits : Computable (fun x : ArchTreeStepInU => x.1.2) := Computable.snd.comp Computable.fst
  have hk : Computable (fun x : ArchTreeStepInU => x.2.1) := Computable.fst.comp Computable.snd
  have hexp : Computable (fun x : ArchTreeStepInU => x.2.2.1.1) :=
    Computable.fst.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))
  have hpInt : Computable (fun x : ArchTreeStepInU => x.2.2.1.2) :=
    Computable.snd.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))
  have hH : Computable (fun x : ArchTreeStepInU => x.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have heCur := computable_archUStepECur
  have hprec : Computable (fun x : ArchTreeStepInU => archUStepECur x + 2) :=
    Primrec.nat_add.to_comp.comp heCur (Computable.const 2)
  have hdg := computable_archEnvDegU.comp hτ hk
  have hdg1 := computable_archEnvDegU.comp hτ (Primrec.succ.to_comp.comp hk)
  have hτd := computable_clampTauMono.comp hτ hdg
  have hetaPrevHi : Computable archUStepEtaPrevHi :=
    (archU_primrec₂_ratAddPair.to_comp.comp
      (archU_primrec₂_approxEtaPair.to_comp.comp hdg hprec)
      (archU_primrec₂_ratPowPair.to_comp.comp (Computable.const ((1 : ℤ), (2 : ℕ))) hprec)).of_eq fun _ => rfl
  have hprevValHi : Computable archUStepPrevValHi :=
    (archU_primrec₂_ratDivPair.to_comp.comp
      (archU_primrec₂_ratAddPair.to_comp.comp (hpInt.pair (Computable.const 1)) hetaPrevHi)
      ((archU_primrec_int_ofNat.to_comp.comp
        (archU_primrec₂_nat_pow.to_comp.comp (Computable.const 2) hexp)).pair (Computable.const 1))).of_eq fun _ => rfl
  have hbitQ : Computable (fun x : ArchTreeStepInU =>
      bif x.1.2.getD x.2.1 false then ((1 : ℤ), (1 : ℕ)) else ((0 : ℤ), (1 : ℕ))) :=
    Computable.cond (primrec₂_list_getD_bool.to_comp.comp hbits hk)
      (Computable.const ((1 : ℤ), (1 : ℕ))) (Computable.const ((0 : ℤ), (1 : ℕ)))
  have hQ : Computable archUStepQ :=
    (archU_primrec₂_ratMulPair.to_comp.comp
      (archU_primrec₂_ratDivPair.to_comp.comp
        (archU_primrec₂_ratAddPair.to_comp.comp (Computable.const ((1 : ℤ), (1 : ℕ)))
          (archU_primrec₂_ratMulPair.to_comp.comp (Computable.const ((2 : ℤ), (1 : ℕ))) hbitQ))
        (Computable.const ((8 : ℤ), (1 : ℕ))))
      (archU_primrec_ratInvPair.to_comp.comp
        (archU_primrec₂_ratPowPair.to_comp.comp
          ((archU_primrec_int_ofNat.to_comp.comp hH).pair (Computable.const 1)) hτd))).of_eq fun _ => rfl
  have htarget := archU_primrec₂_ratAddPair.to_comp.comp hprevValHi hQ
  have hetaCurLo := archU_primrec₂_approxEtaPair.to_comp.comp hdg1 hprec
  exact (archU_primrec₂_int_add.to_comp.comp
    (archU_primrec_ratFloorPair.to_comp.comp
      (archU_primrec₂_ratSubPair.to_comp.comp
        (archU_primrec₂_ratMulPair.to_comp.comp
          ((archU_primrec_int_ofNat.to_comp.comp
            (archU_primrec₂_nat_pow.to_comp.comp (Computable.const 2) heCur)).pair (Computable.const 1))
          htarget)
        hetaCurLo))
    (Computable.const (1 : ℤ))).of_eq fun _ => rfl

private def archRFHdg1 (x : ArchTreeStepInU) : ℕ :=
  (archEnv (clampTauMono x.1.1) (x.2.1 + 1)).deg

theorem computableRat_archRFUniform :
    ComputableRat (fun x : List ℕ × List Bool × ℕ => archRFUniform x.1 x.2.1 x.2.2) := by
  have hτ : Computable (fun x : ArchTreeStepInU => x.1.1) := Computable.fst.comp Computable.fst
  have hk : Computable (fun x : ArchTreeStepInU => x.2.1) := Computable.fst.comp Computable.snd
  have hk1 : Computable (fun x : ArchTreeStepInU => x.2.1 + 1) :=
    (Primrec.succ.to_comp.comp hk).of_eq fun _ => rfl
  have hdg1 : Computable archRFHdg1 := computable_archEnvDegU.comp hτ hk1
  have hm : Computable (fun x : ArchTreeStepInU => archM (archRFHdg1 x)) :=
    primrec_archM.to_comp.comp hdg1
  have h2e : Computable (fun x : ArchTreeStepInU => 2 ^ archUStepECur x) :=
    archU_primrec₂_nat_pow.to_comp.comp (Computable.const 2) computable_archUStepECur
  have harg : Computable (fun x : ArchTreeStepInU =>
      ((archRFHdg1 x, archM (archRFHdg1 x)), (2 ^ archUStepECur x, archUStepPCur x))) :=
    (hdg1.pair hm).pair (h2e.pair computable_archUStepPCur)
  have hHCur : Computable archUStepHCur :=
    (archU_primrec_archTranslatePolyHeight.to_comp.comp harg).of_eq fun _ => rfl
  have hstep : Computable₂ archTreeTripleStepU :=
    (computable_archUStepECur.pair computable_archUStepPCur).pair hHCur
  let init : ArchTreeTripleU := archTreeToTripleU (archTreeData (fun _ => 0) (fun _ => false) 0)
  let f : (List ℕ × List Bool) × ℕ → ArchTreeTripleU := fun x =>
    Nat.rec init (fun y ih => archTreeTripleStepU x.1 (y, ih)) x.2
  have hf : Computable f :=
    Computable.nat_rec Computable.snd (Computable.const init)
      (hstep.comp (Computable.fst.comp Computable.fst) Computable.snd)
  have hf3 : Computable (fun x : List ℕ × List Bool × ℕ =>
      archTreeToTripleU (archTreeData (clampTauMono x.1) (fun i => x.2.1.getD i false) x.2.2)) := by
    refine (hf.comp ((Computable.fst.pair (Computable.fst.comp Computable.snd)).pair
      (Computable.snd.comp Computable.snd))).of_eq fun ⟨τPref, bits, M⟩ => ?_
    induction M with
    | zero => rfl
    | succ k ih =>
      change archTreeTripleStepU (τPref, bits) (k, f ((τPref, bits), k)) = _
      rw [ih, archTreeToTripleU_step]
  have hexp := (Computable.fst.comp Computable.fst).comp hf3
  have hpInt := (Computable.snd.comp Computable.fst).comp hf3
  rw [archU_computableRat_iff]
  refine (archU_primrec₂_ratNorm.to_comp.comp
    (archU_primrec₂_int_add.to_comp.comp hpInt (Computable.const 1))
    (archU_primrec₂_nat_pow.to_comp.comp (Computable.const 2) hexp)).of_eq fun ⟨τPref, bits, M⟩ => ?_
  rw [archU_ratNorm_eq]
  unfold archRFUniform archRatApproxPrefix archRatApprox
  push_cast
  rfl

/-! ### Specification Lemmas at Finite Prefixes -/

lemma archCApproxUniform_spec (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    let q := archCApproxUniform (List.ofFn (fun i : Fin (n + 1) => τ i)) n M
    (0 : ℚ) < q ∧ (q : ℝ) ≤ exactArchc τ n ∧
      |exactArchc τ n - (q : ℝ)| < (2 : ℝ)⁻¹ ^ M := by
  let τPref := List.ofFn (fun i : Fin (n + 1) => τ i)
  let τ₁ := clampTauMono τPref
  let τ₂ := archTauMono τ
  have hτ₁ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ₁ d := clampTauMono_ge τPref
  have hτ₂ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ₂ d := fun d hd =>
    le_trans (hτ d hd) (Finset.le_sup (f := τ) (Finset.mem_Icc.mpr ⟨hd, le_rfl⟩))
  have hagree : ∀ d, 2 ≤ d → d ≤ n → τ₁ d = τ₂ d := fun d _ hdn =>
    clampTauMono_eq_of_lt hτ (by omega)
  have hK0 := archK0_congr_tau hτ₁ hτ₂ hn hagree
  have hK1 := archK1_congr_tau hagree
  have hD_eq : archCDen τ₁ hτ₁ n = archCDen τ₂ hτ₂ n := by
    unfold archCDen
    rw [hK0.2, hK1]
  have hD_pos : 1 ≤ archCDen τ₂ hτ₂ n := archCDen_pos τ₂ hτ₂ hn
  have hc_eq : exactArchc τ n = (Real.sqrt (archCDen τ₂ hτ₂ n : ℝ))⁻¹ := by
    rw [← archc_eq_exactArchc τ hτ hn, archc_eq_inv_sqrt τ₂ hτ₂ hn]
  dsimp only [archCApproxUniform]
  change (0 : ℚ) < invSqrtApprox (archCDen τ₁ hτ₁ n) M ∧ _
  rw [hD_eq, hc_eq]
  exact ⟨invSqrtApprox_pos hD_pos M, invSqrtApprox_le hD_pos M, invSqrtApprox_abs_sub_lt hD_pos M⟩

lemma archCFUniform_eq (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (n : ℕ) :
    archCFUniform (List.ofFn (fun i : Fin (n + 1) => τ i)) n = exactArchC τ n := by
  unfold archCFUniform archCRat exactArchC exactExpE archE tauTilde
  have hE : ∏ d ∈ Finset.Icc 2 n, d * clampTauMono (List.ofFn (fun i : Fin (n + 1) => τ i)) d =
      ∏ d ∈ Finset.Icc 2 n, d * (Finset.Icc 2 d).sup τ :=
    Finset.prod_congr rfl fun d hd => by
      rw [clampTauMono_eq_of_lt hτ (by have := (Finset.mem_Icc.mp hd).2; omega)]
  rw [hE]

lemma archRFUniform_eq (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (ε : ℕ → Bool) (M : ℕ) :
    archRFUniform (List.ofFn (fun i : Fin (M + 2) => τ i))
      (List.ofFn (fun i : Fin M => ε i)) M =
    archRatApprox (archTauMono τ) ε M := by
  unfold archRFUniform
  have h1 := archRatApproxPrefix_eq (clampTauMono (List.ofFn (fun i : Fin (M + 2) => τ i))) ε M
  erw [h1]
  unfold archRatApprox
  rw [archTreeData_congr_tau ε (τ₂ := archTauMono τ) fun d _ hd => clampTauMono_eq_of_lt hτ hd]

end EffectiveMahlerTNumbers
