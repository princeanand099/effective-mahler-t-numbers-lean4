import ChallengeDefs

/-!
# Shared Helpers for Uniform-in-`τ` Exact Constant Approximation

Defines the elementary rational inverse-square-root approximant `invSqrtApprox D M : ℚ`
(simultaneously strictly positive, at most `D^{-1/2}`, and strictly within `2^{-M}` of `D^{-1/2}`
for all `D ≥ 1`) together with the clamped finite-prefix extension `clampTau` and its running
monotone majorant `clampTauMono`.
-/

namespace EffectiveMahlerTNumbers

/-- For a positive integer `D` and precision `M`, returns a strictly positive rational number
`q ≤ (Real.sqrt D)⁻¹` satisfying `|(Real.sqrt D)⁻¹ - q| < 2^{-M}`. -/
def invSqrtApprox (D M : ℕ) : ℚ :=
  if D = 0 then 1
  else
    let k := Nat.sqrt (4 ^ M / D)
    if k = 0 then (1 : ℚ) / ((Nat.sqrt D + 1 : ℕ) : ℚ)
    else (k : ℚ) / ((2 ^ M : ℕ) : ℚ)

lemma invSqrtApprox_pos {D : ℕ} (hD : 1 ≤ D) (M : ℕ) : 0 < invSqrtApprox D M := by
  unfold invSqrtApprox
  have hD0 : D ≠ 0 := by omega
  simp only [hD0, ↓reduceIte]
  split_ifs with hk
  · positivity
  · have hkpos : 0 < Nat.sqrt (4 ^ M / D) := Nat.pos_of_ne_zero hk
    positivity

lemma invSqrtApprox_le {D : ℕ} (hD : 1 ≤ D) (M : ℕ) :
    (invSqrtApprox D M : ℝ) ≤ (Real.sqrt (D : ℝ))⁻¹ := by
  unfold invSqrtApprox
  have hD0 : D ≠ 0 := by omega
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDr
  simp only [hD0, ↓reduceIte]
  split_ifs with hk
  · push_cast
    rw [one_div]
    apply inv_anti₀ hsqrt_pos
    have hlt : D < (Nat.sqrt D + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt D
    have hlt_r : (D : ℝ) < ((Nat.sqrt D : ℝ) + 1) ^ 2 := by exact_mod_cast hlt
    exact (Real.sqrt_lt' (by positivity)).mpr hlt_r |>.le
  · push_cast
    set k := Nat.sqrt (4 ^ M / D)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ M)]
    rw [← mul_le_mul_iff_left₀ hsqrt_pos]
    field_simp
    have hsq : k * k ≤ 4 ^ M / D := Nat.sqrt_le (4 ^ M / D)
    have hmul : k ^ 2 * D ≤ 4 ^ M := by
      calc k ^ 2 * D = k * k * D := by ring
        _ ≤ (4 ^ M / D) * D := Nat.mul_le_mul_right D hsq
        _ ≤ 4 ^ M := Nat.div_mul_le_self (4 ^ M) D
    have hmul_r : ((k : ℝ) * Real.sqrt (D : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ M) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hDr.le, ← pow_mul, mul_comm M 2, pow_mul]
      norm_num
      exact_mod_cast hmul
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hmul_r

lemma invSqrtApprox_abs_sub_lt {D : ℕ} (hD : 1 ≤ D) (M : ℕ) :
    |(Real.sqrt (D : ℝ))⁻¹ - (invSqrtApprox D M : ℝ)| < (2 : ℝ)⁻¹ ^ M := by
  have hle := invSqrtApprox_le hD M
  have hpos : (0 : ℝ) < (invSqrtApprox D M : ℝ) := by exact_mod_cast invSqrtApprox_pos hD M
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  have hD0 : D ≠ 0 := by omega
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDr
  set k := Nat.sqrt (4 ^ M / D)
  by_cases hk : k = 0
  · have hdiv0 : 4 ^ M / D = 0 := by
      by_contra hne
      have : 1 ≤ Nat.sqrt (4 ^ M / D) := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hne)
      omega
    have hlt : 4 ^ M < D := Nat.lt_of_div_eq_zero hD hdiv0
    have hpow_lt : ((2 : ℝ) ^ M) ^ 2 < (D : ℝ) := by
      rw [← pow_mul, mul_comm M 2, pow_mul]
      norm_num
      exact_mod_cast hlt
    have h2lt : (2 : ℝ) ^ M < Real.sqrt (D : ℝ) := (Real.lt_sqrt (by positivity)).mpr hpow_lt
    have hinv_lt : (Real.sqrt (D : ℝ))⁻¹ < (2 : ℝ)⁻¹ ^ M := by
      rw [inv_pow]
      exact inv_strictAnti₀ (by positivity) h2lt
    linarith
  · have hval : (invSqrtApprox D M : ℝ) = (k : ℝ) / (2 : ℝ) ^ M := by
      unfold invSqrtApprox
      simp [hD0, k, hk]
    rw [hval]
    have hdiv_lt : 4 ^ M / D < (k + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt (4 ^ M / D)
    have hlt : 4 ^ M < (k + 1) ^ 2 * D := (Nat.div_lt_iff_lt_mul hD).mp hdiv_lt
    have hlt_r : ((2 : ℝ) ^ M) ^ 2 < (((k : ℝ) + 1) * Real.sqrt (D : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hDr.le, ← pow_mul, mul_comm M 2, pow_mul]
      norm_num
      exact_mod_cast hlt
    have h2lt : (2 : ℝ) ^ M < ((k : ℝ) + 1) * Real.sqrt (D : ℝ) := by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) M, Real.sqrt_nonneg (D : ℝ), mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) (Real.sqrt_nonneg (D : ℝ))]
    have hinv_lt : (Real.sqrt (D : ℝ))⁻¹ < ((k : ℝ) + 1) / (2 : ℝ) ^ M := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ M),
        ← mul_lt_mul_iff_left₀ hsqrt_pos]
      field_simp
      linarith
    rw [add_div] at hinv_lt; rw [inv_pow, one_div] at *
    linarith

/-- Total extension of a finite prefix `τPref : List ℕ` clamped below by `4 d^2`, guaranteeing
the growth hypothesis `∀ d ≥ 2, 4 * d^2 ≤ clampTau τPref d` unconditionally. -/
def clampTau (τPref : List ℕ) (d : ℕ) : ℕ :=
  max (4 * d ^ 2) (τPref.getD d 0)

lemma clampTau_ge (τPref : List ℕ) (d : ℕ) (hd : 2 ≤ d) :
    4 * d ^ 2 ≤ clampTau τPref d :=
  le_max_left _ _

lemma clampTau_eq_of_lt {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    {L d : ℕ} (hd : 2 ≤ d) (hdL : d < L) :
    clampTau (List.ofFn (fun i : Fin L => τ i)) d = τ d := by
  unfold clampTau
  have hget : (List.ofFn (fun i : Fin L => τ i)).getD d 0 = τ d := by
    simp [List.getD_eq_getElem?_getD, hdL]
  rw [hget, Nat.max_eq_right (hτ d hd)]

/-- Running monotone majorant `d ↦ max_{2 ≤ j ≤ d} clampTau τPref j`. -/
def clampTauMono (τPref : List ℕ) (d : ℕ) : ℕ :=
  (Finset.Icc 2 d).sup (clampTau τPref)

lemma clampTauMono_ge (τPref : List ℕ) : ∀ d ≥ 2, 4 * d ^ 2 ≤ clampTauMono τPref d := by
  intro d hd
  exact le_trans (clampTau_ge τPref d hd)
    (Finset.le_sup (f := clampTau τPref) (Finset.mem_Icc.mpr ⟨hd, le_rfl⟩))

lemma clampTauMono_eq_of_lt {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    {L d : ℕ} (hdL : d < L) :
    clampTauMono (List.ofFn (fun i : Fin L => τ i)) d = (Finset.Icc 2 d).sup τ := by
  unfold clampTauMono
  refine Finset.sup_congr rfl fun j hj => ?_
  have hj_mem := Finset.mem_Icc.mp hj
  exact clampTau_eq_of_lt hτ hj_mem.1 (lt_of_le_of_lt hj_mem.2 hdL)

lemma primrec₂_list_getD_nat : Primrec₂ (fun (l : List ℕ) (i : ℕ) => l.getD i 0) := by
  have h := Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (Primrec.const 0)
  exact h.of_eq fun x => by simp [List.getD_eq_getElem?_getD]

lemma primrec₂_list_getD_bool : Primrec₂ (fun (l : List Bool) (i : ℕ) => l.getD i false) := by
  have h := Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (Primrec.const false)
  exact h.of_eq fun x => by simp [List.getD_eq_getElem?_getD]

lemma primrec₂_clampTau : Primrec₂ clampTau := by
  unfold clampTau
  have hsq : Primrec (fun x : List ℕ × ℕ => 4 * (x.2 * x.2)) :=
    Primrec.nat_mul.comp (Primrec.const 4) (Primrec.nat_mul.comp Primrec.snd Primrec.snd)
  have hmax : Primrec₂ (max : ℕ → ℕ → ℕ) :=
    (Primrec.ite Primrec.nat_le Primrec.snd Primrec.fst).of_eq fun p => by
      by_cases h : p.1 ≤ p.2 <;> simp [h, max_eq_right, max_eq_left, le_of_not_ge]
  exact (hmax.comp hsq primrec₂_list_getD_nat).of_eq fun x => by simp [sq]

end EffectiveMahlerTNumbers
