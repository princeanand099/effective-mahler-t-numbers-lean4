import ChallengeDefs
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Section 2: Height Helpers and Archimedean / p-Adic Translates

This file proves:
1. Basic `polyHeight` lemmas and Mahler/Koksma comparison inequalities
   (`mahlerW_lt_top_of_measure`, `padicMahlerW_lt_top_of_measure`,
    `koksmaWStar_le_mahlerW`, `padicKoksmaWStar_le_padicMahlerW`).
2. Lemma 2.3 (Archimedean dyadic translates `archTranslatePoly`).
3. Lemma 2.4 (p-adic binomial root `padicBinomRoot`, computable modular
   approximation `padicBinomApprox`, and monic p-adic translates
   `padicTranslatePoly`).
-/

namespace EffectiveMahlerTNumbers

open Polynomial
open scoped Topology

/-! ## Part 1: Basic `polyHeight` and Mahler/Koksma Helper Lemmas -/

theorem polyHeight_pos_of_ne_zero {P : Polynomial ℤ} (hP : P ≠ 0) : 1 ≤ polyHeight P := by
  have hmem : P.natDegree ∈ P.support := by
    rw [Polynomial.mem_support_iff]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP
  have hpos : 1 ≤ (P.coeff P.natDegree).natAbs := by
    have hne : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    exact Int.natAbs_pos.mpr hne
  exact le_trans hpos (Finset.le_sup (f := fun j => (P.coeff j).natAbs) hmem)

theorem coeff_natAbs_le_polyHeight (P : Polynomial ℤ) (j : ℕ) :
    (P.coeff j).natAbs ≤ polyHeight P := by
  by_cases hj : j ∈ P.support
  · exact Finset.le_sup (f := fun i => (P.coeff i).natAbs) hj
  · rw [Polynomial.notMem_support_iff.mp hj]
    simp

theorem polyHeight_le_iff {P : Polynomial ℤ} {B : ℕ} :
    polyHeight P ≤ B ↔ ∀ j, (P.coeff j).natAbs ≤ B := by
  constructor
  · intro h j
    exact le_trans (coeff_natAbs_le_polyHeight P j) h
  · intro h
    exact Finset.sup_le fun j _ => h j

theorem finite_poly_natDegree_le_polyHeight_le (n B : ℕ) :
    { P : Polynomial ℤ | P.natDegree ≤ n ∧ polyHeight P ≤ B }.Finite := by
  let S := { P : Polynomial ℤ | P.natDegree ≤ n ∧ polyHeight P ≤ B }
  let f : Polynomial ℤ → (Fin (n + 1) → ℤ) := fun P i => P.coeff i.1
  have hinj : Set.InjOn f S := by
    intro P hP Q hQ hPQ
    ext k
    by_cases hk : k ≤ n
    · exact congrFun hPQ ⟨k, Nat.lt_succ_of_le hk⟩
    · have h1 : P.natDegree < k := lt_of_le_of_lt hP.1 (not_le.mp hk)
      have h2 : Q.natDegree < k := lt_of_le_of_lt hQ.1 (not_le.mp hk)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, Polynomial.coeff_eq_zero_of_natDegree_lt h2]
  have hsub : f '' S ⊆ Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Icc (-(B : ℤ)) (B : ℤ)) := by
    rintro _ ⟨P, hP, rfl⟩ i _
    have hc : (P.coeff i.1).natAbs ≤ B := (polyHeight_le_iff.mp hP.2) i.1
    rw [Set.mem_Icc]
    have habs : |P.coeff i.1| ≤ (B : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hc
    exact abs_le.mp habs
  have hfin : (Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Icc (-(B : ℤ)) (B : ℤ))).Finite := by
    have : ∀ _ : Fin (n + 1), Finite (Set.Icc (-(B : ℤ)) (B : ℤ)) := fun _ =>
      (Set.finite_Icc (-(B : ℤ)) (B : ℤ)).to_subtype
    let g : (Fin (n + 1) → Set.Icc (-(B : ℤ)) (B : ℤ)) → (Fin (n + 1) → ℤ) :=
      fun h i => (h i).1
    have hrange : Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Icc (-(B : ℤ)) (B : ℤ)) ⊆
        Set.range g := by
      intro h hh
      exact ⟨fun i => ⟨h i, hh i (Set.mem_univ i)⟩, rfl⟩
    exact (Set.finite_range g).subset hrange
  exact (hfin.subset hsub).of_finite_image hinj

private lemma poly_eval_sub_norm_le_complex (F : Polynomial ℤ) (ξ α : ℂ) :
    ‖Polynomial.aeval ξ F - Polynomial.aeval α F‖ ≤
      ‖ξ - α‖ * ((F.natDegree + 1 : ℝ) * (F.natDegree + 1 : ℝ) *
        (max 1 (max ‖ξ‖ ‖α‖)) ^ F.natDegree * (polyHeight F : ℝ)) := by
  set R : ℝ := max 1 (max ‖ξ‖ ‖α‖)
  have hR1 : (1 : ℝ) ≤ R := le_max_left _ _
  have hRξ : ‖ξ‖ ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hRα : ‖α‖ ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
  have hR0 : (0 : ℝ) ≤ R := le_trans zero_le_one hR1
  have hdiff : Polynomial.aeval ξ F - Polynomial.aeval α F =
      ∑ j ∈ Finset.range (F.natDegree + 1), (F.coeff j : ℂ) * (ξ ^ j - α ^ j) := by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_sub]
  rw [hdiff]
  calc
    ‖∑ j ∈ Finset.range (F.natDegree + 1), (F.coeff j : ℂ) * (ξ ^ j - α ^ j)‖
        ≤ ∑ j ∈ Finset.range (F.natDegree + 1), ‖(F.coeff j : ℂ) * (ξ ^ j - α ^ j)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (F.natDegree + 1),
          (polyHeight F : ℝ) * (‖ξ - α‖ * ((j : ℝ) * R ^ F.natDegree)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjle : j ≤ F.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [norm_mul]
          have hc : ‖(F.coeff j : ℂ)‖ ≤ (polyHeight F : ℝ) := by
            rw [Complex.norm_intCast]
            have h1 : |(F.coeff j : ℝ)| = ((F.coeff j).natAbs : ℝ) := by
              rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
            rw [h1]
            exact_mod_cast coeff_natAbs_le_polyHeight F j
          have hpow : ‖ξ ^ j - α ^ j‖ ≤ ‖ξ - α‖ * ((j : ℝ) * R ^ F.natDegree) := by
            cases j with
            | zero => simp
            | succ m =>
              have hfac : ξ ^ (m + 1) - α ^ (m + 1) =
                  (ξ - α) * ∑ i ∈ Finset.range (m + 1), ξ ^ i * α ^ (m - i) := by
                rw [mul_comm]
                simpa [Nat.add_sub_cancel] using (geom_sum₂_mul ξ α (m + 1)).symm
              rw [hfac, norm_mul]
              gcongr
              calc
                ‖∑ i ∈ Finset.range (m + 1), ξ ^ i * α ^ (m - i)‖
                    ≤ ∑ i ∈ Finset.range (m + 1), ‖ξ ^ i * α ^ (m - i)‖ := norm_sum_le _ _
                _ ≤ ∑ _i ∈ Finset.range (m + 1), R ^ F.natDegree := by
                      refine Finset.sum_le_sum fun i hi => ?_
                      rw [norm_mul, norm_pow, norm_pow]
                      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                      calc
                        ‖ξ‖ ^ i * ‖α‖ ^ (m - i) ≤ R ^ i * R ^ (m - i) := by gcongr
                        _ = R ^ (i + (m - i)) := (pow_add R i (m - i)).symm
                        _ = R ^ m := by rw [Nat.add_sub_of_le him]
                        _ ≤ R ^ F.natDegree := pow_le_pow_right₀ hR1 (Nat.le_of_succ_le hjle)
                _ = ((m + 1 : ℕ) : ℝ) * R ^ F.natDegree := by simp
          exact mul_le_mul hc hpow (norm_nonneg _) (Nat.cast_nonneg _)
    _ ≤ ∑ _j ∈ Finset.range (F.natDegree + 1),
          (polyHeight F : ℝ) * (‖ξ - α‖ * ((F.natDegree + 1 : ℝ) * R ^ F.natDegree)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjlt : (j : ℝ) ≤ (F.natDegree + 1 : ℝ) := by
            exact_mod_cast le_of_lt (Finset.mem_range.mp hj)
          gcongr
    _ = ‖ξ - α‖ * ((F.natDegree + 1 : ℝ) * (F.natDegree + 1 : ℝ) *
          R ^ F.natDegree * (polyHeight F : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring

theorem mahlerW_lt_top_of_measure (ζ : ℂ) (n : ℕ) (c C : ℝ) (hc : 0 < c) (_hC : 0 ≤ C)
    (h : ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
      c * (polyHeight P : ℝ) ^ (-C) ≤ ‖Polynomial.aeval ζ P‖) :
    mahlerW ζ n < ⊤ := by
  have hle : mahlerW ζ n ≤ ((C + 1 : ℝ) : EReal) := by
    apply sSup_le
    rintro x ⟨w, rfl, hinf⟩
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    set B : ℕ := Nat.ceil c⁻¹
    have hsub :
        { P : Polynomial ℤ | P ≠ 0 ∧ P.natDegree ≤ n ∧
          0 < ‖Polynomial.aeval ζ P‖ ∧
          ‖Polynomial.aeval ζ P‖ < (polyHeight P : ℝ) ^ (-w) } ⊆
        { P : Polynomial ℤ | P.natDegree ≤ n ∧ polyHeight P ≤ B } := by
      intro P ⟨hPne, hdeg, _, hltP⟩
      refine ⟨hdeg, ?_⟩
      have hHpos : (1 : ℝ) ≤ (polyHeight P : ℝ) := by
        exact_mod_cast polyHeight_pos_of_ne_zero hPne
      have hHpos0 : (0 : ℝ) < (polyHeight P : ℝ) := lt_of_lt_of_le zero_lt_one hHpos
      have h1 : c * (polyHeight P : ℝ) ^ (-C) < (polyHeight P : ℝ) ^ (-w) :=
        lt_of_le_of_lt (h P hPne hdeg) hltP
      have hpow_pos : (0 : ℝ) < (polyHeight P : ℝ) ^ w := Real.rpow_pos_of_pos hHpos0 w
      have h2 : (polyHeight P : ℝ) ^ (w - C) < c⁻¹ := by
        have hmul : c * (polyHeight P : ℝ) ^ (w - C) < 1 := by
          have : c * (polyHeight P : ℝ) ^ (-C) * (polyHeight P : ℝ) ^ w <
              (polyHeight P : ℝ) ^ (-w) * (polyHeight P : ℝ) ^ w :=
            mul_lt_mul_of_pos_right h1 hpow_pos
          rw [mul_assoc, ← Real.rpow_add hHpos0, ← Real.rpow_add hHpos0] at this
          simpa [sub_eq_add_neg, add_comm] using this
        have := mul_lt_mul_of_pos_left hmul (inv_pos.mpr hc)
        simpa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc)] using this
      have h3 : (polyHeight P : ℝ) ≤ (polyHeight P : ℝ) ^ (w - C) := by
        calc
          (polyHeight P : ℝ) = (polyHeight P : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (polyHeight P : ℝ) ^ (w - C) := Real.rpow_le_rpow_of_exponent_le hHpos (by linarith)
      have h4 : (polyHeight P : ℝ) ≤ (B : ℝ) :=
        le_trans (le_of_lt (lt_of_le_of_lt h3 h2)) (Nat.le_ceil c⁻¹)
      exact_mod_cast h4
    exact hinf ((finite_poly_natDegree_le_polyHeight_le n B).subset hsub)
  exact lt_of_le_of_lt hle (EReal.coe_lt_top (C + 1))

theorem padicMahlerW_lt_top_of_measure (p : ℕ) [Fact p.Prime] (ξ : ℚ_[p]) (n : ℕ)
    (c C : ℝ) (hc : 0 < c) (_hC : 0 ≤ C)
    (h : ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
      c * (polyHeight P : ℝ) ^ (-C) ≤ ‖Polynomial.aeval ξ P‖) :
    padicMahlerW p ξ n < ⊤ := by
  have hle : padicMahlerW p ξ n ≤ ((C : ℝ) : EReal) := by
    apply sSup_le
    rintro x ⟨w, rfl, hinf⟩
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    set B : ℕ := Nat.ceil c⁻¹
    have hsub :
        { P : Polynomial ℤ | P ≠ 0 ∧ P.natDegree ≤ n ∧
          0 < ‖Polynomial.aeval ξ P‖ ∧
          ‖Polynomial.aeval ξ P‖ < (polyHeight P : ℝ) ^ (-w - 1) } ⊆
        { P : Polynomial ℤ | P.natDegree ≤ n ∧ polyHeight P ≤ B } := by
      intro P ⟨hPne, hdeg, _, hltP⟩
      refine ⟨hdeg, ?_⟩
      have hHpos : (1 : ℝ) ≤ (polyHeight P : ℝ) := by
        exact_mod_cast polyHeight_pos_of_ne_zero hPne
      have hHpos0 : (0 : ℝ) < (polyHeight P : ℝ) := lt_of_lt_of_le zero_lt_one hHpos
      have h1 : c * (polyHeight P : ℝ) ^ (-C) < (polyHeight P : ℝ) ^ (-w - 1) :=
        lt_of_le_of_lt (h P hPne hdeg) hltP
      have hpow_pos : (0 : ℝ) < (polyHeight P : ℝ) ^ (w + 1) :=
        Real.rpow_pos_of_pos hHpos0 (w + 1)
      have h2 : (polyHeight P : ℝ) ^ (w + 1 - C) < c⁻¹ := by
        have hmul : c * (polyHeight P : ℝ) ^ (w + 1 - C) < 1 := by
          have : c * (polyHeight P : ℝ) ^ (-C) * (polyHeight P : ℝ) ^ (w + 1) <
              (polyHeight P : ℝ) ^ (-w - 1) * (polyHeight P : ℝ) ^ (w + 1) :=
            mul_lt_mul_of_pos_right h1 hpow_pos
          rw [mul_assoc, ← Real.rpow_add hHpos0, ← Real.rpow_add hHpos0] at this
          have hzero : -w - 1 + (w + 1) = (0 : ℝ) := by ring
          have hexp : -C + (w + 1) = w + 1 - C := by ring
          rw [hzero, hexp, Real.rpow_zero] at this
          exact this
        have := mul_lt_mul_of_pos_left hmul (inv_pos.mpr hc)
        simpa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc)] using this
      have h3 : (polyHeight P : ℝ) ≤ (polyHeight P : ℝ) ^ (w + 1 - C) := by
        calc
          (polyHeight P : ℝ) = (polyHeight P : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (polyHeight P : ℝ) ^ (w + 1 - C) :=
            Real.rpow_le_rpow_of_exponent_le hHpos (by linarith)
      have h4 : (polyHeight P : ℝ) ≤ (B : ℝ) :=
        le_trans (le_of_lt (lt_of_le_of_lt h3 h2)) (Nat.le_ceil c⁻¹)
      exact_mod_cast h4
    exact hinf ((finite_poly_natDegree_le_polyHeight_le n B).subset hsub)
  exact lt_of_le_of_lt hle (EReal.coe_lt_top C)

private lemma finite_roots_in_field {K : Type*} [Field K] [CharZero K]
    (F : Polynomial ℤ) (hF : F ≠ 0) :
    { α : K | Polynomial.aeval α F = 0 }.Finite := by
  classical
  have hmap : F.map (Int.castRingHom K) ≠ 0 := by
    intro h0
    apply hF
    ext j
    have := congrArg (fun p : Polynomial K => p.coeff j) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at this
    exact Int.cast_eq_zero.mp this
  refine (F.map (Int.castRingHom K)).roots.toFinset.finite_toSet.subset ?_
  intro α hα
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap, Polynomial.IsRoot.def]
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hα

private lemma mahlerW_nonneg_of_pos (ξ : ℝ) {d : ℕ} (hd : 1 ≤ d)
    (htrans : ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ d → Polynomial.aeval (ξ : ℂ) P ≠ 0) :
    (0 : EReal) ≤ mahlerW (ξ : ℂ) d := by
  have hneg : ∀ w : ℝ, w < 0 → ((w : ℝ) : EReal) ≤ mahlerW (ξ : ℂ) d := by
    intro w hw
    apply le_sSup
    refine ⟨w, rfl, ?_⟩
    let f : ℕ → Polynomial ℤ := fun k =>
      Polynomial.C ((k + 2 : ℕ) : ℤ) * Polynomial.X - Polynomial.C ⌊((k + 2 : ℕ) : ℝ) * ξ⌋
    have hf_coeff1 : ∀ k, (f k).coeff 1 = ((k + 2 : ℕ) : ℤ) := by
      intro k
      dsimp [f]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp
    have hinj : Function.Injective f := by
      intro k₁ k₂ h
      have := congrArg (fun P : Polynomial ℤ => P.coeff 1) h
      rw [hf_coeff1, hf_coeff1] at this
      omega
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨k, rfl⟩
    have hk2 : (2 : ℕ) ≤ k + 2 := by omega
    have hPne : f k ≠ 0 := by
      intro h0
      have := congrArg (fun P : Polynomial ℤ => P.coeff 1) h0
      rw [hf_coeff1, Polynomial.coeff_zero] at this
      omega
    have hdeg : (f k).natDegree ≤ d := by
      have h1 : (f k).natDegree ≤ 1 := by
        dsimp [f]
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
        · rw [Polynomial.natDegree_C]
          exact Nat.zero_le 1
      exact le_trans h1 hd
    have hne : Polynomial.aeval (ξ : ℂ) (f k) ≠ 0 := htrans (f k) hPne hdeg
    have hpos : 0 < ‖Polynomial.aeval (ξ : ℂ) (f k)‖ := norm_pos_iff.mpr hne
    have hval : ‖Polynomial.aeval (ξ : ℂ) (f k)‖ < 1 := by
      have heq : Polynomial.aeval (ξ : ℂ) (f k) =
          (((Int.fract (((k + 2 : ℕ) : ℝ) * ξ)) : ℝ) : ℂ) := by
        dsimp [f]
        rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X,
          Int.fract, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast,
          Complex.ofReal_intCast]
        simp [eq_intCast]
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (Int.fract_nonneg _)]
      exact Int.fract_lt_one _
    have hH : (2 : ℝ) ≤ (polyHeight (f k) : ℝ) := by
      have hc1 : k + 2 ≤ polyHeight (f k) := by
        have := coeff_natAbs_le_polyHeight (f k) 1
        rw [hf_coeff1, Int.natAbs_natCast] at this
        exact this
      exact_mod_cast le_trans hk2 hc1
    have hpow : (1 : ℝ) < (polyHeight (f k) : ℝ) ^ (-w) :=
      Real.one_lt_rpow (by linarith) (by linarith)
    exact ⟨hPne, hdeg, hpos, lt_trans hval hpow⟩
  by_contra hlt
  have hlt' : mahlerW (ξ : ℂ) d < (0 : EReal) := not_le.mp hlt
  cases hM : mahlerW (ξ : ℂ) d with
  | bot =>
    have := hneg (-1) (by norm_num)
    rw [hM] at this
    exact absurd this (by decide)
  | top =>
    rw [hM] at hlt'
    exact absurd hlt' (by simp)
  | coe r =>
    rw [hM] at hlt'
    have hr : r < 0 := EReal.coe_lt_coe_iff.mp hlt'
    have := hneg (r / 2) (by linarith)
    rw [hM, EReal.coe_le_coe_iff] at this
    linarith

theorem koksmaWStar_le_mahlerW (ξ : ℝ) (d : ℕ)
    (htrans : ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ d →
      Polynomial.aeval (ξ : ℂ) P ≠ 0) :
    koksmaWStar (ξ : ℂ) d ≤ mahlerW (ξ : ℂ) d := by
  by_cases hd : d = 0
  · subst hd
    apply sSup_le
    rintro x ⟨w, rfl, hinf⟩
    exfalso
    have hempty :
        { α : ℂ | ∃ F : Polynomial ℤ, IsPrimitiveMinimalPolyC F α ∧ F.natDegree ≤ 0 ∧
          0 < ‖(ξ : ℂ) - α‖ ∧ ‖(ξ : ℂ) - α‖ < (polyHeight F : ℝ) ^ (-w - 1) } = ∅ := by
      ext α
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      rintro F ⟨⟨hirr, _, _, haeval⟩, hdeg0, _, _⟩
      have hFne : F ≠ 0 := hirr.ne_zero
      have hFconst : F = Polynomial.C (F.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg0)
      have hc0 : F.coeff 0 ≠ 0 := by
        intro h0
        apply hFne
        rw [hFconst, h0, map_zero]
      rw [hFconst, Polynomial.aeval_C, eq_intCast, Int.cast_eq_zero] at haeval
      exact hc0 haeval
    rw [hempty] at hinf
    exact hinf Set.finite_empty
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
  apply sSup_le
  rintro x ⟨w, rfl, hinf⟩
  by_cases hw : w ≤ 0
  · exact le_trans (EReal.coe_le_coe_iff.mpr hw) (mahlerW_nonneg_of_pos ξ hd1 htrans)
  push Not at hw
  have heps : ∀ ε : ℝ, 0 < ε → ((w - ε : ℝ) : EReal) ≤ mahlerW (ξ : ℂ) d := by
    intro ε hε
    apply le_sSup
    refine ⟨w - ε, rfl, ?_⟩
    set S_α := { α : ℂ | ∃ F : Polynomial ℤ, IsPrimitiveMinimalPolyC F α ∧ F.natDegree ≤ d ∧
      0 < ‖(ξ : ℂ) - α‖ ∧ ‖(ξ : ℂ) - α‖ < (polyHeight F : ℝ) ^ (-w - 1) }
    set R : ℝ := max 1 (‖(ξ : ℂ)‖ + 1)
    have hR1 : (1 : ℝ) ≤ R := le_max_left _ _
    set C0 : ℝ := (d + 1 : ℝ) * (d + 1 : ℝ) * R ^ d
    have hC0pos : 0 < C0 := by positivity
    set B0 : ℕ := Nat.ceil (C0 ^ (1 / ε)) + 1
    set S_small := { P : Polynomial ℤ | P ≠ 0 ∧ P.natDegree ≤ d ∧ polyHeight P ≤ B0 }
    set S_F := { P : Polynomial ℤ | P ≠ 0 ∧ P.natDegree ≤ d ∧
      0 < ‖Polynomial.aeval (ξ : ℂ) P‖ ∧
      ‖Polynomial.aeval (ξ : ℂ) P‖ < (polyHeight P : ℝ) ^ (-(w - ε)) }
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have hsmall_fin : S_small.Finite :=
      (finite_poly_natDegree_le_polyHeight_le d B0).subset fun P hP => ⟨hP.2.1, hP.2.2⟩
    have hfin_union : (S_F ∪ S_small).Finite := hfin.union hsmall_fin
    have hbad_fin : (⋃ F ∈ S_F ∪ S_small, { α : ℂ | Polynomial.aeval α F = 0 }).Finite := by
      refine hfin_union.biUnion fun F hF => ?_
      have hF0 : F ≠ 0 := by
        rcases hF with h1 | h2
        · exact h1.1
        · exact h2.1
      exact finite_roots_in_field F hF0
    have hsub : S_α ⊆ ⋃ F ∈ S_F ∪ S_small, { α : ℂ | Polynomial.aeval α F = 0 } := by
      rintro α ⟨F, ⟨hirr, _, _, haeval⟩, hdeg, _, hdist⟩
      have hFne : F ≠ 0 := hirr.ne_zero
      rw [Set.mem_iUnion₂]
      by_cases hH : polyHeight F ≤ B0
      · exact ⟨F, Or.inr ⟨hFne, hdeg, hH⟩, haeval⟩
      · push Not at hH
        refine ⟨F, Or.inl ⟨hFne, hdeg, norm_pos_iff.mpr (htrans F hFne hdeg), ?_⟩, haeval⟩
        have hH1 : (1 : ℝ) ≤ (polyHeight F : ℝ) := by
          exact_mod_cast polyHeight_pos_of_ne_zero hFne
        have hH0 : (0 : ℝ) < (polyHeight F : ℝ) := lt_of_lt_of_le zero_lt_one hH1
        have hdist1 : ‖(ξ : ℂ) - α‖ < 1 := by
          calc
            ‖(ξ : ℂ) - α‖ < (polyHeight F : ℝ) ^ (-w - 1) := hdist
            _ ≤ (polyHeight F : ℝ) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
            _ = 1 := Real.rpow_zero _
        have hα_le : ‖α‖ ≤ R := by
          have htri : ‖α‖ ≤ ‖(ξ : ℂ)‖ + ‖(ξ : ℂ) - α‖ := by
            have := norm_sub_le (ξ : ℂ) ((ξ : ℂ) - α)
            simpa using this
          exact le_trans (by linarith) (le_max_right 1 (‖(ξ : ℂ)‖ + 1))
        have hmax_le : max 1 (max ‖(ξ : ℂ)‖ ‖α‖) ≤ R := by
          refine max_le hR1 (max_le ?_ hα_le)
          exact le_trans (by linarith) (le_max_right 1 (‖(ξ : ℂ)‖ + 1))
        have hC_le : (F.natDegree + 1 : ℝ) * (F.natDegree + 1 : ℝ) *
            (max 1 (max ‖(ξ : ℂ)‖ ‖α‖)) ^ F.natDegree ≤ C0 := by
          have hdegR : (F.natDegree : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdeg
          have hpow1 : (max 1 (max ‖(ξ : ℂ)‖ ‖α‖)) ^ F.natDegree ≤ R ^ F.natDegree :=
            pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hmax_le _
          have hpow2 : R ^ F.natDegree ≤ R ^ d := pow_le_pow_right₀ hR1 hdeg
          dsimp [C0]
          gcongr
          exact le_trans hpow1 hpow2
        have heval_le : ‖Polynomial.aeval (ξ : ℂ) F‖ ≤ ‖(ξ : ℂ) - α‖ * (C0 * (polyHeight F : ℝ)) := by
          have h1 := poly_eval_sub_norm_le_complex F (ξ : ℂ) α
          rw [haeval, sub_zero] at h1
          refine le_trans h1 ?_
          gcongr
        have hC0_lt : C0 < (polyHeight F : ℝ) ^ ε := by
          have hgt : C0 ^ (1 / ε) < (polyHeight F : ℝ) := by
            have hB : C0 ^ (1 / ε) ≤ (Nat.ceil (C0 ^ (1 / ε)) : ℝ) := Nat.le_ceil _
            have hHgt : (B0 : ℝ) < (polyHeight F : ℝ) := by exact_mod_cast hH
            dsimp [B0] at hHgt
            push_cast at hHgt
            linarith
          have hrp := Real.rpow_lt_rpow (Real.rpow_nonneg (le_of_lt hC0pos) _) hgt hε
          rw [← Real.rpow_mul (le_of_lt hC0pos), one_div_mul_cancel (ne_of_gt hε), Real.rpow_one] at hrp
          exact hrp
        calc
          ‖Polynomial.aeval (ξ : ℂ) F‖
              ≤ ‖(ξ : ℂ) - α‖ * (C0 * (polyHeight F : ℝ)) := heval_le
          _ < (polyHeight F : ℝ) ^ (-w - 1) * (C0 * (polyHeight F : ℝ)) := by
                exact mul_lt_mul_of_pos_right hdist (mul_pos hC0pos hH0)
          _ = C0 * ((polyHeight F : ℝ) ^ (-w - 1) * (polyHeight F : ℝ) ^ (1 : ℝ)) := by
                rw [Real.rpow_one]; ring
          _ = C0 * (polyHeight F : ℝ) ^ (-w) := by
                rw [← Real.rpow_add hH0]
                ring_nf
          _ < (polyHeight F : ℝ) ^ ε * (polyHeight F : ℝ) ^ (-w) := by
                exact mul_lt_mul_of_pos_right hC0_lt (Real.rpow_pos_of_pos hH0 _)
          _ = (polyHeight F : ℝ) ^ (-(w - ε)) := by
                rw [← Real.rpow_add hH0]
                ring_nf
    exact hinf (hbad_fin.subset hsub)
  cases hM : mahlerW (ξ : ℂ) d with
  | top => exact le_top
  | bot =>
    have := heps 1 one_pos
    rw [hM] at this
    exact absurd this (not_le.mpr (EReal.bot_lt_coe _))
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    have := heps ((w - r) / 2) (by linarith)
    rw [hM, EReal.coe_le_coe_iff] at this
    linarith

private lemma padicMahlerW_ge_neg_one_of_pos (p : ℕ) [Fact p.Prime] (ξ : ℤ_[p]) {d : ℕ}
    (hd : 1 ≤ d)
    (htrans : ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ d →
      Polynomial.aeval ((ξ : ℤ_[p]) : ℚ_[p]) P ≠ 0) :
    ((-1 : ℝ) : EReal) ≤ padicMahlerW p ((ξ : ℤ_[p]) : ℚ_[p]) d := by
  have hneg : ∀ w : ℝ, w < -1 → ((w : ℝ) : EReal) ≤ padicMahlerW p ((ξ : ℤ_[p]) : ℚ_[p]) d := by
    intro w hw
    apply le_sSup
    refine ⟨w, rfl, ?_⟩
    let f : ℕ → Polynomial ℤ := fun k => Polynomial.X - Polynomial.C ((k + 2 : ℕ) : ℤ)
    have hf_coeff0 : ∀ k, (f k).coeff 0 = -((k + 2 : ℕ) : ℤ) := by
      intro k
      dsimp [f]
      rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
      simp
    have hinj : Function.Injective f := by
      intro k₁ k₂ h
      have := congrArg (fun P : Polynomial ℤ => P.coeff 0) h
      rw [hf_coeff0, hf_coeff0] at this
      omega
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨k, rfl⟩
    have hPne : f k ≠ 0 := by
      intro h0
      have := congrArg (fun P : Polynomial ℤ => P.coeff 1) h0
      dsimp [f] at this
      rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C] at this
      simp at this
    have hdeg : (f k).natDegree ≤ d := by
      have h1 : (f k).natDegree ≤ 1 := by
        dsimp [f]
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · rw [Polynomial.natDegree_X]
        · rw [Polynomial.natDegree_C]; omega
      exact le_trans h1 hd
    have hne : Polynomial.aeval ((ξ : ℤ_[p]) : ℚ_[p]) (f k) ≠ 0 := htrans (f k) hPne hdeg
    have hpos : 0 < ‖Polynomial.aeval ((ξ : ℤ_[p]) : ℚ_[p]) (f k)‖ := norm_pos_iff.mpr hne
    have hval : ‖Polynomial.aeval ((ξ : ℤ_[p]) : ℚ_[p]) (f k)‖ ≤ 1 := by
      have heq : Polynomial.aeval ((ξ : ℤ_[p]) : ℚ_[p]) (f k) =
          (((ξ - ((k + 2 : ℕ) : ℤ_[p])) : ℤ_[p]) : ℚ_[p]) := by
        dsimp [f]
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
        push_cast
        rfl
      rw [heq]
      exact PadicInt.norm_le_one _
    have hH : (2 : ℝ) ≤ (polyHeight (f k) : ℝ) := by
      have hc0 : k + 2 ≤ polyHeight (f k) := by
        have := coeff_natAbs_le_polyHeight (f k) 0
        rw [hf_coeff0, Int.natAbs_neg, Int.natAbs_natCast] at this
        exact this
      exact_mod_cast le_trans (by omega : 2 ≤ k + 2) hc0
    have hpow : (1 : ℝ) < (polyHeight (f k) : ℝ) ^ (-w - 1) :=
      Real.one_lt_rpow (by linarith) (by linarith)
    exact ⟨hPne, hdeg, hpos, lt_of_le_of_lt hval hpow⟩
  by_contra hlt
  have hlt' : padicMahlerW p ((ξ : ℤ_[p]) : ℚ_[p]) d < ((-1 : ℝ) : EReal) := not_le.mp hlt
  cases hM : padicMahlerW p ((ξ : ℤ_[p]) : ℚ_[p]) d with
  | bot =>
    have := hneg (-2) (by norm_num)
    rw [hM] at this
    exact absurd this (by decide)
  | top =>
    rw [hM] at hlt'
    exact absurd hlt' (by simp)
  | coe r =>
    rw [hM] at hlt'
    have hr : r < -1 := EReal.coe_lt_coe_iff.mp hlt'
    have := hneg ((r - 1) / 2) (by linarith)
    rw [hM, EReal.coe_le_coe_iff] at this
    linarith

theorem padicKoksmaWStar_le_padicMahlerW (p : ℕ) [Fact p.Prime] (ξ : ℤ_[p]) (d : ℕ)
    (htrans : ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ d →
      Polynomial.aeval ((ξ : ℤ_[p]) : ℚ_[p]) P ≠ 0) :
    padicKoksmaWStar p ((ξ : ℤ_[p]) : ℚ_[p]) d ≤ padicMahlerW p ((ξ : ℤ_[p]) : ℚ_[p]) d := by
  by_cases hd : d = 0
  · subst hd
    apply sSup_le
    rintro x ⟨w, rfl, hinf⟩
    exfalso
    have hempty :
        { α : ℚ_[p] | ∃ F : Polynomial ℤ, IsPrimitiveMinimalPolyQp p F α ∧ F.natDegree ≤ 0 ∧
          0 < ‖((ξ : ℤ_[p]) : ℚ_[p]) - α‖ ∧
          ‖((ξ : ℤ_[p]) : ℚ_[p]) - α‖ < (polyHeight F : ℝ) ^ (-w - 1) } = ∅ := by
      ext α
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      rintro F ⟨⟨hirr, _, _, haeval⟩, hdeg0, _, _⟩
      have hFne : F ≠ 0 := hirr.ne_zero
      have hFconst : F = Polynomial.C (F.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg0)
      have hc0 : F.coeff 0 ≠ 0 := by
        intro h0
        apply hFne
        rw [hFconst, h0, map_zero]
      rw [hFconst, Polynomial.aeval_C, eq_intCast, Int.cast_eq_zero] at haeval
      exact hc0 haeval
    rw [hempty] at hinf
    exact hinf Set.finite_empty
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
  apply sSup_le
  rintro x ⟨w, rfl, hinf⟩
  by_cases hw : w ≤ -1
  · exact le_trans (EReal.coe_le_coe_iff.mpr hw) (padicMahlerW_ge_neg_one_of_pos p ξ hd1 htrans)
  push Not at hw
  apply le_sSup
  refine ⟨w, rfl, ?_⟩
  set S_α := { α : ℚ_[p] | ∃ F : Polynomial ℤ, IsPrimitiveMinimalPolyQp p F α ∧ F.natDegree ≤ d ∧
    0 < ‖((ξ : ℤ_[p]) : ℚ_[p]) - α‖ ∧
    ‖((ξ : ℤ_[p]) : ℚ_[p]) - α‖ < (polyHeight F : ℝ) ^ (-w - 1) }
  set S_F := { P : Polynomial ℤ | P ≠ 0 ∧ P.natDegree ≤ d ∧
    0 < ‖Polynomial.aeval ((ξ : ℤ_[p]) : ℚ_[p]) P‖ ∧
    ‖Polynomial.aeval ((ξ : ℤ_[p]) : ℚ_[p]) P‖ < (polyHeight P : ℝ) ^ (-w - 1) }
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have hbad_fin : (⋃ F ∈ S_F, { α : ℚ_[p] | Polynomial.aeval α F = 0 }).Finite :=
    hfin.biUnion fun F hF => finite_roots_in_field F hF.1
  have hsub : S_α ⊆ ⋃ F ∈ S_F, { α : ℚ_[p] | Polynomial.aeval α F = 0 } := by
    rintro α ⟨F, ⟨hirr, _, _, haeval⟩, hdeg, _, hdist⟩
    have hFne : F ≠ 0 := hirr.ne_zero
    rw [Set.mem_iUnion₂]
    refine ⟨F, ⟨hFne, hdeg, norm_pos_iff.mpr (htrans F hFne hdeg), ?_⟩, haeval⟩
    have hH1 : (1 : ℝ) ≤ (polyHeight F : ℝ) := by
      exact_mod_cast polyHeight_pos_of_ne_zero hFne
    have hdist1 : ‖((ξ : ℤ_[p]) : ℚ_[p]) - α‖ < 1 := by
      calc
        ‖((ξ : ℤ_[p]) : ℚ_[p]) - α‖ < (polyHeight F : ℝ) ^ (-w - 1) := hdist
        _ ≤ (polyHeight F : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
        _ = 1 := Real.rpow_zero _
    have hα1 : ‖α‖ ≤ 1 := by
      have heq : α = ((ξ : ℤ_[p]) : ℚ_[p]) + (-(((ξ : ℤ_[p]) : ℚ_[p]) - α)) := by ring
      rw [heq]
      exact le_trans (Padic.nonarchimedean _ _)
        (max_le (PadicInt.norm_le_one ξ) (by rw [norm_neg]; exact le_of_lt hdist1))
    let α' : ℤ_[p] := ⟨α, hα1⟩
    have hdist_poly : ‖Polynomial.aeval ξ F - Polynomial.aeval α' F‖ ≤ ‖ξ - α'‖ :=
      padic_polynomial_dist F ξ α'
    have hcoe_eval : ∀ z : ℤ_[p], ((Polynomial.aeval z F : ℤ_[p]) : ℚ_[p]) =
        Polynomial.aeval (z : ℚ_[p]) F := by
      intro z
      rw [Polynomial.aeval_def, Polynomial.aeval_def]
      exact Polynomial.hom_eval₂ F (Int.castRingHom ℤ_[p]) (PadicInt.subring p).subtype z
    have hnorm_eq : ‖Polynomial.aeval ((ξ : ℤ_[p]) : ℚ_[p]) F‖ =
        ‖Polynomial.aeval ξ F - Polynomial.aeval α' F‖ := by
      rw [PadicInt.norm_def, PadicInt.coe_sub, hcoe_eval ξ, hcoe_eval α']
      simp [α', haeval]
    have hnorm_sub : ‖ξ - α'‖ = ‖((ξ : ℤ_[p]) : ℚ_[p]) - α‖ := by
      rw [PadicInt.norm_def, PadicInt.coe_sub]
    rw [hnorm_eq]
    exact lt_of_le_of_lt (hnorm_sub ▸ hdist_poly) hdist
  exact hinf (hbad_fin.subset hsub)

/-! ## Part 2: Lemma 2.3 (Archimedean Dyadic Translates) -/

/-- The integer polynomial `m (q X - p)^d - (m + 1)` defining the dyadic translate `(p + η)/q`. -/
noncomputable def archTranslatePoly (d m : ℕ) (q : ℕ) (p_int : ℤ) : Polynomial ℤ :=
  (m : ℤ) • ((q : ℤ) • Polynomial.X - Polynomial.C p_int) ^ d - Polynomial.C ((m : ℤ) + 1)

/-- The real binomial root `η = (1 + 1/m)^{1/d}`. -/
noncomputable def realBinomRoot (d m : ℕ) : ℝ :=
  (1 + (1 : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / (d : ℝ))

private lemma reverse_reverse_of_coeff_zero_ne_zero {R : Type*} [Semiring R] {f : Polynomial R}
    (h0 : f.coeff 0 ≠ 0) : f.reverse.reverse = f := by
  have htrail : f.natTrailingDegree = 0 :=
    Nat.eq_zero_of_le_zero (Polynomial.natTrailingDegree_le_of_ne_zero h0)
  have hdeg : f.reverse.natDegree = f.natDegree := by
    rw [Polynomial.reverse_natDegree, htrail, Nat.sub_zero]
  ext j
  rw [Polynomial.coeff_reverse, hdeg, Polynomial.coeff_reverse, Polynomial.revAt_invol]

private lemma irreducible_reverse_of_coeff_zero_ne_zero {K : Type*} [Field K] {f : Polynomial K}
    (hf : Irreducible f) (h0 : f.coeff 0 ≠ 0) : Irreducible f.reverse := by
  have hf_ne : f ≠ 0 := hf.ne_zero
  have hrev_coeff0 : f.reverse.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_reverse]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have htrail_f : f.natTrailingDegree = 0 :=
    Nat.eq_zero_of_le_zero (Polynomial.natTrailingDegree_le_of_ne_zero h0)
  have hrev_deg : f.reverse.natDegree = f.natDegree := by
    rw [Polynomial.reverse_natDegree, htrail_f, Nat.sub_zero]
  have hrev_rev : f.reverse.reverse = f := reverse_reverse_of_coeff_zero_ne_zero h0
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg0 : f.reverse.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hfdeg0 : f.natDegree = 0 := by omega
    have hfu : IsUnit f := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hfdeg0]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr h0)
    exact hf.not_isUnit hfu
  · intro a b hab
    have ha0 : a.coeff 0 ≠ 0 := by
      intro h
      apply hrev_coeff0
      rw [hab, Polynomial.mul_coeff_zero, h, zero_mul]
    have hb0 : b.coeff 0 ≠ 0 := by
      intro h
      apply hrev_coeff0
      rw [hab, Polynomial.mul_coeff_zero, h, mul_zero]
    have hfab : f = a.reverse * b.reverse := by
      rw [← hrev_rev, hab, Polynomial.reverse_mul_of_domain]
    rcases hf.isUnit_or_isUnit hfab with hau | hbu
    · left
      have hda : a.reverse.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hau
      have hta : a.natTrailingDegree = 0 :=
        Nat.eq_zero_of_le_zero (Polynomial.natTrailingDegree_le_of_ne_zero ha0)
      have hda' : a.natDegree = 0 := by
        have := Polynomial.reverse_natDegree a
        omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hda']
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha0)
    · right
      have hdb : b.reverse.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hbu
      have htb : b.natTrailingDegree = 0 :=
        Nat.eq_zero_of_le_zero (Polynomial.natTrailingDegree_le_of_ne_zero hb0)
      have hdb' : b.natDegree = 0 := by
        have := Polynomial.reverse_natDegree b
        omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdb']
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb0)

private noncomputable def affinePolyEquiv {K : Type*} [Field K] (q : K) (hq : q ≠ 0) (p_val : K) :
    Polynomial K ≃+* Polynomial K where
  toFun P := P.comp (Polynomial.C q * Polynomial.X - Polynomial.C p_val)
  invFun P := P.comp (Polynomial.C q⁻¹ * Polynomial.X + Polynomial.C (p_val * q⁻¹))
  left_inv P := by
    dsimp only
    rw [Polynomial.comp_assoc]
    have hlin : (Polynomial.C q * Polynomial.X - Polynomial.C p_val).comp
        (Polynomial.C q⁻¹ * Polynomial.X + Polynomial.C (p_val * q⁻¹)) = Polynomial.X := by
      have hqp : q * (p_val * q⁻¹) = p_val := by
        rw [← mul_assoc, mul_comm q p_val, mul_assoc, mul_inv_cancel₀ hq, mul_one]
      simp [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
        mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hq]
      rw [mul_assoc, hqp, add_sub_cancel_right]
    rw [hlin, Polynomial.comp_X]
  right_inv P := by
    dsimp only
    rw [Polynomial.comp_assoc]
    have hlin : (Polynomial.C q⁻¹ * Polynomial.X + Polynomial.C (p_val * q⁻¹)).comp
        (Polynomial.C q * Polynomial.X - Polynomial.C p_val) = Polynomial.X := by
      simp [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
        mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hq, mul_comm q⁻¹ p_val]
    rw [hlin, Polynomial.comp_X]
  map_mul' P Q := by rw [Polynomial.mul_comp]
  map_add' P Q := by rw [Polynomial.add_comp]

private lemma linear_pow_coeff {R : Type*} [CommRing R] (a b : R) (d j : ℕ) :
    ((Polynomial.C a * Polynomial.X - Polynomial.C b) ^ d).coeff j =
      if j ≤ d then (d.choose j : R) * a ^ j * (-b) ^ (d - j) else 0 := by
  have hexp : (Polynomial.C a * Polynomial.X - Polynomial.C b) ^ d =
      ∑ i ∈ Finset.range (d + 1),
        Polynomial.C ((d.choose i : R) * a ^ i * (-b) ^ (d - i)) * Polynomial.X ^ i := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← map_pow, ← map_neg, ← map_pow]
    simp only [map_mul, map_natCast]
    ring
  rw [hexp, Polynomial.finsetSum_coeff]
  by_cases hj : j ≤ d
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · rw [Polynomial.coeff_C_mul_X_pow]; simp
    · intro i _ hij
      rw [Polynomial.coeff_C_mul_X_pow]
      simp [Ne.symm hij]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hij : j ≠ i := by
      intro heq
      subst heq
      exact hj (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    rw [Polynomial.coeff_C_mul_X_pow]
    simp [hij]

theorem lemma_2_3 {d m e : ℕ} {p_int : ℤ}
    (hd : 2 ≤ d) (hm : m % 4 = 2) (he : 1 ≤ e)
    (hp0 : 0 ≤ p_int) (hp1 : p_int ≤ 2 * (2 ^ e : ℤ)) :
    let F := archTranslatePoly d m (2 ^ e) p_int
    F.natDegree = d ∧
    0 < F.leadingCoeff ∧
    F.leadingCoeff = (m : ℤ) * (2 ^ e : ℤ) ^ d ∧
    Irreducible F ∧
    F.IsPrimitive ∧
    IsPrimitiveMinimalPolyC F (((p_int : ℝ) + realBinomRoot d m) / (2 ^ e : ℝ) : ℂ) ∧
    m * (2 ^ e) ^ d ≤ polyHeight F ∧
    polyHeight F ≤ 2 * m * (4 * 2 ^ e) ^ d := by
  intro F
  have hm2 : 2 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hq2 : 2 ≤ 2 ^ e := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hF_eq : F = Polynomial.C (m : ℤ) * (Polynomial.C (2 ^ e : ℤ) * Polynomial.X - Polynomial.C p_int) ^ d -
      Polynomial.C ((m : ℤ) + 1) := by
    simp [F, archTranslatePoly, Polynomial.smul_eq_C_mul]
  have hF_coeff : ∀ j, F.coeff j =
      (if j ≤ d then (m : ℤ) * (d.choose j : ℤ) * (2 ^ e : ℤ) ^ j * (-p_int) ^ (d - j) else 0) -
      (if j = 0 then (m : ℤ) + 1 else 0) := by
    intro j
    rw [hF_eq, Polynomial.coeff_sub, Polynomial.coeff_C_mul, linear_pow_coeff, Polynomial.coeff_C]
    split_ifs <;> ring
  have hcoeff_d : F.coeff d = (m : ℤ) * (2 ^ e : ℤ) ^ d := by
    rw [hF_coeff d]
    simp [show d ≠ 0 by omega]
  have hcoeff_gt : ∀ j, d < j → F.coeff j = 0 := by
    intro j hj
    rw [hF_coeff j]
    simp [not_le.mpr hj, show j ≠ 0 by omega]
  have hdeg : F.natDegree = d := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      exact hcoeff_gt
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hcoeff_d]
      positivity
  have hlead : F.leadingCoeff = (m : ℤ) * (2 ^ e : ℤ) ^ d := by
    rw [Polynomial.leadingCoeff, hdeg, hcoeff_d]
  have hlead_pos : 0 < F.leadingCoeff := by
    rw [hlead]
    positivity
  -- Primitivity
  have hprim : F.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    by_contra hnu
    have hr_abs : r.natAbs ≠ 1 := by
      intro h1
      exact hnu (Int.isUnit_iff_natAbs_eq.mpr h1)
    obtain ⟨pr, hpr_prime, hpr_dvd⟩ := Nat.exists_prime_and_dvd hr_abs
    have hpr_dvd_r : (pr : ℤ) ∣ r := Int.natCast_dvd.mpr hpr_dvd
    have hrc : ∀ j, r ∣ F.coeff j := by
      intro j
      rcases hr with ⟨Q, hQ⟩
      exact ⟨Q.coeff j, by rw [hQ, Polynomial.coeff_C_mul]⟩
    have hpr_d : (pr : ℤ) ∣ (m : ℤ) * (2 ^ e : ℤ) ^ d :=
      dvd_trans hpr_dvd_r (hcoeff_d ▸ hrc d)
    have hpr_m : pr ∣ m := by
      have hnat : pr ∣ m * (2 ^ e) ^ d := by
        exact_mod_cast hpr_d
      rcases hpr_prime.dvd_mul.mp hnat with h1 | h2
      · exact h1
      · have hpr2 : pr ∣ 2 := hpr_prime.dvd_of_dvd_pow (hpr_prime.dvd_of_dvd_pow h2)
        have heq2 : pr = 2 := (Nat.prime_dvd_prime_iff_eq hpr_prime Nat.prime_two).mp hpr2
        subst heq2
        omega
    have hpr_0 : (pr : ℤ) ∣ F.coeff 0 := dvd_trans hpr_dvd_r (hrc 0)
    have hF0 : F.coeff 0 = (m : ℤ) * ((-p_int) ^ d - 1) - 1 := by
      rw [hF_coeff 0]
      simp; ring
    rw [hF0] at hpr_0
    have hpr_mZ : (pr : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpr_m
    have hpr_one : (pr : ℤ) ∣ 1 := by
      have hsub := dvd_sub (dvd_mul_of_dvd_left hpr_mZ ((-p_int) ^ d - 1)) hpr_0
      simpa using hsub
    have hpr_one_nat : pr ∣ 1 := Int.natCast_dvd_natCast.mp hpr_one
    exact hpr_prime.not_dvd_one hpr_one_nat
  -- Irreducibility via Eisenstein on G(Y) = (m + 1) Y^d - m
  have hirr : Irreducible F := by
    let G : Polynomial ℤ := Polynomial.C ((m : ℤ) + 1) * Polynomial.X ^ d - Polynomial.C (m : ℤ)
    have hG_coeff : ∀ j, G.coeff j =
        (if j = d then (m : ℤ) + 1 else 0) - (if j = 0 then (m : ℤ) else 0) := by
      intro j
      dsimp [G]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
    have hG_deg : G.natDegree = d := by
      apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro j hj
        rw [hG_coeff j]
        simp [show j ≠ d by omega, show j ≠ 0 by omega]
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [hG_coeff d]
        simp [show d ≠ 0 by omega]
        omega
    have hG_ne : G ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hG_deg
      omega
    have hG_lead : G.leadingCoeff = (m : ℤ) + 1 := by
      rw [Polynomial.leadingCoeff, hG_deg, hG_coeff d]
      simp [show d ≠ 0 by omega]
    have hG_c0 : G.coeff 0 = -(m : ℤ) := by
      rw [hG_coeff 0]
      simp [show (0 : ℕ) ≠ d by omega]
    have hG_prim : G.IsPrimitive := by
      rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
      intro r hr
      rcases hr with ⟨Q, hQ⟩
      have hd_dvd : r ∣ (m : ℤ) + 1 := by
        refine ⟨Q.coeff d, ?_⟩
        have := congrArg (fun P : Polynomial ℤ => P.coeff d) hQ
        rw [Polynomial.coeff_C_mul, hG_coeff d] at this
        simpa [show d ≠ 0 by omega] using this
      have h0_dvd : r ∣ -(m : ℤ) := by
        refine ⟨Q.coeff 0, ?_⟩
        have := congrArg (fun P : Polynomial ℤ => P.coeff 0) hQ
        rw [Polynomial.coeff_C_mul, hG_c0] at this
        exact this
      have h1_dvd : r ∣ 1 := by
        have := dvd_add hd_dvd h0_dvd
        simpa using this
      exact isUnit_of_dvd_one h1_dvd
    have hG_irr : Irreducible G := by
      have hP_prime : (Ideal.span {(2 : ℤ)}).IsPrime :=
        (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
      refine Polynomial.irreducible_of_eisenstein_criterion hP_prime ?_ ?_ ?_ ?_ hG_prim
      · rw [hG_lead, Ideal.mem_span_singleton]
        omega
      · intro n hn
        have hnd : n < d := by
          rw [Polynomial.degree_eq_natDegree hG_ne, hG_deg] at hn
          exact_mod_cast hn
        rw [hG_coeff n, Ideal.mem_span_singleton]
        split_ifs
        · omega
        · omega
        · omega
        · simp
      · rw [Polynomial.degree_eq_natDegree hG_ne, hG_deg]
        exact_mod_cast (by omega : 0 < d)
      · rw [hG_c0, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        omega
    have hGQ_irr : Irreducible (G.map (Int.castRingHom ℚ)) :=
      (hG_prim.irreducible_iff_irreducible_map_fraction_map).mp hG_irr
    have hGQ_c0 : (G.map (Int.castRingHom ℚ)).coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_map, hG_c0]
      simp only [eq_intCast, Int.cast_neg, Int.cast_natCast]
      exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    have hGQ_rev_irr : Irreducible (G.map (Int.castRingHom ℚ)).reverse :=
      irreducible_reverse_of_coeff_zero_ne_zero hGQ_irr hGQ_c0
    let HQ : Polynomial ℚ := Polynomial.C (m : ℚ) * Polynomial.X ^ d - Polynomial.C ((m : ℚ) + 1)
    have hrev_eq : (G.map (Int.castRingHom ℚ)).reverse = -HQ := by
      have hGQ_deg : (G.map (Int.castRingHom ℚ)).natDegree = d := by
        rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hG_deg]
      ext j
      by_cases hj : j ≤ d
      · rw [Polynomial.coeff_reverse, hGQ_deg, Polynomial.revAt_le hj,
          Polynomial.coeff_map, hG_coeff (d - j)]
        simp only [HQ, Polynomial.coeff_neg, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
          Polynomial.coeff_C, eq_intCast]
        by_cases hj0 : j = 0
        · subst hj0
          simp [show d ≠ 0 by omega, show (0 : ℕ) ≠ d by omega]
        · by_cases hjd : j = d
          · rw [hjd, Nat.sub_self]
            simp [show d ≠ 0 by omega, show (0 : ℕ) ≠ d by omega]
          · have h1 : d - j ≠ d := by omega
            have h2 : d - j ≠ 0 := by omega
            simp [hj0, hjd, h1, h2]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt]
        · simp only [HQ, Polynomial.coeff_neg, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C]
          simp [show j ≠ d by omega, show j ≠ 0 by omega]
        · exact lt_of_le_of_lt (Polynomial.reverse_natDegree_le _) (by rw [hGQ_deg]; omega)
    have hHQ_irr : Irreducible HQ := by
      rw [hrev_eq] at hGQ_rev_irr
      have hneg : (-1 : Polynomial ℚ) * HQ = -HQ := by ring
      have hass : Associated HQ (-HQ) := by
        rw [← hneg]
        exact (associated_unit_mul_left HQ (-1) isUnit_one.neg).symm
      exact hass.symm.irreducible hGQ_rev_irr
    have hFQ_eq : F.map (Int.castRingHom ℚ) =
        affinePolyEquiv ((2 ^ e : ℕ) : ℚ) (by positivity) (p_int : ℚ) HQ := by
      rw [hF_eq]
      dsimp [HQ, affinePolyEquiv]
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
        Polynomial.map_C, Polynomial.map_X]
      rw [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp,
        Polynomial.C_comp, Polynomial.X_comp]
      simp
    have hFQ_irr : Irreducible (F.map (Int.castRingHom ℚ)) := by
      rw [hFQ_eq]
      exact (MulEquiv.irreducible_iff
        (affinePolyEquiv ((2 ^ e : ℕ) : ℚ) (by positivity) (p_int : ℚ)).toMulEquiv).mpr hHQ_irr
    exact (hprim.irreducible_iff_irreducible_map_fraction_map).mpr hFQ_irr
  -- Root verification
  have hroot : Polynomial.aeval (((p_int : ℝ) + realBinomRoot d m) / (2 ^ e : ℝ) : ℂ) F = 0 := by
    have hreal : Polynomial.aeval (((p_int : ℝ) + realBinomRoot d m) / (2 ^ e : ℝ)) F = 0 := by
      rw [hF_eq]
      rw [map_sub, map_mul, map_pow, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_C,
        Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X]
      have hlin : ((2 ^ e : ℤ) : ℝ) * (((p_int : ℝ) + realBinomRoot d m) / (2 ^ e : ℝ)) -
          (p_int : ℝ) = realBinomRoot d m := by
        push_cast
        field_simp
        ring
      simp only [eq_intCast]
      rw [hlin]
      have hbase : 0 ≤ 1 + (1 : ℝ) / (m : ℝ) := by positivity
      have hpow : (realBinomRoot d m) ^ d = 1 + (1 : ℝ) / (m : ℝ) := by
        dsimp [realBinomRoot]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
        have hdR : (d : ℝ) ≠ 0 := by positivity
        rw [one_div_mul_cancel hdR, Real.rpow_one]
      rw [hpow]
      have hmR : (m : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    have hcast : Complex.ofRealHom (Polynomial.aeval (((p_int : ℝ) + realBinomRoot d m) / (2 ^ e : ℝ)) F) = 0 := by
      rw [hreal, map_zero]
    rw [← hcast, Polynomial.aeval_def, Polynomial.aeval_def]
    simp
  have hmin : IsPrimitiveMinimalPolyC F (((p_int : ℝ) + realBinomRoot d m) / (2 ^ e : ℝ) : ℂ) :=
    ⟨hirr, hprim, hlead_pos, hroot⟩
  -- Height lower bound
  have hH_lo : m * (2 ^ e) ^ d ≤ polyHeight F := by
    have h1 := coeff_natAbs_le_polyHeight F d
    rw [hcoeff_d] at h1
    have habs : ((m : ℤ) * (2 ^ e : ℤ) ^ d).natAbs = m * (2 ^ e) ^ d := by
      have : (m : ℤ) * (2 ^ e : ℤ) ^ d = ((m * (2 ^ e) ^ d : ℕ) : ℤ) := by push_cast; rfl
      rw [this, Int.natAbs_natCast]
    rwa [habs] at h1
  -- Height upper bound
  have hH_hi : polyHeight F ≤ 2 * m * (4 * 2 ^ e) ^ d := by
    rw [polyHeight_le_iff]
    intro j
    by_cases hjd : j ≤ d
    · have hp_abs : p_int.natAbs ≤ 2 * 2 ^ e := by
        have h1 : (p_int.natAbs : ℤ) = p_int := Int.natAbs_of_nonneg hp0
        have h2 : (p_int.natAbs : ℤ) ≤ ((2 * 2 ^ e : ℕ) : ℤ) := by
          rw [h1]; push_cast; exact hp1
        exact_mod_cast h2
      have hterm : m * d.choose j * (2 ^ e) ^ j * p_int.natAbs ^ (d - j) ≤ m * (4 * 2 ^ e) ^ d := by
        have hch : d.choose j ≤ 2 ^ d := le_of_lt (Nat.choose_lt_two_pow d j (by omega))
        have hqp : (2 ^ e) ^ j * p_int.natAbs ^ (d - j) ≤ (2 * 2 ^ e) ^ d := by
          calc
            (2 ^ e) ^ j * p_int.natAbs ^ (d - j)
                ≤ (2 * 2 ^ e) ^ j * (2 * 2 ^ e) ^ (d - j) := by
                  gcongr
                  omega
            _ = (2 * 2 ^ e) ^ (j + (d - j)) := (pow_add _ _ _).symm
            _ = (2 * 2 ^ e) ^ d := by rw [Nat.add_sub_of_le hjd]
        calc
          m * d.choose j * (2 ^ e) ^ j * p_int.natAbs ^ (d - j)
              = m * (d.choose j * ((2 ^ e) ^ j * p_int.natAbs ^ (d - j))) := by ring
          _ ≤ m * (2 ^ d * (2 * 2 ^ e) ^ d) := by gcongr
          _ = m * (2 * (2 * 2 ^ e)) ^ d := by rw [← mul_pow]
          _ = m * (4 * 2 ^ e) ^ d := by ring
      by_cases hj0 : j = 0
      · subst hj0
        rw [hF_coeff 0]
        simp only [Nat.zero_le, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, mul_one,
          pow_zero, Nat.sub_zero]
        have htri : ((m : ℤ) * (-p_int) ^ d - ((m : ℤ) + 1)).natAbs ≤
            ((m : ℤ) * (-p_int) ^ d).natAbs + ((m : ℤ) + 1).natAbs := Int.natAbs_sub_le _ _
        have hfirst : ((m : ℤ) * (-p_int) ^ d).natAbs =
            m * d.choose 0 * (2 ^ e) ^ 0 * p_int.natAbs ^ (d - 0) := by
          simp [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg]
        have hsecond : ((m : ℤ) + 1).natAbs = m + 1 := by omega
        have hm1 : m + 1 ≤ m * (4 * 2 ^ e) ^ d := by
          have h4q : 2 ≤ (4 * 2 ^ e) ^ d := by
            calc
              2 ≤ 4 * 2 ^ e := by omega
              _ = (4 * 2 ^ e) ^ 1 := (pow_one _).symm
              _ ≤ (4 * 2 ^ e) ^ d := Nat.pow_le_pow_right (by omega) (by omega)
          nlinarith
        calc
          _ ≤ m * d.choose 0 * (2 ^ e) ^ 0 * p_int.natAbs ^ (d - 0) + (m + 1) := by
                rw [← hfirst, ← hsecond]; exact htri
          _ ≤ m * (4 * 2 ^ e) ^ d + m * (4 * 2 ^ e) ^ d := add_le_add hterm hm1
          _ = 2 * m * (4 * 2 ^ e) ^ d := by ring
      · rw [hF_coeff j]
        simp only [hjd, ↓reduceIte, hj0, sub_zero]
        have habs : ((m : ℤ) * (d.choose j : ℤ) * (2 ^ e : ℤ) ^ j * (-p_int) ^ (d - j)).natAbs =
            m * d.choose j * (2 ^ e) ^ j * p_int.natAbs ^ (d - j) := by
          simp [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg]
        rw [habs]
        have h2le : m * (4 * 2 ^ e) ^ d ≤ 2 * m * (4 * 2 ^ e) ^ d := by
          have : 1 * (m * (4 * 2 ^ e) ^ d) ≤ 2 * (m * (4 * 2 ^ e) ^ d) :=
            Nat.mul_le_mul_right _ (by omega)
          linarith
        exact le_trans hterm h2le
    · rw [hF_coeff j]
      simp [hjd, show j ≠ 0 by omega]
  exact ⟨hdeg, hlead_pos, hlead, hirr, hprim, hmin, hH_lo, hH_hi⟩

/-! ## Part 3: Lemma 2.4 (p-Adic Binomial Root and Monic p-Adic Translates) -/

/-- The smallest prime distinct from `p`: `3` if `p = 2`, and `2` otherwise. -/
def auxPrime (p : ℕ) : ℕ := if p = 2 then 3 else 2

theorem auxPrime_prime (p : ℕ) : (auxPrime p).Prime := by
  unfold auxPrime
  split_ifs
  · exact Nat.prime_three
  · exact Nat.prime_two

theorem auxPrime_ne_self (p : ℕ) : auxPrime p ≠ p := by
  unfold auxPrime
  split_ifs with h
  · omega
  · exact fun heq => h heq.symm

/-- Generalized rational binomial coefficient `C(a, n) = a(a-1)⋯(a-n+1) / n!`. -/
def ratBinom (a : ℚ) (n : ℕ) : ℚ :=
  (∏ i ∈ Finset.range n, (a - (i : ℚ))) / (n.factorial : ℚ)

lemma ratBinom_zero (a : ℚ) : ratBinom a 0 = 1 := by
  simp [ratBinom]

lemma ratBinom_one (a : ℚ) : ratBinom a 1 = a := by
  simp [ratBinom]

lemma ratBinom_one_of_two_le {j : ℕ} (hj : 2 ≤ j) : ratBinom 1 j = 0 := by
  unfold ratBinom
  have hzero : (∏ i ∈ Finset.range j, ((1 : ℚ) - (i : ℚ))) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 1 < j))
    simp
  rw [hzero, zero_div]

private lemma ratBinom_natCast (m n : ℕ) : ratBinom (m : ℚ) n = (m.choose n : ℚ) := by
  unfold ratBinom
  have hprod : (∏ i ∈ Finset.range n, ((m : ℚ) - (i : ℚ))) = (m.descFactorial n : ℚ) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
      by_cases hkm : k ≤ m
      · push_cast [Nat.cast_sub hkm]
        ring
      · push Not at hkm
        have h0 : m.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hkm
        simp [h0]
  rw [hprod]
  have hdesc : (m.descFactorial n : ℚ) = (n.factorial : ℚ) * (m.choose n : ℚ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m n
  rw [hdesc]
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

private noncomputable def ratBinomPoly (n : ℕ) : Polynomial ℚ :=
  Polynomial.C ((n.factorial : ℚ)⁻¹) * ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (i : ℚ))

private lemma ratBinomPoly_eval (n : ℕ) (a : ℚ) : (ratBinomPoly n).eval a = ratBinom a n := by
  simp [ratBinomPoly, ratBinom, Polynomial.eval_prod, div_eq_inv_mul]

private lemma poly_eq_zero_of_eval_natCast_eq_zero (P : Polynomial ℚ)
    (h : ∀ m : ℕ, P.eval (m : ℚ) = 0) : P = 0 := by
  by_contra hP
  have hinf : (Set.range (fun m : ℕ => (m : ℚ))).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  have hsub : Set.range (fun m : ℕ => (m : ℚ)) ⊆ (P.roots.toFinset : Set ℚ) := by
    rintro _ ⟨m, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
    exact h m
  exact hinf (P.roots.toFinset.finite_toSet.subset hsub)

lemma ratBinom_add (a b : ℚ) (n : ℕ) :
    ratBinom (a + b) n = ∑ kl ∈ Finset.antidiagonal n, ratBinom a kl.1 * ratBinom b kl.2 := by
  have hnat_b : ∀ (a : ℚ) (m : ℕ),
      ratBinom (a + (m : ℚ)) n =
        ∑ kl ∈ Finset.antidiagonal n, ratBinom a kl.1 * ratBinom (m : ℚ) kl.2 := by
    intro a m
    let P : Polynomial ℚ :=
      (ratBinomPoly n).comp (Polynomial.X + Polynomial.C (m : ℚ)) -
      ∑ kl ∈ Finset.antidiagonal n, Polynomial.C (ratBinom (m : ℚ) kl.2) * ratBinomPoly kl.1
    have hP0 : P = 0 := by
      apply poly_eq_zero_of_eval_natCast_eq_zero
      intro k
      simp only [P, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        ratBinomPoly_eval]
      have hkm : ((k : ℚ) + (m : ℚ)) = ((k + m : ℕ) : ℚ) := by push_cast; rfl
      rw [hkm, ratBinom_natCast]
      have hv : ((k + m).choose n : ℚ) =
          ∑ kl ∈ Finset.antidiagonal n, (k.choose kl.1 : ℚ) * (m.choose kl.2 : ℚ) := by
        exact_mod_cast Nat.add_choose_eq k m n
      rw [hv]
      refine sub_eq_zero.mpr (Finset.sum_congr rfl fun kl _ => ?_)
      rw [ratBinom_natCast, ratBinom_natCast, mul_comm]
    have hev := congrArg (fun Q : Polynomial ℚ => Q.eval a) hP0
    simp only [P, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, ratBinomPoly_eval] at hev
    rw [sub_eq_zero] at hev
    rw [hev]
    exact Finset.sum_congr rfl fun kl _ => mul_comm _ _
  let Q : Polynomial ℚ :=
    (ratBinomPoly n).comp (Polynomial.C a + Polynomial.X) -
    ∑ kl ∈ Finset.antidiagonal n, Polynomial.C (ratBinom a kl.1) * ratBinomPoly kl.2
  have hQ0 : Q = 0 := by
    apply poly_eq_zero_of_eval_natCast_eq_zero
    intro m
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      ratBinomPoly_eval]
    rw [hnat_b a m, sub_self]
  have hev := congrArg (fun R : Polynomial ℚ => R.eval b) hQ0
  simp only [Q, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, ratBinomPoly_eval] at hev
  exact sub_eq_zero.mp hev

/-- The `j`-th term of the p-adic binomial series for `(1 + k p^v)^{r / d}`. -/
noncomputable def padicBinomTerm (p : ℕ) [Fact p.Prime] (r d k v j : ℕ) : ℚ_[p] :=
  (ratBinom ((r : ℚ) / (d : ℚ)) j : ℚ_[p]) * ((k : ℚ_[p]) * (p : ℚ_[p]) ^ v) ^ j

private lemma padic_norm_natCast_eq (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    ‖(n : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValNat p n : ℤ)) := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn)]
  congr 1
  simp [Padic.valuation_natCast]

private lemma padicBinomTerm_norm_le (p : ℕ) [Fact p.Prime] (r : ℕ) {d : ℕ} (k : ℕ) {v : ℕ}
    (hd : 1 ≤ d) (hv : padicValNat p d + 2 ≤ v) (j : ℕ) :
    ‖padicBinomTerm p r d k v j‖ ≤
      (p : ℝ) ^ (-((j * (v - 1 - padicValNat p d) : ℕ) : ℤ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hd_ne : d ≠ 0 := by omega
  have hrat_eq : ratBinom ((r : ℚ) / (d : ℚ)) j =
      ((∏ i ∈ Finset.range j, ((r : ℤ) - (i : ℤ) * (d : ℤ)) : ℤ) : ℚ) /
      ((j.factorial * d ^ j : ℕ) : ℚ) := by
    unfold ratBinom
    have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
    have hprod : (∏ i ∈ Finset.range j, ((r : ℚ) / (d : ℚ) - (i : ℚ))) =
        ((∏ i ∈ Finset.range j, ((r : ℤ) - (i : ℤ) * (d : ℤ)) : ℤ) : ℚ) / (d : ℚ) ^ j := by
      have h1 : ∀ i : ℕ, (r : ℚ) / (d : ℚ) - (i : ℚ) =
          (((r : ℤ) - (i : ℤ) * (d : ℤ) : ℤ) : ℚ) / (d : ℚ) := by
        intro i; push_cast; field_simp
      simp_rw [h1, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, Int.cast_prod]
    rw [hprod, div_div]
    push_cast
    ring
  have hnum_le : ‖(((∏ i ∈ Finset.range j, ((r : ℤ) - (i : ℤ) * (d : ℤ)) : ℤ) : ℚ) : ℚ_[p])‖ ≤ 1 := by
    rw [Rat.cast_intCast]
    exact Padic.norm_int_le_one _
  have hden_ne : j.factorial * d ^ j ≠ 0 := mul_ne_zero (Nat.factorial_ne_zero j) (pow_ne_zero j hd_ne)
  have hden_norm : ‖(((j.factorial * d ^ j : ℕ) : ℚ) : ℚ_[p])‖ =
      (p : ℝ) ^ (-(padicValNat p (j.factorial * d ^ j) : ℤ)) := by
    rw [Rat.cast_natCast]
    exact padic_norm_natCast_eq p hden_ne
  have hval_den : padicValNat p (j.factorial * d ^ j) ≤ j * (1 + padicValNat p d) := by
    rw [padicValNat.mul (Nat.factorial_ne_zero j) (pow_ne_zero j hd_ne),
      padicValNat.pow j (a := d)]
    have hfac : padicValNat p j.factorial ≤ j := by
      cases j with
      | zero => simp
      | succ m =>
        have hlt : (p - 1) * padicValNat p (m + 1).factorial < m + 1 :=
          sub_one_mul_padicValNat_factorial_lt_of_ne_zero (p := p) (Nat.succ_ne_zero m)
        have hp1 : 1 ≤ p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
        have : padicValNat p (m + 1).factorial ≤ (p - 1) * padicValNat p (m + 1).factorial :=
          Nat.le_mul_of_pos_left _ hp1
        omega
    linarith
  have hbinom_le : ‖(ratBinom ((r : ℚ) / (d : ℚ)) j : ℚ_[p])‖ ≤
      (p : ℝ) ^ ((j * (1 + padicValNat p d) : ℕ) : ℤ) := by
    rw [hrat_eq, Rat.cast_div, norm_div, hden_norm, div_eq_mul_inv, ← zpow_neg, neg_neg]
    calc
      ‖(((∏ i ∈ Finset.range j, ((r : ℤ) - (i : ℤ) * (d : ℤ)) : ℤ) : ℚ) : ℚ_[p])‖ *
          (p : ℝ) ^ (padicValNat p (j.factorial * d ^ j) : ℤ)
          ≤ 1 * (p : ℝ) ^ (padicValNat p (j.factorial * d ^ j) : ℤ) := by
            gcongr
      _ = (p : ℝ) ^ (padicValNat p (j.factorial * d ^ j) : ℤ) := one_mul _
      _ ≤ (p : ℝ) ^ ((j * (1 + padicValNat p d) : ℕ) : ℤ) := by
            exact zpow_le_zpow_right₀ hp_ge1 (Int.ofNat_le.mpr hval_den)
  have hkpv_le : ‖((k : ℚ_[p]) * (p : ℚ_[p]) ^ v) ^ j‖ ≤ (p : ℝ) ^ (-((j * v : ℕ) : ℤ)) := by
    rw [norm_pow, norm_mul, norm_pow, Padic.norm_p]
    have hk1 : ‖(k : ℚ_[p])‖ ≤ 1 := by
      have : (k : ℚ_[p]) = ((k : ℤ) : ℚ_[p]) := by simp
      rw [this]
      exact Padic.norm_int_le_one _
    calc
      (‖(k : ℚ_[p])‖ * ((p : ℝ)⁻¹) ^ v) ^ j
          ≤ (1 * ((p : ℝ)⁻¹) ^ v) ^ j := by gcongr
      _ = ((p : ℝ)⁻¹) ^ (v * j) := by rw [one_mul, ← pow_mul]
      _ = (p : ℝ) ^ (-((j * v : ℕ) : ℤ)) := by
            rw [inv_pow, ← zpow_natCast, ← zpow_neg, mul_comm v j]
  unfold padicBinomTerm
  rw [norm_mul]
  calc
    ‖(ratBinom ((r : ℚ) / (d : ℚ)) j : ℚ_[p])‖ * ‖((k : ℚ_[p]) * (p : ℚ_[p]) ^ v) ^ j‖
        ≤ (p : ℝ) ^ ((j * (1 + padicValNat p d) : ℕ) : ℤ) * (p : ℝ) ^ (-((j * v : ℕ) : ℤ)) := by
          gcongr
    _ = (p : ℝ) ^ (((j * (1 + padicValNat p d) : ℕ) : ℤ) + -((j * v : ℕ) : ℤ)) :=
          (zpow_add₀ (ne_of_gt hp_pos) _ _).symm
    _ = (p : ℝ) ^ (-((j * (v - 1 - padicValNat p d) : ℕ) : ℤ)) := by
          congr 1
          have hsub : j * (v - 1 - padicValNat p d) + j * (1 + padicValNat p d) = j * v := by
            rw [← mul_add]
            congr 1
            omega
          omega

private lemma padicBinomTerm_norm_le_inv_pow (p : ℕ) [Fact p.Prime] (r : ℕ) {d : ℕ} (k : ℕ) {v : ℕ}
    (hd : 1 ≤ d) (hv : padicValNat p d + 2 ≤ v) (j : ℕ) :
    ‖padicBinomTerm p r d k v j‖ ≤ ((p : ℝ)⁻¹) ^ j := by
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have h1 := padicBinomTerm_norm_le p r k hd hv j
  have hle : j ≤ j * (v - 1 - padicValNat p d) :=
    Nat.le_mul_of_pos_right j (by omega)
  calc
    ‖padicBinomTerm p r d k v j‖
        ≤ (p : ℝ) ^ (-((j * (v - 1 - padicValNat p d) : ℕ) : ℤ)) := h1
    _ ≤ (p : ℝ) ^ (-(j : ℤ)) := by
          exact zpow_le_zpow_right₀ hp_ge1 (by omega)
    _ = ((p : ℝ)⁻¹) ^ j := by
          rw [zpow_neg, zpow_natCast, inv_pow]

private lemma padicBinomTerm_summable_norm (p : ℕ) [Fact p.Prime] (r : ℕ) {d : ℕ} (k : ℕ) {v : ℕ}
    (hd : 1 ≤ d) (hv : padicValNat p d + 2 ≤ v) :
    Summable fun j => ‖padicBinomTerm p r d k v j‖ := by
  have hp_inv_lt : (p : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    exact_mod_cast (Fact.out : p.Prime).one_lt
  exact (summable_geometric_of_lt_one (by positivity) hp_inv_lt).of_nonneg_of_le
    (fun _ => norm_nonneg _) (padicBinomTerm_norm_le_inv_pow p r k hd hv)

private lemma padic_norm_tsum_le {p : ℕ} [Fact p.Prime] {f : ℕ → ℚ_[p]} {C : ℝ}
    (hC : 0 ≤ C) (hf : Summable f) (hbound : ∀ j, ‖f j‖ ≤ C) :
    ‖∑' j, f j‖ ≤ C := by
  have hpart : ∀ s : Finset ℕ, ‖∑ j ∈ s, f j‖ ≤ C := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hC
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact le_trans (Padic.nonarchimedean _ _) (max_le (hbound a) ih)
  have hlim : Filter.Tendsto (fun s : Finset ℕ => ‖∑ j ∈ s, f j‖) Filter.atTop (𝓝 ‖∑' j, f j‖) :=
    (continuous_norm.tendsto _).comp hf.hasSum
  exact le_of_tendsto hlim (Filter.Eventually.of_forall hpart)

/-- The `ℚ_p`-valued binomial root `∑_{j=0}^∞ C(1/d, j) (k p^v)^j`. -/
noncomputable def padicBinomRootQp (p : ℕ) [Fact p.Prime] (d k v : ℕ) : ℚ_[p] :=
  ∑' j : ℕ, padicBinomTerm p 1 d k v j

private lemma padicBinomRootQp_sub_one_norm (p : ℕ) [Fact p.Prime] {d : ℕ} (k : ℕ) {v : ℕ}
    (hd : 1 ≤ d) (hv : padicValNat p d + 2 ≤ v) :
    ‖padicBinomRootQp p d k v - 1‖ ≤ (p : ℝ) ^ (-((v - 1 - padicValNat p d : ℕ) : ℤ)) := by
  have hsum : Summable (fun j => padicBinomTerm p 1 d k v j) :=
    (padicBinomTerm_summable_norm p 1 k hd hv).of_norm
  have h0 : padicBinomTerm p 1 d k v 0 = 1 := by
    simp [padicBinomTerm, ratBinom_zero]
  have hdiff : padicBinomRootQp p d k v - 1 = ∑' j : ℕ, padicBinomTerm p 1 d k v (j + 1) := by
    unfold padicBinomRootQp
    rw [hsum.tsum_eq_zero_add, h0]
    ring
  rw [hdiff]
  have hsum' : Summable (fun j => padicBinomTerm p 1 d k v (j + 1)) :=
    hsum.comp_injective Nat.succ_injective
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  refine padic_norm_tsum_le (by positivity) hsum' fun j => ?_
  calc
    ‖padicBinomTerm p 1 d k v (j + 1)‖
        ≤ (p : ℝ) ^ (-(((j + 1) * (v - 1 - padicValNat p d) : ℕ) : ℤ)) :=
          padicBinomTerm_norm_le p 1 k hd hv (j + 1)
    _ ≤ (p : ℝ) ^ (-((v - 1 - padicValNat p d : ℕ) : ℤ)) := by
          apply zpow_le_zpow_right₀ hp_ge1
          have : 1 * (v - 1 - padicValNat p d) ≤ (j + 1) * (v - 1 - padicValNat p d) :=
            Nat.mul_le_mul_right _ (Nat.succ_pos j)
          omega

private lemma padicBinomRootQp_norm_le_one (p : ℕ) [Fact p.Prime] {d : ℕ} (k : ℕ) {v : ℕ}
    (hd : 1 ≤ d) (hv : padicValNat p d + 2 ≤ v) :
    ‖padicBinomRootQp p d k v‖ ≤ 1 := by
  have hsub := padicBinomRootQp_sub_one_norm p k hd hv
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hsub1 : ‖padicBinomRootQp p d k v - 1‖ ≤ 1 :=
    le_trans hsub (by
      calc
        (p : ℝ) ^ (-((v - 1 - padicValNat p d : ℕ) : ℤ)) ≤ (p : ℝ) ^ (0 : ℤ) :=
          zpow_le_zpow_right₀ hp_ge1 (by omega)
        _ = 1 := zpow_zero _)
  have heq : padicBinomRootQp p d k v = 1 + (padicBinomRootQp p d k v - 1) := by ring
  rw [heq]
  exact le_trans (Padic.nonarchimedean _ _) (max_le (by simp) hsub1)

/-- The p-adic binomial root `η = (1 + k p^v)^{1/d} ∈ ℤ_p`. -/
noncomputable def padicBinomRoot (p : ℕ) [Fact p.Prime] (d k v : ℕ) : ℤ_[p] :=
  if h : ‖padicBinomRootQp p d k v‖ ≤ 1 then ⟨padicBinomRootQp p d k v, h⟩ else 1

lemma padicBinomRoot_coe (p : ℕ) [Fact p.Prime] {d k v : ℕ}
    (hd : 1 ≤ d) (hv : padicValNat p d + 2 ≤ v) :
    ((padicBinomRoot p d k v : ℤ_[p]) : ℚ_[p]) = padicBinomRootQp p d k v := by
  unfold padicBinomRoot
  have h1 : ‖padicBinomRootQp p d k v‖ ≤ 1 := padicBinomRootQp_norm_le_one p k hd hv
  simp [h1]

theorem padicBinomRoot_sub_one_norm (p : ℕ) [Fact p.Prime] {d k v : ℕ}
    (hd : 1 ≤ d) (hv : padicValNat p d + 2 ≤ v) :
    ‖((padicBinomRoot p d k v : ℤ_[p]) : ℚ_[p]) - 1‖ ≤
      (p : ℝ) ^ (-((v - 1 - padicValNat p d : ℕ) : ℤ)) := by
  rw [padicBinomRoot_coe p hd hv]
  exact padicBinomRootQp_sub_one_norm p k hd hv

theorem padicBinomRoot_sub_one_norm_le_inv (p : ℕ) [Fact p.Prime] {d k v : ℕ}
    (hd : 1 ≤ d) (hv : padicValNat p d + 2 ≤ v) :
    ‖((padicBinomRoot p d k v : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ (p : ℝ)⁻¹ := by
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  calc
    ‖((padicBinomRoot p d k v : ℤ_[p]) : ℚ_[p]) - 1‖
        ≤ (p : ℝ) ^ (-((v - 1 - padicValNat p d : ℕ) : ℤ)) :=
          padicBinomRoot_sub_one_norm p hd hv
    _ ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hp_ge1 (by omega)
    _ = (p : ℝ)⁻¹ := zpow_neg_one _

theorem padicBinomRoot_pow_eq_tsum (p : ℕ) [Fact p.Prime] {d k v : ℕ}
    (hd : 1 ≤ d) (hv : padicValNat p d + 2 ≤ v) (r : ℕ) :
    (((padicBinomRoot p d k v : ℤ_[p]) : ℚ_[p])) ^ r = ∑' j : ℕ, padicBinomTerm p r d k v j := by
  rw [padicBinomRoot_coe p hd hv]
  induction r with
  | zero =>
    rw [pow_zero]
    have hsum : Summable (fun j => padicBinomTerm p 0 d k v j) :=
      (padicBinomTerm_summable_norm p 0 k hd hv).of_norm
    rw [hsum.tsum_eq_zero_add]
    have h0 : padicBinomTerm p 0 d k v 0 = 1 := by simp [padicBinomTerm, ratBinom_zero]
    have hrest : ∀ j, padicBinomTerm p 0 d k v (j + 1) = 0 := by
      intro j
      simp only [padicBinomTerm, Nat.cast_zero, zero_div]
      have hz : ratBinom 0 (j + 1) = 0 := by
        unfold ratBinom
        have hprod0 : (∏ i ∈ Finset.range (j + 1), ((0 : ℚ) - (i : ℚ))) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos j))
          simp
        rw [hprod0, zero_div]
      rw [hz, Rat.cast_zero, zero_mul]
    simp [h0, hrest]
  | succ r ih =>
    rw [pow_succ, ih]
    unfold padicBinomRootQp
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (padicBinomTerm_summable_norm p r k hd hv)
      (padicBinomTerm_summable_norm p 1 k hd hv)]
    congr 1
    ext n
    have hterm : ∑ kl ∈ Finset.antidiagonal n,
        padicBinomTerm p r d k v kl.1 * padicBinomTerm p 1 d k v kl.2 =
        (∑ kl ∈ Finset.antidiagonal n,
          (ratBinom ((r : ℚ) / (d : ℚ)) kl.1 : ℚ_[p]) *
            (ratBinom ((1 : ℚ) / (d : ℚ)) kl.2 : ℚ_[p])) *
        ((k : ℚ_[p]) * (p : ℚ_[p]) ^ v) ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl => ?_
      have hadd : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
      dsimp [padicBinomTerm]
      rw [← hadd, pow_add]
      ring
    rw [hterm]
    unfold padicBinomTerm
    congr 1
    have hsum_rat : (∑ kl ∈ Finset.antidiagonal n,
        (ratBinom ((r : ℚ) / (d : ℚ)) kl.1 : ℚ_[p]) *
          (ratBinom ((1 : ℚ) / (d : ℚ)) kl.2 : ℚ_[p])) =
        ((∑ kl ∈ Finset.antidiagonal n,
          ratBinom ((r : ℚ) / (d : ℚ)) kl.1 * ratBinom ((1 : ℚ) / (d : ℚ)) kl.2 : ℚ) : ℚ_[p]) := by
      push_cast; rfl
    rw [hsum_rat, ← ratBinom_add]
    have hfrac : (r : ℚ) / (d : ℚ) + (1 : ℚ) / (d : ℚ) = ((r + 1 : ℕ) : ℚ) / (d : ℚ) := by
      push_cast; ring
    rw [hfrac]

theorem padicBinomRoot_pow (p : ℕ) [Fact p.Prime] {d k v : ℕ}
    (hd : 1 ≤ d) (hv : padicValNat p d + 2 ≤ v) :
    (padicBinomRoot p d k v) ^ d = 1 + (k : ℤ_[p]) * (p : ℤ_[p]) ^ v := by
  apply Subtype.ext
  push_cast
  rw [padicBinomRoot_pow_eq_tsum p hd hv d]
  have hsum : Summable (fun j => padicBinomTerm p d d k v j) :=
    (padicBinomTerm_summable_norm p d k hd hv).of_norm
  have hdd : (d : ℚ) / (d : ℚ) = 1 := div_self (Nat.cast_ne_zero.mpr (by omega))
  have h0 : padicBinomTerm p d d k v 0 = 1 := by
    simp [padicBinomTerm, hdd, ratBinom_zero]
  have h1 : padicBinomTerm p d d k v 1 = (k : ℚ_[p]) * (p : ℚ_[p]) ^ v := by
    simp [padicBinomTerm, hdd, ratBinom_one]
  have hrest : ∀ j, padicBinomTerm p d d k v (j + 2) = 0 := by
    intro j
    simp [padicBinomTerm, hdd, ratBinom_one_of_two_le (by omega : 2 ≤ j + 2)]
  have hsum1 : Summable (fun b => padicBinomTerm p d d k v (b + 1)) :=
    hsum.comp_injective Nat.succ_injective
  rw [hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
  simp [h0, h1, hrest]

/-- Explicit computable integer modular reduction of the `M`-th truncated sum of the
p-adic binomial series for `(1 + k p^v)^{1/d}`. -/
def padicBinomApprox (p d k v M : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (M + 1),
    let q : ℚ := ratBinom ((1 : ℚ) / (d : ℚ)) j * ((k : ℚ) * (p : ℚ) ^ v) ^ j
    q.num * Nat.gcdA q.den (p ^ (M + 1))

theorem padicBinomApprox_spec (p : ℕ) [Fact p.Prime] {d k v : ℕ}
    (hd : 1 ≤ d) (hv : padicValNat p d + 2 ≤ v) (M : ℕ) :
    ‖((padicBinomRoot p d k v : ℤ_[p]) : ℚ_[p]) - (padicBinomApprox p d k v M : ℚ_[p])‖ <
      ((p : ℝ)⁻¹) ^ M := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hlt_pow : ((p : ℝ)⁻¹) ^ (M + 1) < ((p : ℝ)⁻¹) ^ M := by
    rw [pow_succ]
    have hpos : 0 < ((p : ℝ)⁻¹) ^ M := by positivity
    have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr hp_gt1)
    nlinarith
  refine lt_of_le_of_lt ?_ hlt_pow
  rw [padicBinomRoot_coe p hd hv]
  have hsum : Summable (fun j => padicBinomTerm p 1 d k v j) :=
    (padicBinomTerm_summable_norm p 1 k hd hv).of_norm
  set S_part : ℚ_[p] := ∑ j ∈ Finset.range (M + 1), padicBinomTerm p 1 d k v j
  have hsplit : padicBinomRootQp p d k v - (padicBinomApprox p d k v M : ℚ_[p]) =
      (padicBinomRootQp p d k v - S_part) + (S_part - (padicBinomApprox p d k v M : ℚ_[p])) := by
    ring
  rw [hsplit]
  refine le_trans (Padic.nonarchimedean _ _) (max_le ?_ ?_)
  · -- Tail bound: `‖∑'_{j ≥ M + 1} term j‖ ≤ p^{-(M + 1)}`
    have htail : padicBinomRootQp p d k v - S_part =
        ∑' j : ℕ, padicBinomTerm p 1 d k v (j + (M + 1)) := by
      unfold padicBinomRootQp
      rw [← hsum.sum_add_tsum_nat_add (M + 1)]
      ring
    rw [htail]
    have hsum_tail : Summable (fun j => padicBinomTerm p 1 d k v (j + (M + 1))) :=
      hsum.comp_injective (add_left_injective (M + 1))
    refine padic_norm_tsum_le (by positivity) hsum_tail fun j => ?_
    calc
      ‖padicBinomTerm p 1 d k v (j + (M + 1))‖
          ≤ ((p : ℝ)⁻¹) ^ (j + (M + 1)) := padicBinomTerm_norm_le_inv_pow p 1 k hd hv (j + (M + 1))
      _ ≤ ((p : ℝ)⁻¹) ^ (M + 1) := by
            exact pow_le_pow_of_le_one (by positivity)
              (le_of_lt (inv_lt_one_iff₀.mpr (Or.inr hp_gt1))) (Nat.le_add_left _ _)
  · -- Modular reduction bound for each `j < M + 1`
    have hcast_approx : (padicBinomApprox p d k v M : ℚ_[p]) =
        ∑ j ∈ Finset.range (M + 1),
          let q : ℚ := ratBinom ((1 : ℚ) / (d : ℚ)) j * ((k : ℚ) * (p : ℚ) ^ v) ^ j
          ((q.num * Nat.gcdA q.den (p ^ (M + 1)) : ℤ) : ℚ_[p]) := by
      unfold padicBinomApprox
      push_cast
      rfl
    rw [hcast_approx]
    dsimp [S_part]
    rw [← Finset.sum_sub_distrib]
    have hfin_nonarch : ∀ (s : Finset ℕ) (g : ℕ → ℚ_[p]),
        (∀ j ∈ s, ‖g j‖ ≤ ((p : ℝ)⁻¹) ^ (M + 1)) → ‖∑ j ∈ s, g j‖ ≤ ((p : ℝ)⁻¹) ^ (M + 1) := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact le_trans (Padic.nonarchimedean _ _)
          (max_le (hg a (Finset.mem_insert_self a s))
            (ih fun j hj => hg j (Finset.mem_insert_of_mem hj)))
    refine hfin_nonarch _ _ fun j _ => ?_
    set q : ℚ := ratBinom ((1 : ℚ) / (d : ℚ)) j * ((k : ℚ) * (p : ℚ) ^ v) ^ j
    have hq_cast : (q : ℚ_[p]) = padicBinomTerm p 1 d k v j := by
      simp [q, padicBinomTerm]
    rw [← hq_cast]
    have hq_le1 : ‖(q : ℚ_[p])‖ ≤ 1 := by
      rw [hq_cast]
      exact le_trans (padicBinomTerm_norm_le_inv_pow p 1 k hd hv j)
        (pow_le_one₀ (by positivity) (le_of_lt (inv_lt_one_iff₀.mpr (Or.inr hp_gt1))))
    have hden_not_dvd : ¬ (p ∣ q.den) := by
      intro hdvd
      have hden_lt1 : ‖(q.den : ℚ_[p])‖ < 1 := by
        rw [padic_norm_natCast_eq p q.den_nz]
        have hv1 : 1 ≤ padicValNat p q.den := one_le_padicValNat_of_dvd q.den_nz hdvd
        calc
          (p : ℝ) ^ (-(padicValNat p q.den : ℤ)) ≤ (p : ℝ) ^ (-1 : ℤ) :=
            zpow_le_zpow_right₀ (le_of_lt hp_gt1) (by omega)
          _ = (p : ℝ)⁻¹ := zpow_neg_one _
          _ < 1 := inv_lt_one_iff₀.mpr (Or.inr hp_gt1)
      have hnum_not_dvd : ¬ (p ∣ q.num.natAbs) := by
        intro hnum
        have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
        have := Nat.dvd_gcd hnum hdvd
        rw [hcop.gcd_eq_one] at this
        exact hp_prime.not_dvd_one this
      have hnum_eq1 : ‖(q.num : ℚ_[p])‖ = 1 := by
        have hne : q.num ≠ 0 := by
          intro h0
          rw [h0] at hnum_not_dvd
          exact hnum_not_dvd (dvd_zero p)
        have h1 : ‖(q.num : ℚ_[p])‖ = ‖(q.num.natAbs : ℚ_[p])‖ := by
          rcases Int.natAbs_eq q.num with h | h
          · conv_lhs => rw [h]
            simp
          · conv_lhs => rw [h]
            simp
        rw [h1, padic_norm_natCast_eq p (Int.natAbs_ne_zero.mpr hne),
          padicValNat.eq_zero_of_not_dvd hnum_not_dvd]
        simp
      have hq_div : (q : ℚ_[p]) = (q.num : ℚ_[p]) / (q.den : ℚ_[p]) := by
        rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
      rw [hq_div, norm_div, hnum_eq1] at hq_le1
      have hden_pos : 0 < ‖(q.den : ℚ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr q.den_nz)
      rw [div_le_one hden_pos] at hq_le1
      linarith
    have hcop_pow : Nat.Coprime q.den (p ^ (M + 1)) :=
      (hp_prime.coprime_iff_not_dvd.mpr hden_not_dvd).symm.pow_right (M + 1)
    have hbez : (q.den : ℤ) * Nat.gcdA q.den (p ^ (M + 1)) +
        ((p ^ (M + 1) : ℕ) : ℤ) * Nat.gcdB q.den (p ^ (M + 1)) = 1 := by
      have := Nat.gcd_eq_gcd_ab q.den (p ^ (M + 1))
      rw [hcop_pow.gcd_eq_one] at this
      exact this.symm
    have hden_norm1 : ‖(q.den : ℚ_[p])‖ = 1 := by
      rw [padic_norm_natCast_eq p q.den_nz, padicValNat.eq_zero_of_not_dvd hden_not_dvd]
      simp
    have hq_div : (q : ℚ_[p]) = (q.num : ℚ_[p]) / (q.den : ℚ_[p]) := by
      rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
    have hdiff_eq : (q : ℚ_[p]) - ((q.num * Nat.gcdA q.den (p ^ (M + 1)) : ℤ) : ℚ_[p]) =
        (((q.num * Nat.gcdB q.den (p ^ (M + 1)) : ℤ) : ℚ_[p]) * (p : ℚ_[p]) ^ (M + 1)) /
        (q.den : ℚ_[p]) := by
      rw [hq_div]
      have hden_ne : (q.den : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      rw [div_sub' hden_ne]
      congr 1
      have hbezQ : (q.den : ℚ_[p]) * (Nat.gcdA q.den (p ^ (M + 1)) : ℚ_[p]) +
          (p : ℚ_[p]) ^ (M + 1) * (Nat.gcdB q.den (p ^ (M + 1)) : ℚ_[p]) = 1 := by
        have := congrArg (fun z : ℤ => (z : ℚ_[p])) hbez
        simpa using this
      have h1 : (q.num : ℚ_[p]) - (q.den : ℚ_[p]) * ((q.num * Nat.gcdA q.den (p ^ (M + 1)) : ℤ) : ℚ_[p]) =
          (q.num : ℚ_[p]) * (1 - (q.den : ℚ_[p]) * (Nat.gcdA q.den (p ^ (M + 1)) : ℚ_[p])) := by
        push_cast; ring
      have h2 : (1 : ℚ_[p]) - (q.den : ℚ_[p]) * (Nat.gcdA q.den (p ^ (M + 1)) : ℚ_[p]) =
          (p : ℚ_[p]) ^ (M + 1) * (Nat.gcdB q.den (p ^ (M + 1)) : ℚ_[p]) := by
        exact (eq_sub_of_add_eq' hbezQ).symm
      rw [h1, h2]
      push_cast; ring
    rw [hdiff_eq, norm_div, hden_norm1, div_one, norm_mul, norm_pow, Padic.norm_p]
    calc
      ‖((q.num * Nat.gcdB q.den (p ^ (M + 1)) : ℤ) : ℚ_[p])‖ * ((p : ℝ)⁻¹) ^ (M + 1)
          ≤ 1 * ((p : ℝ)⁻¹) ^ (M + 1) := by
            gcongr
            exact Padic.norm_int_le_one _
      _ = ((p : ℝ)⁻¹) ^ (M + 1) := one_mul _

/-- The monic integer polynomial `(X - a)^d - q^d u` defining the p-adic translate `a + q η`. -/
noncomputable def padicTranslatePoly (d u : ℕ) (q : ℕ) (a : ℤ) : Polynomial ℤ :=
  (Polynomial.X - Polynomial.C a) ^ d - Polynomial.C ((q : ℤ) ^ d * (u : ℤ))

theorem exists_unique_padic_k (p : ℕ) [Fact p.Prime] (v : ℕ) :
    ∃! k : ℕ, 1 ≤ k ∧ k ≤ (auxPrime p) ^ 2 - 1 ∧
      (1 + k * p ^ v) % (auxPrime p) ^ 2 = auxPrime p := by
  set l := auxPrime p
  have hl_prime : l.Prime := auxPrime_prime p
  have hl_two : 2 ≤ l := hl_prime.two_le
  have hl_ne : l ≠ p := auxPrime_ne_self p
  have hcop_lp : Nat.Coprime p l :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hdvd =>
      hl_ne ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hl_prime).mp hdvd).symm)
  have hcop : Nat.Coprime (p ^ v) (l ^ 2) := (hcop_lp.pow_left v).pow_right 2
  have hl2_pos : 0 < l ^ 2 := pow_pos hl_prime.pos 2
  have hl2_ge4 : 4 ≤ l ^ 2 := by nlinarith
  have hl2_Zpos : (0 : ℤ) < (l ^ 2 : ℤ) := by exact_mod_cast hl2_pos
  -- Existence via modular inverse
  let inv_pv : ℕ := ((Nat.gcdA (p ^ v) (l ^ 2) % (l ^ 2 : ℤ) + (l ^ 2 : ℤ)) % (l ^ 2 : ℤ)).toNat
  let k0 : ℕ := ((l - 1) * inv_pv) % (l ^ 2)
  have hbez : (p ^ v : ℤ) * Nat.gcdA (p ^ v) (l ^ 2) +
      (l ^ 2 : ℤ) * Nat.gcdB (p ^ v) (l ^ 2) = 1 := by
    have := Nat.gcd_eq_gcd_ab (p ^ v) (l ^ 2)
    rw [hcop.gcd_eq_one] at this
    exact this.symm
  have hinv_mod : ((p ^ v) * inv_pv) % (l ^ 2) = 1 := by
    have hZ : (((p ^ v : ℕ) * inv_pv : ℕ) : ℤ) % (l ^ 2 : ℤ) = 1 := by
      have hinvZ : (inv_pv : ℤ) = (Nat.gcdA (p ^ v) (l ^ 2) % (l ^ 2 : ℤ) + (l ^ 2 : ℤ)) % (l ^ 2 : ℤ) := by
        dsimp [inv_pv]
        exact Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hl2_Zpos))
      push_cast
      rw [hinvZ, Int.mul_emod, Int.emod_emod, Int.add_emod, Int.emod_self, add_zero, Int.emod_emod,
        ← Int.mul_emod]
      have h1 : (p ^ v : ℤ) * Nat.gcdA (p ^ v) (l ^ 2) =
          1 + (l ^ 2 : ℤ) * (-Nat.gcdB (p ^ v) (l ^ 2)) := by linarith
      have h2 : ((p ^ v : ℤ) * (Nat.gcdA (p ^ v) (l ^ 2) % (l ^ 2 : ℤ))) % (l ^ 2 : ℤ) =
          ((p ^ v : ℤ) * Nat.gcdA (p ^ v) (l ^ 2)) % (l ^ 2 : ℤ) := by
        rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      rw [h2, h1, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by norm_num) (by linarith)
    exact_mod_cast hZ
  have hl_lt_l2 : l < l ^ 2 := by nlinarith
  have hk0_mod : (1 + k0 * p ^ v) % (l ^ 2) = l := by
    have h1 : (k0 * p ^ v) % (l ^ 2) = l - 1 := by
      dsimp [k0]
      rw [Nat.mod_mul_mod, mul_assoc, mul_comm inv_pv (p ^ v), Nat.mul_mod, hinv_mod, mul_one,
        Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [Nat.add_mod, h1, Nat.mod_eq_of_lt (by omega : 1 < l ^ 2)]
    have h2 : 1 + (l - 1) = l := by omega
    rw [h2]
    exact Nat.mod_eq_of_lt hl_lt_l2
  have hk0_lt : k0 < l ^ 2 := Nat.mod_lt _ hl2_pos
  have hk0_le : k0 ≤ l ^ 2 - 1 := Nat.le_sub_one_of_lt hk0_lt
  have hk0_pos : 1 ≤ k0 := by
    by_contra h0
    have hk0_eq0 : k0 = 0 := Nat.eq_zero_of_not_pos h0
    rw [hk0_eq0, zero_mul, add_zero, Nat.mod_eq_of_lt (by omega : 1 < l ^ 2)] at hk0_mod
    omega
  refine ⟨k0, ⟨hk0_pos, hk0_le, hk0_mod⟩, ?_⟩
  rintro k ⟨hk1, hk2, hkmod⟩
  have hdiff : (l ^ 2 : ℤ) ∣ ((k : ℤ) - (k0 : ℤ)) * (p ^ v : ℤ) := by
    have h1 : (1 + (k : ℤ) * (p ^ v : ℤ)) % (l ^ 2 : ℤ) = (l : ℤ) := by exact_mod_cast hkmod
    have h2 : (1 + (k0 : ℤ) * (p ^ v : ℤ)) % (l ^ 2 : ℤ) = (l : ℤ) := by exact_mod_cast hk0_mod
    have hsub : ((1 + (k : ℤ) * (p ^ v : ℤ)) - (1 + (k0 : ℤ) * (p ^ v : ℤ))) % (l ^ 2 : ℤ) = 0 := by
      rw [Int.sub_emod, h1, h2, sub_self, Int.zero_emod]
    have hring : (1 + (k : ℤ) * (p ^ v : ℤ)) - (1 + (k0 : ℤ) * (p ^ v : ℤ)) =
        ((k : ℤ) - (k0 : ℤ)) * (p ^ v : ℤ) := by ring
    rw [hring] at hsub
    exact Int.dvd_of_emod_eq_zero hsub
  have hcopZ : IsCoprime (l ^ 2 : ℤ) (p ^ v : ℤ) := by
    refine ⟨Nat.gcdB (p ^ v) (l ^ 2), Nat.gcdA (p ^ v) (l ^ 2), ?_⟩
    linarith
  have hdvd : (l ^ 2 : ℤ) ∣ ((k : ℤ) - (k0 : ℤ)) := hcopZ.dvd_of_dvd_mul_right hdiff
  have hk_lt : k < l ^ 2 := by omega
  have hlt_abs : |(k : ℤ) - (k0 : ℤ)| < (l ^ 2 : ℤ) := by
    rw [abs_lt]
    have hkZ : (k : ℤ) < (l ^ 2 : ℤ) := by exact_mod_cast hk_lt
    have hk0Z : (k0 : ℤ) < (l ^ 2 : ℤ) := by exact_mod_cast hk0_lt
    constructor <;> linarith
  have hzero : (k : ℤ) - (k0 : ℤ) = 0 := by
    rcases hdvd with ⟨c, hc⟩
    by_contra hne
    have hc_ne : c ≠ 0 := by intro h0; rw [h0, mul_zero] at hc; exact hne hc
    have hge : (l ^ 2 : ℤ) ≤ |(k : ℤ) - (k0 : ℤ)| := by
      rw [hc, abs_mul, abs_of_pos hl2_Zpos]
      have hc1 : 1 ≤ |c| := Int.one_le_abs hc_ne
      nlinarith
    linarith
  omega

theorem lemma_2_4 (p : ℕ) [Fact p.Prime] {d k v e : ℕ} {a : ℤ}
    (hd : 2 ≤ d) (hv : padicValNat p d + 2 ≤ v)
    (hk : (1 + k * p ^ v) % (auxPrime p) ^ 2 = auxPrime p)
    (he : 1 ≤ e) (ha0 : 0 ≤ a) (ha1 : a < (p ^ e : ℤ)) :
    let u := 1 + k * p ^ v
    let F := padicTranslatePoly d u (p ^ e) a
    F.Monic ∧
    F.natDegree = d ∧
    F.IsPrimitive ∧
    Irreducible F ∧
    IsPrimitiveMinimalPolyQp p F
      ((a : ℚ_[p]) + (p : ℚ_[p]) ^ e * ((padicBinomRoot p d k v : ℤ_[p]) : ℚ_[p])) ∧
    (p ^ e) ^ d ≤ polyHeight F ∧
    polyHeight F ≤ 2 * u * (2 * p ^ e) ^ d := by
  intro u F
  have hp_prime : p.Prime := Fact.out
  have hl_prime : (auxPrime p).Prime := auxPrime_prime p
  have hl_two : 2 ≤ auxPrime p := hl_prime.two_le
  have hu2 : 2 ≤ u := by
    have hmod_le : u % (auxPrime p) ^ 2 ≤ u := Nat.mod_le u _
    have hmod_eq : u % (auxPrime p) ^ 2 = auxPrime p := hk
    omega
  have hpe_ge2 : 2 ≤ p ^ e := by
    calc
      2 ≤ p := hp_prime.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp_prime.pos he
  have hF_eq : F = (Polynomial.C (1 : ℤ) * Polynomial.X - Polynomial.C a) ^ d -
      Polynomial.C ((p ^ e : ℤ) ^ d * (u : ℤ)) := by
    simp [F, padicTranslatePoly]
  have hF_coeff : ∀ j, F.coeff j =
      (if j ≤ d then (d.choose j : ℤ) * (-a) ^ (d - j) else 0) -
      (if j = 0 then (p ^ e : ℤ) ^ d * (u : ℤ) else 0) := by
    intro j
    rw [hF_eq, Polynomial.coeff_sub, linear_pow_coeff, Polynomial.coeff_C]
    split_ifs <;> simp
  have hcoeff_d : F.coeff d = 1 := by
    rw [hF_coeff d]
    simp [show d ≠ 0 by omega]
  have hdeg : F.natDegree = d := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [hF_coeff j]
      simp [not_le.mpr hj, show j ≠ 0 by omega]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hcoeff_d]
      norm_num
  have hmonic : F.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff_d]
  have hprim : F.IsPrimitive := hmonic.isPrimitive
  have hlead_pos : 0 < F.leadingCoeff := by
    rw [hmonic.leadingCoeff]
    norm_num
  -- Irreducibility via Eisenstein at `l = auxPrime p` on `G(Y) = Y^d - u`
  have hirr : Irreducible F := by
    let G : Polynomial ℤ := Polynomial.X ^ d - Polynomial.C (u : ℤ)
    have hG_coeff : ∀ j, G.coeff j =
        (if j = d then (1 : ℤ) else 0) - (if j = 0 then (u : ℤ) else 0) := by
      intro j
      dsimp [G]
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    have hG_deg : G.natDegree = d := by
      apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro j hj
        rw [hG_coeff j]
        simp [show j ≠ d by omega, show j ≠ 0 by omega]
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [hG_coeff d]
        simp [show d ≠ 0 by omega]
    have hG_monic : G.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hG_deg, hG_coeff d]
      simp [show d ≠ 0 by omega]
    have hG_c0 : G.coeff 0 = -(u : ℤ) := by
      rw [hG_coeff 0]
      simp [show (0 : ℕ) ≠ d by omega]
    have hl_dvd_u : (auxPrime p : ℤ) ∣ (u : ℤ) := by
      have hnat : auxPrime p ∣ u := by
        have hq : u = (auxPrime p) ^ 2 * (u / (auxPrime p) ^ 2) + u % (auxPrime p) ^ 2 :=
          (Nat.div_add_mod u ((auxPrime p) ^ 2)).symm
        rw [hk] at hq
        refine ⟨auxPrime p * (u / (auxPrime p) ^ 2) + 1, ?_⟩
        linarith [sq (auxPrime p)]
      exact Int.natCast_dvd_natCast.mpr hnat
    have hl2_ndvd_u : ¬ ((auxPrime p : ℤ) ^ 2 ∣ (u : ℤ)) := by
      intro hdvd
      have hnat : (auxPrime p) ^ 2 ∣ u := by exact_mod_cast hdvd
      have hmod0 : u % (auxPrime p) ^ 2 = 0 := Nat.mod_eq_zero_of_dvd hnat
      have hmod_eq : u % (auxPrime p) ^ 2 = auxPrime p := hk
      omega
    have hG_irr : Irreducible G := by
      have hP_prime : (Ideal.span {(auxPrime p : ℤ)}).IsPrime :=
        (Ideal.span_singleton_prime (by exact_mod_cast hl_prime.ne_zero)).mpr
          (Nat.prime_iff_prime_int.mp hl_prime)
      refine Polynomial.irreducible_of_eisenstein_criterion hP_prime ?_ ?_ ?_ ?_ hG_monic.isPrimitive
      · rw [hG_monic.leadingCoeff, Ideal.mem_span_singleton]
        intro h1
        exact hl_prime.not_dvd_one (Int.natCast_dvd_natCast.mp h1)
      · intro n hn
        have hnd : n < d := by
          rw [Polynomial.degree_eq_natDegree hG_monic.ne_zero, hG_deg] at hn
          exact_mod_cast hn
        rw [hG_coeff n, Ideal.mem_span_singleton]
        split_ifs
        · omega
        · omega
        · simpa using dvd_neg.mpr hl_dvd_u
        · simp
      · rw [Polynomial.degree_eq_natDegree hG_monic.ne_zero, hG_deg]
        exact_mod_cast (by omega : 0 < d)
      · rw [hG_c0, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        intro h
        exact hl2_ndvd_u (dvd_neg.mp h)
    have hGQ_irr : Irreducible (G.map (Int.castRingHom ℚ)) :=
      (hG_monic.isPrimitive.irreducible_iff_irreducible_map_fraction_map).mp hG_irr
    have hqQ_ne : ((p ^ e : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero e hp_prime.ne_zero)
    have hFQ_eq : F.map (Int.castRingHom ℚ) =
        Polynomial.C (((p ^ e : ℕ) : ℚ) ^ d) *
          affinePolyEquiv (((p ^ e : ℕ) : ℚ)⁻¹) (inv_ne_zero hqQ_ne)
            ((a : ℚ) * ((p ^ e : ℕ) : ℚ)⁻¹) (G.map (Int.castRingHom ℚ)) := by
      have hlin : (Polynomial.C (((p ^ e : ℕ) : ℚ)⁻¹) * Polynomial.X -
          Polynomial.C ((a : ℚ) * ((p ^ e : ℕ) : ℚ)⁻¹)) =
          Polynomial.C (((p ^ e : ℕ) : ℚ)⁻¹) * (Polynomial.X - Polynomial.C (a : ℚ)) := by
        rw [mul_sub, ← map_mul, mul_comm (a : ℚ)]
      have hGm : G.map (Int.castRingHom ℚ) = Polynomial.X ^ d - Polynomial.C (u : ℚ) := by
        dsimp [G]
        rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
        simp
      have hFm : F.map (Int.castRingHom ℚ) =
          (Polynomial.X - Polynomial.C (a : ℚ)) ^ d -
            Polynomial.C (((p ^ e : ℕ) : ℚ) ^ d * (u : ℚ)) := by
        dsimp [F, padicTranslatePoly]
        rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
          Polynomial.map_C, Polynomial.map_C]
        simp
      rw [hFm, hGm]
      dsimp [affinePolyEquiv]
      rw [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp, hlin,
        mul_pow, mul_sub, ← mul_assoc, ← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ hqQ_ne,
        one_pow, map_one, one_mul, ← map_mul]
    have hFQ_irr : Irreducible (F.map (Int.castRingHom ℚ)) := by
      rw [hFQ_eq]
      have hunit : IsUnit (Polynomial.C (((p ^ e : ℕ) : ℚ) ^ d)) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero d hqQ_ne))
      have hirr_aff :=
        (MulEquiv.irreducible_iff
          (affinePolyEquiv (((p ^ e : ℕ) : ℚ)⁻¹) (inv_ne_zero hqQ_ne)
            ((a : ℚ) * ((p ^ e : ℕ) : ℚ)⁻¹)).toMulEquiv).mpr hGQ_irr
      exact (associated_unit_mul_left _ _ hunit).symm.irreducible hirr_aff
    exact (hprim.irreducible_iff_irreducible_map_fraction_map).mpr hFQ_irr
  -- Root verification
  have hroot : Polynomial.aeval
      ((a : ℚ_[p]) + (p : ℚ_[p]) ^ e * ((padicBinomRoot p d k v : ℤ_[p]) : ℚ_[p])) F = 0 := by
    dsimp [F, padicTranslatePoly]
    rw [map_sub, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C]
    simp only [eq_intCast, add_sub_cancel_left]
    rw [mul_pow]
    have hpow : (((padicBinomRoot p d k v : ℤ_[p]) : ℚ_[p])) ^ d = (u : ℚ_[p]) := by
      have h1 := congrArg (fun z : ℤ_[p] => (z : ℚ_[p]))
        (padicBinomRoot_pow p (k := k) (by omega : 1 ≤ d) hv)
      simpa [u] using h1
    rw [hpow]
    push_cast
    ring
  have hmin : IsPrimitiveMinimalPolyQp p F
      ((a : ℚ_[p]) + (p : ℚ_[p]) ^ e * ((padicBinomRoot p d k v : ℤ_[p]) : ℚ_[p])) :=
    ⟨hirr, hprim, hlead_pos, hroot⟩
  -- Height lower bound
  have ha_nat : a.natAbs < p ^ e := by
    have h1 : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha0
    have h2 : (a.natAbs : ℤ) < ((p ^ e : ℕ) : ℤ) := by rw [h1]; push_cast; exact ha1
    exact_mod_cast h2
  have hH_lo : (p ^ e) ^ d ≤ polyHeight F := by
    have h1 := coeff_natAbs_le_polyHeight F 0
    rw [hF_coeff 0] at h1
    simp only [Nat.zero_le, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.sub_zero] at h1
    have had_lt : a.natAbs ^ d < (p ^ e) ^ d :=
      Nat.pow_lt_pow_left ha_nat (by omega)
    have hge : (p ^ e) ^ d * (u - 1) ≤ ((-a) ^ d - (p ^ e : ℤ) ^ d * (u : ℤ)).natAbs := by
      have habs_a : |(-a) ^ d| = (a.natAbs ^ d : ℤ) := by
        rw [abs_pow, abs_neg, ← Int.natCast_natAbs]
      have hneg : (-a) ^ d ≤ (a.natAbs ^ d : ℤ) := by
        rw [← habs_a]
        exact le_abs_self _
      have h1' : (a.natAbs ^ d : ℤ) < (p ^ e : ℤ) ^ d := by exact_mod_cast had_lt
      have hpe_pos : (0 : ℤ) < (p ^ e : ℤ) ^ d :=
        pow_pos (pow_pos (by exact_mod_cast hp_prime.pos) e) d
      have hu1 : (1 : ℤ) ≤ (u : ℤ) := by omega
      have hpos_rhs : (0 : ℤ) ≤ (p ^ e : ℤ) ^ d * (u : ℤ) - (-a) ^ d := by nlinarith
      have hboundZ : (((p ^ e) ^ d * (u - 1) : ℕ) : ℤ) ≤ (p ^ e : ℤ) ^ d * (u : ℤ) - (-a) ^ d := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ u)]
        push_cast
        linarith
      have hnat_eq : ((((-a) ^ d - (p ^ e : ℤ) ^ d * (u : ℤ)).natAbs : ℕ) : ℤ) =
          (p ^ e : ℤ) ^ d * (u : ℤ) - (-a) ^ d := by
        rw [← Int.natAbs_neg, neg_sub, Int.natAbs_of_nonneg hpos_rhs]
      exact_mod_cast (hnat_eq ▸ hboundZ)
    have hle1 : (p ^ e) ^ d ≤ (p ^ e) ^ d * (u - 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    exact le_trans (le_trans hle1 hge) h1
  -- Height upper bound
  have hH_hi : polyHeight F ≤ 2 * u * (2 * p ^ e) ^ d := by
    rw [polyHeight_le_iff]
    intro j
    by_cases hjd : j ≤ d
    · by_cases hj0 : j = 0
      · subst hj0
        rw [hF_coeff 0]
        simp only [Nat.zero_le, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, one_mul,
          Nat.sub_zero]
        have htri : ((-a) ^ d - (p ^ e : ℤ) ^ d * (u : ℤ)).natAbs ≤
            ((-a) ^ d).natAbs + ((p ^ e : ℤ) ^ d * (u : ℤ)).natAbs := Int.natAbs_sub_le _ _
        have h1 : ((-a) ^ d).natAbs = a.natAbs ^ d := by simp [Int.natAbs_pow, Int.natAbs_neg]
        have h2 : ((p ^ e : ℤ) ^ d * (u : ℤ)).natAbs = (p ^ e) ^ d * u := by
          simp [Int.natAbs_mul, Int.natAbs_pow]
        have had_le : a.natAbs ^ d ≤ (p ^ e) ^ d := Nat.pow_le_pow_left (le_of_lt ha_nat) d
        have hpow_le : (p ^ e) ^ d ≤ (2 * p ^ e) ^ d :=
          Nat.pow_le_pow_left (by omega) d
        calc
          ((-a) ^ d - (p ^ e : ℤ) ^ d * (u : ℤ)).natAbs
              ≤ a.natAbs ^ d + (p ^ e) ^ d * u := by rw [← h1, ← h2]; exact htri
          _ ≤ (p ^ e) ^ d + (p ^ e) ^ d * u := by gcongr
          _ ≤ (p ^ e) ^ d * u + (p ^ e) ^ d * u := by
                have : (p ^ e) ^ d ≤ (p ^ e) ^ d * u := Nat.le_mul_of_pos_right _ (by omega)
                omega
          _ = 2 * u * (p ^ e) ^ d := by ring
          _ ≤ 2 * u * (2 * p ^ e) ^ d := by gcongr
      · rw [hF_coeff j]
        simp only [hjd, ↓reduceIte, hj0, sub_zero]
        have habs : ((d.choose j : ℤ) * (-a) ^ (d - j)).natAbs = d.choose j * a.natAbs ^ (d - j) := by
          simp [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg]
        rw [habs]
        have hch : d.choose j ≤ 2 ^ d := le_of_lt (Nat.choose_lt_two_pow d j (by omega))
        have ha_le : a.natAbs ^ (d - j) ≤ (p ^ e) ^ d := by
          calc
            a.natAbs ^ (d - j) ≤ (p ^ e) ^ (d - j) := Nat.pow_le_pow_left (le_of_lt ha_nat) _
            _ ≤ (p ^ e) ^ d := Nat.pow_le_pow_right (by positivity) (Nat.sub_le d j)
        calc
          d.choose j * a.natAbs ^ (d - j) ≤ 2 ^ d * (p ^ e) ^ d := by gcongr
          _ = (2 * p ^ e) ^ d := (mul_pow _ _ _).symm
          _ ≤ 2 * u * (2 * p ^ e) ^ d := Nat.le_mul_of_pos_left _ (by omega)
    · rw [hF_coeff j]
      simp [hjd, show j ≠ 0 by omega]
  exact ⟨hmonic, hdeg, hprim, hirr, hmin, hH_lo, hH_hi⟩

end EffectiveMahlerTNumbers
