import ChallengeDefs
import EffectiveMahlerTNumbers.ComputabilityArch
import EffectiveMahlerTNumbers.ComputabilityPadic
import EffectiveMahlerTNumbers.UniformExactArch
import EffectiveMahlerTNumbers.UniformExactPadic

/-!
# Unified Main Theorem and Corollary 1.2(i)

Combines Theorem 1.1, Corollary 1.2(i)–(ii), and Theorem 1.3 into the single
comparator-verified theorem `EffectiveMahlerTNumbers.theorem_main` with fixed total
Mathlib Turing-computable finite-prefix functionals quantified uniformly over `τ`, `p`,
and `ε`, exact manuscript constants `exactArchC`, `exactArchc`, `exactPadicC`, and
`exactPadicc` from equations (5.5)–(5.6) and (6.19)–(6.20), the real-approximant Koksma
exponent `realKoksmaWStar`, and continuity and injectivity of `Φ_ℂ(ε) = Φ(ε) + i`,
together with the standalone instance `corollary_1_2_i` for `τ_d = 4 d^2`, `ε = (0, 0, ...)`.
-/

namespace EffectiveMahlerTNumbers

private lemma isPrimitiveMinimalPolyR_of_C {F : Polynomial ℤ} {α : ℝ}
    (h : IsPrimitiveMinimalPolyC F (α : ℂ)) : IsPrimitiveMinimalPolyR F α := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  have hC := h.2.2.2
  have heval : Polynomial.aeval (α : ℂ) F = ((Polynomial.aeval α F : ℝ) : ℂ) := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def]
    exact (Polynomial.hom_eval₂ F (Int.castRingHom ℝ) Complex.ofRealHom α).symm
  rw [heval, Complex.ofReal_eq_zero] at hC
  exact hC

/-- Every real algebraic approximant `α ∈ ℝ` is in particular a complex algebraic approximant,
so `w_n^{*,ℝ}(ξ) ≤ w_n^*(ξ)` for all `ξ ∈ ℝ` and `n : ℕ`. -/
theorem realKoksmaWStar_le_koksmaWStar (ξ : ℝ) (n : ℕ) :
    realKoksmaWStar ξ n ≤ koksmaWStar (ξ : ℂ) n := by
  apply sSup_le_sSup
  rintro x ⟨w, rfl, hinf⟩
  refine ⟨w, rfl, (hinf.image Complex.ofReal_injective.injOn).mono ?_⟩
  rintro _ ⟨α, ⟨F, hmin, hdeg, hpos, hlt⟩, rfl⟩
  have heval : Polynomial.aeval (α : ℂ) F = 0 := by
    have h1 : Polynomial.aeval (α : ℂ) F = ((Polynomial.aeval α F : ℝ) : ℂ) := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def]
      exact (Polynomial.hom_eval₂ F (Int.castRingHom ℝ) Complex.ofRealHom α).symm
    rw [h1, hmin.2.2.2, Complex.ofReal_zero]
  have hnorm : ‖(ξ : ℂ) - (α : ℂ)‖ = |ξ - α| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact ⟨F, ⟨hmin.1, hmin.2.1, hmin.2.2.1, heval⟩, hdeg, by rwa [hnorm], by rwa [hnorm]⟩

private theorem arch_exact_core (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) :
    let Φ : (ℕ → Bool) → ℝ := archPhi (archTauMono τ)
    Continuous Φ ∧ Function.Injective Φ ∧
    (∀ ε, (5 : ℝ) / 4 < Φ ε ∧ Φ ε < (7 : ℝ) / 4) ∧
    (∀ ε M, 1 ≤ M →
      |Φ ε - (archRatApprox (archTauMono τ) ε M : ℝ)| < (2 : ℝ)⁻¹ ^ M) ∧
    (∀ ε,
      IsRealTNumber (Φ ε) ∧
      (∀ d ≥ 2, ((τ d - 1 : ℕ) : EReal) ≤ realKoksmaWStar (Φ ε) d ∧
                realKoksmaWStar (Φ ε) d ≤ koksmaWStar (Φ ε : ℂ) d ∧
                koksmaWStar (Φ ε : ℂ) d ≤ mahlerW (Φ ε : ℂ) d) ∧
      (∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
        exactArchc τ n * (polyHeight P : ℝ) ^ (-(exactArchC τ n : ℝ)) ≤
          |Polynomial.aeval (Φ ε) P|)) ∧
    (let ΦC : (ℕ → Bool) → ℂ := fun ε => (Φ ε : ℂ) + Complex.I;
      Continuous ΦC ∧ Function.Injective ΦC ∧
      ∀ ε,
        let ζ : ℂ := ΦC ε
        ζ.im ≠ 0 ∧
        IsComplexTNumber ζ ∧
        (∀ d ≥ 2, (((τ d - 2 : ℕ) : ℝ) / 2 : EReal) ≤ mahlerW ζ (2 * d)) ∧
        (∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
          (exactArchc τ (2 * n) /
            ((3 : ℝ) ^ (n + 1) * (4 : ℝ) ^ ((2 * n + 2 : ℝ) * (exactArchC τ (2 * n) : ℝ)))) *
            (polyHeight P : ℝ) ^ (-(2 * (exactArchC τ (2 * n) : ℝ) + 1)) ≤
              ‖Polynomial.aeval ζ P‖)) := by
  let τ' : ℕ → ℕ := archTauMono τ
  have hτ_le_τ' : ∀ d ≥ 2, τ d ≤ τ' d := fun d hd =>
    Finset.le_sup (f := τ) (Finset.mem_Icc.mpr ⟨hd, le_rfl⟩)
  have hτ' : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ' d := fun d hd =>
    le_trans (hτ d hd) (hτ_le_τ' d hd)
  have hτ'_mono : ∀ d₁ d₂, 2 ≤ d₁ → d₁ ≤ d₂ → τ' d₁ ≤ τ' d₂ := by
    intro d₁ d₂ _ hle
    exact Finset.sup_mono (Finset.Icc_subset_Icc_right hle)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (lemma_4_1_iv hτ').2.2
  · exact (lemma_4_1_iv hτ').2.1
  · intro ε; exact (lemma_4_1_iii hτ' ε).1
  · intro ε M hM; exact lemma_4_3_ii hτ' ε hM
  · -- Real T-number properties
    intro ε
    have hmeas_real : ∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
        archc τ' hτ' n * (polyHeight P : ℝ) ^ (-archC τ' n) ≤ |Polynomial.aeval (archPhi τ' ε) P| :=
      fun n hn P hP0 hPdeg => proposition_5_3 hτ' hτ'_mono ε hn P hP0 hPdeg
    have hmeas : ∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
        exactArchc τ n * (polyHeight P : ℝ) ^ (-(exactArchC τ n : ℝ)) ≤
          |Polynomial.aeval (archPhi τ' ε) P| := by
      intro n hn P hP0 hPdeg
      have hc_eq : archc τ' hτ' n = exactArchc τ n := archc_eq_exactArchc τ hτ hn
      have hC_eq : (exactArchC τ n : ℝ) = archC τ' n := archCRat_eq_archC τ' n
      rw [← hc_eq, hC_eq]
      exact hmeas_real n hn P hP0 hPdeg
    have htrans : ∀ d ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ d →
        Polynomial.aeval (archPhi τ' ε : ℂ) P ≠ 0 := by
      intro d hd P hP0 hPdeg h0
      have h1 := hmeas_real d hd P hP0 hPdeg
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
    have hkoksma : ∀ d ≥ 2, ((τ d - 1 : ℕ) : EReal) ≤ realKoksmaWStar (archPhi τ' ε) d ∧
        realKoksmaWStar (archPhi τ' ε) d ≤ koksmaWStar (archPhi τ' ε : ℂ) d ∧
        koksmaWStar (archPhi τ' ε : ℂ) d ≤ mahlerW (archPhi τ' ε : ℂ) d := by
      intro d hd
      refine ⟨?_, realKoksmaWStar_le_koksmaWStar (archPhi τ' ε) d,
        koksmaWStar_le_mahlerW (archPhi τ' ε) d (htrans d (by omega))⟩
      apply le_sSup
      refine ⟨((τ d - 1 : ℕ) : ℝ), by simp, ?_⟩
      set S_k := { k : ℕ | (archEnv τ' k).deg = d }
      have hSk_inf : S_k.Infinite := by
        rw [Set.infinite_iff_exists_gt]
        intro K
        rcases lemma_4_2_i hτ' hd (K + 1) with ⟨k, hk_ge, hk_deg⟩
        exact ⟨k, hk_deg, by omega⟩
      have hinj_α : Function.Injective (fun k => (archTreeNode τ' ε k).val) :=
        (archTree_val_strictMono hτ' ε).injective
      refine (hSk_inf.image hinj_α.injOn).mono ?_
      rintro _ ⟨k, hk_deg, rfl⟩
      have hk_inv := lemma_4_1_i hτ' ε k
      have hphi_k := (lemma_4_1_iii hτ' ε).2 k
      refine ⟨(archTreeNode τ' ε k).poly, isPrimitiveMinimalPolyR_of_C hk_inv.minPoly,
        by rw [hk_inv.deg_eq, hk_deg], ?_, ?_⟩
      · have hH_pos : (0 : ℝ) < ((archTreeNode τ' ε k).height : ℝ) := by
          have := archEnv_hLow_pos τ' k
          exact_mod_cast lt_of_lt_of_le (by omega) (le_trans hk_inv.h_ge_low hk_inv.h_ge_formula)
        have hlo := hphi_k.1
        have hpos : 0 < archPhi τ' ε - (archTreeNode τ' ε k).val := by
          have : (0 : ℝ) < (1 / 8 : ℝ) * ((archTreeNode τ' ε k).height : ℝ) ^ (-(τ' (archEnv τ' k).deg : ℤ)) := by
            positivity
          linarith
        rw [abs_of_pos hpos]; exact hpos
      · have hH1 : (1 : ℝ) ≤ ((archTreeNode τ' ε k).height : ℝ) := by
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
        have hheight_eq : polyHeight (archTreeNode τ' ε k).poly = (archTreeNode τ' ε k).height :=
          (archTreeNode_height_eq τ' ε k).symm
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
        exact hmeas_real n hn P hP0 hPdeg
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
        exact le_trans hcoe (le_trans hkw.1 (le_trans hkw.2.1 hkw.2.2))
    exact ⟨hisT, hkoksma, hmeas⟩
  · -- Complex non-real extension Φ_ℂ(ε) = Φ(ε) + i
    refine ⟨(Complex.continuous_ofReal.comp (lemma_4_1_iv hτ').2.2).add continuous_const,
      fun ε₁ ε₂ h => (lemma_4_1_iv hτ').2.1 (Complex.ofReal_injective (add_right_cancel h)), ?_⟩
    intro ε
    set ξ : ℝ := archPhi τ' ε
    set ζ : ℂ := (ξ : ℂ) + Complex.I
    have hξ_bds := (lemma_4_1_iii hτ' ε).1
    have hζ_im : ζ.im ≠ 0 := by simp [ζ]
    have hζ_meas_real : ∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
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
    have hζ_meas : ∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
        (exactArchc τ (2 * n) /
            ((3 : ℝ) ^ (n + 1) * (4 : ℝ) ^ ((2 * n + 2 : ℝ) * (exactArchC τ (2 * n) : ℝ)))) *
          (polyHeight P : ℝ) ^ (-(2 * (exactArchC τ (2 * n) : ℝ) + 1)) ≤ ‖Polynomial.aeval ζ P‖ := by
      intro n hn P hP0 hPdeg
      have hc_eq : archc τ' hτ' (2 * n) = exactArchc τ (2 * n) :=
        archc_eq_exactArchc τ hτ (show 1 ≤ 2 * n by omega)
      have hC_eq : (exactArchC τ (2 * n) : ℝ) = archC τ' (2 * n) := archCRat_eq_archC τ' (2 * n)
      rw [← hc_eq, hC_eq]
      exact hζ_meas_real n hn P hP0 hPdeg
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
          have hm := hζ_meas_real (2 * d) (by omega) Gk hGk0 hGk_deg
          have hc := archc_pos hτ' (show 1 ≤ 2 * (2 * d) by omega)
          have hHG_pos : (0 : ℝ) < (polyHeight Gk : ℝ) := by
            exact_mod_cast lt_of_lt_of_le zero_lt_one (polyHeight_pos_of_ne_zero hGk0)
          push_cast at hm
          have hpos : 0 < (archc τ' hτ' (2 * (2 * d)) /
              ((3 : ℝ) ^ (2 * d + 1) * (4 : ℝ) ^ ((2 * (2 * d) + 2 : ℝ) * archC τ' (2 * (2 * d))))) *
              (polyHeight Gk : ℝ) ^ (-(2 * archC τ' (2 * (2 * d)) + 1)) := by positivity
          linarith
        refine ⟨hGk0, hGk_deg, hGk_pos, ?_⟩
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
          (by positivity) (by linarith) (hζ_meas_real n hn)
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

/-- Theorem 1.1 and Corollary 1.2(ii) asserting the closed-form rational transcendence-measure
exponent (5.5), the real-approximant Koksma chain `τ_d - 1 ≤ w_d^{*,ℝ}(ξ) ≤ w_d^*(ξ) ≤ w_d(ξ)`,
continuity and injectivity of `Φ_ℂ(ε) = Φ(ε) + i`, and conditional Mathlib computability. -/
theorem theorem_1_1_and_cor_1_2_strict (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) :
    let τtilde : ℕ → ℕ := fun d => (Finset.Icc 2 d).sup τ
    let E : ℕ → ℕ := fun n => ∏ d ∈ Finset.Icc 2 n, (d * τtilde d)
    ∃ (Φ : (ℕ → Bool) → ℝ) (c C : ℕ → ℚ) (L : ℕ → ℕ) (r : List Bool → ℕ → ℚ),
      Continuous Φ ∧ Function.Injective Φ ∧
      (∀ ε, (5 : ℝ) / 4 < Φ ε ∧ Φ ε < (7 : ℝ) / 4) ∧
      (∀ n ≥ 1, (0 : ℚ) < c n ∧ (0 : ℚ) < C n) ∧
      (∀ n ≥ 1, C n = 2 * (n : ℚ) * ((n : ℚ) + 3 / 2) ^ 2 * (E n : ℚ) + (n : ℚ) + 3 / 2) ∧
      (Computable τ → ComputableRat c ∧ ComputableRat C ∧ Computable L ∧ ComputableRat₂ r) ∧
      (∀ ε M, 1 ≤ M →
        |Φ ε - (r (List.ofFn (fun i : Fin (L M) => ε i)) M : ℝ)| < (2 : ℝ)⁻¹ ^ M) ∧
      (∀ ε,
        IsRealTNumber (Φ ε) ∧
        (∀ d ≥ 2, ((τ d - 1 : ℕ) : EReal) ≤ realKoksmaWStar (Φ ε) d ∧
                  realKoksmaWStar (Φ ε) d ≤ koksmaWStar (Φ ε : ℂ) d ∧
                  koksmaWStar (Φ ε : ℂ) d ≤ mahlerW (Φ ε : ℂ) d) ∧
        (∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
          (c n : ℝ) * (polyHeight P : ℝ) ^ (-(C n : ℝ)) ≤ |Polynomial.aeval (Φ ε) P|)) ∧
      (let ΦC : (ℕ → Bool) → ℂ := fun ε => (Φ ε : ℂ) + Complex.I;
        Continuous ΦC ∧ Function.Injective ΦC ∧
        ∀ ε,
          let ζ : ℂ := ΦC ε
          ζ.im ≠ 0 ∧
          IsComplexTNumber ζ ∧
          (∀ d ≥ 2, (((τ d - 2 : ℕ) : ℝ) / 2 : EReal) ≤ mahlerW ζ (2 * d)) ∧
          (∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
            ((c (2 * n) : ℝ) / ((3 : ℝ) ^ (n + 1) * (4 : ℝ) ^ ((2 * n + 2 : ℝ) * (C (2 * n) : ℝ)))) *
              (polyHeight P : ℝ) ^ (-(2 * (C (2 * n) : ℝ) + 1)) ≤ ‖Polynomial.aeval ζ P‖)) := by
  let τ' : ℕ → ℕ := archTauMono τ
  have hτ_le_τ' : ∀ d ≥ 2, τ d ≤ τ' d := fun d hd =>
    Finset.le_sup (f := τ) (Finset.mem_Icc.mpr ⟨hd, le_rfl⟩)
  have hτ' : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ' d := fun d hd =>
    le_trans (hτ d hd) (hτ_le_τ' d hd)
  have hτ'_mono : ∀ d₁ d₂, 2 ≤ d₁ → d₁ ≤ d₂ → τ' d₁ ≤ τ' d₂ := by
    intro d₁ d₂ _ hle
    exact Finset.sup_mono (Finset.Icc_subset_Icc_right hle)
  rcases arch_exact_core τ hτ with ⟨hcont, hinj, hrange, happrox, hreal, hCcont, hCinj, hcomplex⟩
  refine ⟨archPhi τ', archcRat τ' hτ', archCRat τ', archModulus, archRatApproxPrefix τ',
    hcont, hinj, hrange,
    fun n hn => ⟨archcRat_pos hτ' hn, archCRat_pos hτ' hn⟩,
    fun _ _ => rfl,
    fun hτc => by
      have hτ'c : Computable τ' := computable_archTauMono hτc
      exact ⟨computableRat_archcRat hτ' hτ'c, computableRat_archCRat hτ'c,
        computable_archModulus, computableRat_archRatApproxPrefix hτ'c⟩,
    fun ε M hM => by
      rw [archRatApproxPrefix_eq]
      exact happrox ε M hM,
    fun ε => by
      rcases hreal ε with ⟨hisT, hkoksma, hmeas_ex⟩
      refine ⟨hisT, hkoksma, fun n hn P hP0 hPdeg => ?_⟩
      have hc_eq : archc τ' hτ' n = exactArchc τ n := archc_eq_exactArchc τ hτ hn
      have hH_pos : (0 : ℝ) < (polyHeight P : ℝ) := by
        exact_mod_cast lt_of_lt_of_le zero_lt_one (polyHeight_pos_of_ne_zero hP0)
      exact le_trans
        (mul_le_mul_of_nonneg_right (hc_eq ▸ archcRat_le_archc hτ' hn) (Real.rpow_pos_of_pos hH_pos _).le)
        (hmeas_ex n hn P hP0 hPdeg),
    hCcont, hCinj, fun ε => by
      rcases hcomplex ε with ⟨him, hisT, hw, hmeas_ex⟩
      refine ⟨him, hisT, hw, fun n hn P hP0 hPdeg => ?_⟩
      have hc_eq : archc τ' hτ' (2 * n) = exactArchc τ (2 * n) :=
        archc_eq_exactArchc τ hτ (show 1 ≤ 2 * n by omega)
      have hH_pos : (0 : ℝ) < (polyHeight P : ℝ) := by
        exact_mod_cast lt_of_lt_of_le zero_lt_one (polyHeight_pos_of_ne_zero hP0)
      have hden_pos : (0 : ℝ) < (3 : ℝ) ^ (n + 1) * (4 : ℝ) ^ ((2 * n + 2 : ℝ) * (exactArchC τ (2 * n) : ℝ)) := by
        positivity
      have hdiv_le := div_le_div_of_nonneg_right (hc_eq ▸ archcRat_le_archc hτ' (show 1 ≤ 2 * n by omega)) hden_pos.le
      exact le_trans
        (mul_le_mul_of_nonneg_right hdiv_le (Real.rpow_pos_of_pos hH_pos _).le)
        (hmeas_ex n hn P hP0 hPdeg)⟩

private theorem padic_exact_core (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] :
    let τ' := padicTauTilde τ
    have hτ' : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ' d := fun d hd => padicTauTilde_ge_four_sq τ hτ hd
    let Φp : (ℕ → Bool) → ℤ_[p] := padicPhi τ' hτ' p
    Continuous Φp ∧ Function.Injective Φp ∧
    (∀ ε M, 1 ≤ M →
      ‖((Φp ε : ℤ_[p]) : ℚ_[p]) - (padicA τ' p ε M : ℚ_[p])‖ < (p : ℝ)⁻¹ ^ M) ∧
    (∀ ε,
      IsPadicTNumber p ((Φp ε : ℤ_[p]) : ℚ_[p]) ∧
      (∀ d ≥ 2, ((τ d - 1 : ℕ) : EReal) ≤ padicKoksmaWStar p ((Φp ε : ℤ_[p]) : ℚ_[p]) d ∧
                padicKoksmaWStar p ((Φp ε : ℤ_[p]) : ℚ_[p]) d ≤ padicMahlerW p ((Φp ε : ℤ_[p]) : ℚ_[p]) d) ∧
      (∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
        exactPadicc τ p n * (polyHeight P : ℝ) ^ (-(exactPadicC τ n : ℝ)) ≤
          ‖Polynomial.aeval ((Φp ε : ℤ_[p]) : ℚ_[p]) P‖)) := by
  intro τ' hτ'
  have hτ'_mono : ∀ d₁ d₂, 2 ≤ d₁ → d₁ ≤ d₂ → τ' d₁ ≤ τ' d₂ := fun _ _ _ h => padicTauTilde_mono τ h
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  refine ⟨padicPhi_continuous τ' hτ' p, padicPhi_injective τ' hτ' p,
    fun ε M hM => lemma_6_2_iv_approx τ' hτ' p ε M hM, ?_⟩
  intro ε
  have hmeas : ∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
      padicCConst τ' hτ' p n * (polyHeight P : ℝ) ^ (-padicCExp τ' n) ≤
        ‖Polynomial.aeval ((padicPhi τ' hτ' p ε : ℤ_[p]) : ℚ_[p]) P‖ :=
    fun n hn P hP0 hPdeg => proposition_6_5 τ' hτ' hτ'_mono p ε hn P hP0 hPdeg
  have hmeas_exact : ∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
      exactPadicc τ p n * (polyHeight P : ℝ) ^ (-(exactPadicC τ n : ℝ)) ≤
        ‖Polynomial.aeval ((padicPhi τ' hτ' p ε : ℤ_[p]) : ℚ_[p]) P‖ := by
    intro n hn P hP0 hPdeg
    have hc_eq : padicCConst τ' hτ' p n = exactPadicc τ p n := padicCConst_eq_exactPadicc τ hτ p hn
    have hC_eq : (exactPadicC τ n : ℝ) = padicCExp τ' n := padicCExpRat_eq τ' n
    rw [← hc_eq, hC_eq]
    exact hmeas n hn P hP0 hPdeg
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
  refine ⟨⟨?_, ?_⟩, hw_bounds, hmeas_exact⟩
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

/-- Unified main theorem (Theorem 1.1, Corollary 1.2, and Theorem 1.3), matching
`comparator/Challenge.lean` identically. -/
theorem theorem_main :
    ∃ (cApprox : List ℕ → ℕ → ℕ → ℚ)
      (CF : List ℕ → ℕ → ℚ)
      (rF : List ℕ → List Bool → ℕ → ℚ)
      (cpApprox : List ℕ → ℕ → ℕ → ℕ → ℚ)
      (CpF : List ℕ → ℕ → ℚ)
      (bF : List ℕ → ℕ → List Bool → ℕ → ℤ),
      ComputableRat (fun x : List ℕ × ℕ × ℕ => cApprox x.1 x.2.1 x.2.2) ∧
      ComputableRat₂ CF ∧
      ComputableRat (fun x : List ℕ × List Bool × ℕ => rF x.1 x.2.1 x.2.2) ∧
      ComputableRat (fun x : List ℕ × ℕ × ℕ × ℕ => cpApprox x.1 x.2.1 x.2.2.1 x.2.2.2) ∧
      ComputableRat₂ CpF ∧
      Computable (fun x : List ℕ × ℕ × List Bool × ℕ => bF x.1 x.2.1 x.2.2.1 x.2.2.2) ∧
      (∀ (τ : ℕ → ℕ), (∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) →
        let tauPref : ℕ → List ℕ := fun k => List.ofFn (fun i : Fin k => τ i)
        let bitPref : (ℕ → Bool) → ℕ → List Bool := fun ε k => List.ofFn (fun i : Fin k => ε i)
        (∀ n ≥ 1,
          (0 : ℚ) < exactArchC τ n ∧
          CF (tauPref (n + 1)) n = exactArchC τ n ∧
          exactArchC τ n =
            2 * (n : ℚ) * ((n : ℚ) + 3 / 2) ^ 2 * (exactExpE τ n : ℚ) + (n : ℚ) + 3 / 2 ∧
          (0 : ℝ) < exactArchc τ n ∧
          (∀ M ≥ 1,
            let q := cApprox (tauPref (n + 1)) n M
            (0 : ℚ) < q ∧ (q : ℝ) ≤ exactArchc τ n ∧
            |exactArchc τ n - (q : ℝ)| < (2 : ℝ)⁻¹ ^ M)) ∧
        (∀ n ≥ 1,
          (0 : ℚ) < exactPadicC τ n ∧
          CpF (tauPref (n + 1)) n = exactPadicC τ n ∧
          exactPadicC τ n =
            2 * (n : ℚ) * ((n : ℚ) + 3 / 2) ^ 2 * (exactExpE τ n : ℚ) + (n : ℚ) + 5 / 2) ∧
        (∀ p : ℕ, p.Prime → ∀ n ≥ 1,
          (0 : ℝ) < exactPadicc τ p n ∧
          (∀ M ≥ 1,
            let q := cpApprox (tauPref (n + 1)) p n M
            (0 : ℚ) < q ∧ (q : ℝ) ≤ exactPadicc τ p n ∧
            |exactPadicc τ p n - (q : ℝ)| < (2 : ℝ)⁻¹ ^ M)) ∧
        (∃ (Φ : (ℕ → Bool) → ℝ),
          Continuous Φ ∧ Function.Injective Φ ∧
          (∀ ε, (5 : ℝ) / 4 < Φ ε ∧ Φ ε < (7 : ℝ) / 4) ∧
          (∀ ε M, 1 ≤ M →
            |Φ ε - (rF (tauPref (M + 2)) (bitPref ε M) M : ℝ)| < (2 : ℝ)⁻¹ ^ M) ∧
          (∀ ε,
            IsRealTNumber (Φ ε) ∧
            (∀ d ≥ 2, ((τ d - 1 : ℕ) : EReal) ≤ realKoksmaWStar (Φ ε) d ∧
                      realKoksmaWStar (Φ ε) d ≤ koksmaWStar (Φ ε : ℂ) d ∧
                      koksmaWStar (Φ ε : ℂ) d ≤ mahlerW (Φ ε : ℂ) d) ∧
            (∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
              exactArchc τ n * (polyHeight P : ℝ) ^ (-(exactArchC τ n : ℝ)) ≤
                |Polynomial.aeval (Φ ε) P|)) ∧
          (let ΦC : (ℕ → Bool) → ℂ := fun ε => (Φ ε : ℂ) + Complex.I;
            Continuous ΦC ∧ Function.Injective ΦC ∧
            ∀ ε,
              let ζ : ℂ := ΦC ε
              ζ.im ≠ 0 ∧
              IsComplexTNumber ζ ∧
              (∀ d ≥ 2, (((τ d - 2 : ℕ) : ℝ) / 2 : EReal) ≤ mahlerW ζ (2 * d)) ∧
              (∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
                (exactArchc τ (2 * n) /
                  ((3 : ℝ) ^ (n + 1) * (4 : ℝ) ^ ((2 * n + 2 : ℝ) * (exactArchC τ (2 * n) : ℝ)))) *
                  (polyHeight P : ℝ) ^ (-(2 * (exactArchC τ (2 * n) : ℝ) + 1)) ≤
                    ‖Polynomial.aeval ζ P‖))) ∧
        (∀ (p : ℕ) [Fact p.Prime],
          ∃ (Φp : (ℕ → Bool) → ℤ_[p]),
            Continuous Φp ∧ Function.Injective Φp ∧
            (∀ ε M, 1 ≤ M →
              ‖((Φp ε : ℤ_[p]) : ℚ_[p]) -
                (bF (tauPref (M + 2)) p (bitPref ε M) M : ℚ_[p])‖ < (p : ℝ)⁻¹ ^ M) ∧
            (∀ ε,
              IsPadicTNumber p ((Φp ε : ℤ_[p]) : ℚ_[p]) ∧
              (∀ d ≥ 2, ((τ d - 1 : ℕ) : EReal) ≤ padicKoksmaWStar p ((Φp ε : ℤ_[p]) : ℚ_[p]) d ∧
                        padicKoksmaWStar p ((Φp ε : ℤ_[p]) : ℚ_[p]) d ≤ padicMahlerW p ((Φp ε : ℤ_[p]) : ℚ_[p]) d) ∧
              (∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
                exactPadicc τ p n * (polyHeight P : ℝ) ^ (-(exactPadicC τ n : ℝ)) ≤
                  ‖Polynomial.aeval ((Φp ε : ℤ_[p]) : ℚ_[p]) P‖)))) := by
  refine ⟨archCApproxUniform, archCFUniform, archRFUniform,
    padicCApproxUniform, padicCFUniform, padicBFUniform,
    computableRat_archCApproxUniform, computableRat₂_archCFUniform, computableRat_archRFUniform,
    computableRat_padicCApproxUniform, computableRat₂_padicCFUniform, computable_padicBFUniform, ?_⟩
  intro τ hτ
  let τ' : ℕ → ℕ := archTauMono τ
  have hτ' : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ' d := fun d hd =>
    le_trans (hτ d hd) (Finset.le_sup (f := τ) (Finset.mem_Icc.mpr ⟨hd, le_rfl⟩))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have hc_eq : archc τ' hτ' n = exactArchc τ n := archc_eq_exactArchc τ hτ hn
    exact ⟨archCRat_pos hτ' hn, archCFUniform_eq τ hτ n, rfl,
      hc_eq ▸ archc_pos hτ' hn, fun M _ => archCApproxUniform_spec τ hτ hn M⟩
  · intro n hn
    exact ⟨padicCExpRat_pos (padicTauTilde τ) (fun d hd => padicTauTilde_ge_four_sq τ hτ hd) hn,
      padicCFUniform_eq τ hτ n, rfl⟩
  · intro p hp n hn
    haveI : Fact p.Prime := ⟨hp⟩
    have hc_eq : padicCConst (padicTauTilde τ) (fun d hd => padicTauTilde_ge_four_sq τ hτ hd) p n =
        exactPadicc τ p n := padicCConst_eq_exactPadicc τ hτ p hn
    exact ⟨hc_eq ▸ padicCConst_pos (padicTauTilde τ) (fun d hd => padicTauTilde_ge_four_sq τ hτ hd) p hn,
      fun M _ => padicCApproxUniform_spec τ hτ p hp hn M⟩
  · rcases arch_exact_core τ hτ with ⟨hcont, hinj, hrange, happrox, hreal, hcomplex⟩
    refine ⟨archPhi τ', hcont, hinj, hrange, ?_, hreal, hcomplex⟩
    intro ε M hM
    rw [archRFUniform_eq τ hτ ε M]
    exact happrox ε M hM
  · intro p _
    let τp := padicTauTilde τ
    have hτp : ∀ d ≥ 2, 4 * d ^ 2 ≤ τp d := fun d hd => padicTauTilde_ge_four_sq τ hτ hd
    rcases padic_exact_core τ hτ p with ⟨hcont, hinj, happrox, hpadic⟩
    refine ⟨padicPhi τp hτp p, hcont, hinj, ?_, hpadic⟩
    intro ε M hM
    rw [padicBFUniform_eq τ hτ p ε M]
    exact happrox ε M hM

private lemma computableRat_archR_spec
    (rF : List ℕ → List Bool → ℕ → ℚ)
    (hrF : ComputableRat (fun x : List ℕ × List Bool × ℕ => rF x.1 x.2.1 x.2.2))
    (tp : ℕ → List ℕ) (htp : Primrec tp)
    (rep : ℕ → List Bool) (hrep : Primrec rep) :
    ComputableRat (fun M => rF (tp (M + 2)) (rep M) M) := by
  have harg : Computable (fun M : ℕ => (tp (M + 2), rep M, M)) :=
    ((htp.comp (Primrec.succ.comp (Primrec.succ.comp Primrec.id))).to_comp).pair
      (hrep.to_comp.pair Computable.id)
  exact ⟨hrF.1.comp harg, hrF.2.comp harg⟩

private lemma computableRat₂_archCApprox_spec
    (cApproxF : List ℕ → ℕ → ℕ → ℚ)
    (hcApproxF : ComputableRat (fun x : List ℕ × ℕ × ℕ => cApproxF x.1 x.2.1 x.2.2))
    (tp : ℕ → List ℕ) (htp : Primrec tp) :
    ComputableRat₂ (fun n M => cApproxF (tp (n + 1)) n M) := by
  have harg : Computable (fun p : ℕ × ℕ => (tp (p.1 + 1), p.1, p.2)) :=
    ((htp.comp (Primrec.succ.comp Primrec.fst)).to_comp).pair
      (Computable.fst.pair Computable.snd)
  exact ⟨hcApproxF.1.comp harg, hcApproxF.2.comp harg⟩

/-- **Corollary 1.2(i) (Bugeaud's Problem 10, canonical instance `τ_d = 4 d^2`, `ε = (0, 0, ...)`)**:
There exists a real Mahler T-number `ξ ∈ (5/4, 7/4)` with formally Turing-computable rational
approximants `r₀ : ℕ → ℚ` (`|ξ - r₀ M| < 2^{-M}` for all `M ≥ 1`), the exact closed-form
transcendence-measure constants `exactArchc τ n` (with formally Turing-computable positive lower
dyadic approximants `cApprox : ℕ → ℕ → ℚ` satisfying `|exactArchc τ n - cApprox n M| < 2^{-M}`)
and `exactArchC τ n` (with formally Turing-computable `C : ℕ → ℚ` equal to `exactArchC τ n` and
explicit closed-form exponent (5.5)), lower bounds `4 d^2 - 1 ≤ w_d^{*,ℝ}(ξ) ≤ w_d^*(ξ) ≤ w_d(ξ)`
for all `d ≥ 2`, and whose complex translate `ζ = ξ + i ∈ ℂ \ ℝ` is a non-real complex Mahler
T-number with `w_{2d}(ζ) ≥ (4 d^2 - 2)/2` and explicit effective transcendence measures with
`exactArchc τ (2 * n)` and `exactArchC τ (2 * n)`. -/
theorem corollary_1_2_i :
    let τ : ℕ → ℕ := fun d => 4 * d ^ 2
    ∃ (ξ : ℝ) (r₀ : ℕ → ℚ) (cApprox : ℕ → ℕ → ℚ) (C : ℕ → ℚ),
      (5 : ℝ) / 4 < ξ ∧ ξ < (7 : ℝ) / 4 ∧
      ComputableRat r₀ ∧ ComputableRat₂ cApprox ∧ ComputableRat C ∧
      (∀ n ≥ 1,
        (0 : ℚ) < exactArchC τ n ∧
        C n = exactArchC τ n ∧
        exactArchC τ n =
          2 * (n : ℚ) * ((n : ℚ) + 3 / 2) ^ 2 * (exactExpE τ n : ℚ) + (n : ℚ) + 3 / 2 ∧
        (0 : ℝ) < exactArchc τ n ∧
        (∀ M ≥ 1,
          (0 : ℚ) < cApprox n M ∧ (cApprox n M : ℝ) ≤ exactArchc τ n ∧
          |exactArchc τ n - (cApprox n M : ℝ)| < (2 : ℝ)⁻¹ ^ M)) ∧
      (∀ M ≥ 1, |ξ - (r₀ M : ℝ)| < (2 : ℝ)⁻¹ ^ M) ∧
      IsRealTNumber ξ ∧
      (∀ d ≥ 2, ((4 * d ^ 2 - 1 : ℕ) : EReal) ≤ realKoksmaWStar ξ d ∧
                realKoksmaWStar ξ d ≤ koksmaWStar (ξ : ℂ) d ∧
                koksmaWStar (ξ : ℂ) d ≤ mahlerW (ξ : ℂ) d) ∧
      (∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
        exactArchc τ n * (polyHeight P : ℝ) ^ (-(exactArchC τ n : ℝ)) ≤
          |Polynomial.aeval ξ P|) ∧
      (let ζ : ℂ := (ξ : ℂ) + Complex.I;
        ζ.im ≠ 0 ∧
        IsComplexTNumber ζ ∧
        (∀ d ≥ 2, (((4 * d ^ 2 - 2 : ℕ) : ℝ) / 2 : EReal) ≤ mahlerW ζ (2 * d)) ∧
        (∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
          (exactArchc τ (2 * n) /
            ((3 : ℝ) ^ (n + 1) * (4 : ℝ) ^ ((2 * n + 2 : ℝ) * (exactArchC τ (2 * n) : ℝ)))) *
            (polyHeight P : ℝ) ^ (-(2 * (exactArchC τ (2 * n) : ℝ) + 1)) ≤
              ‖Polynomial.aeval ζ P‖)) := by
  intro τ
  have hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d := fun _ _ => le_rfl
  rcases theorem_main with
    ⟨cApproxF, CF, rF, _, _, _, hcApproxF_comp, hCF_comp, hrF_comp, _, _, _, hmain⟩
  rcases hmain τ hτ with ⟨hArchConst, _, _, hArchObj, _⟩
  rcases hArchObj with ⟨Φ, _, _, hrange, happrox, hreal, _, _, hcomplex⟩
  let tauPref : ℕ → List ℕ := fun k => List.ofFn (fun i : Fin k => τ i)
  let ε0 : ℕ → Bool := fun _ => false
  let r₀ : ℕ → ℚ := fun M => rF (tauPref (M + 2)) (List.replicate M false) M
  let cApprox : ℕ → ℕ → ℚ := fun n M => cApproxF (tauPref (n + 1)) n M
  let C : ℕ → ℚ := fun n => CF (tauPref (n + 1)) n
  have htauPref_prim : Primrec tauPref := by
    have hstep : Primrec (fun p : ℕ × (ℕ × List ℕ) =>
        (p.2.1 + 1, 4 * (p.2.1 * p.2.1) :: p.2.2)) :=
      Primrec.pair
        (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.list_cons.comp
          (Primrec.nat_mul.comp (Primrec.const 4)
            (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)))
          (Primrec.snd.comp Primrec.snd))
    have hiter : Primrec (fun k : ℕ =>
        ((fun st : ℕ × List ℕ => (st.1 + 1, 4 * (st.1 * st.1) :: st.2))^[k] (0, ([] : List ℕ))).2.reverse) :=
      Primrec.list_reverse.comp
        (Primrec.snd.comp
          (Primrec.nat_iterate Primrec.id (Primrec.const (0, ([] : List ℕ))) hstep))
    have hiter_eq : ∀ k : ℕ,
        ((fun st : ℕ × List ℕ => (st.1 + 1, 4 * (st.1 * st.1) :: st.2))^[k] (0, ([] : List ℕ))) =
          (k, (tauPref k).reverse) := by
      intro k
      induction k with
      | zero => simp [tauPref]
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        refine Prod.ext rfl ?_
        have hsq : 4 * (n * n) = τ n := by dsimp [τ]; ring
        rw [hsq]
        have hofFn : tauPref (n + 1) = tauPref n ++ [τ n] := by
          apply List.ext_getElem
          · simp [tauPref]
          · intro i h1 h2
            simp only [tauPref, List.getElem_ofFn, List.getElem_append, List.length_ofFn,
              List.getElem_singleton]
            split_ifs with hi
            · rfl
            · have h1' : i < n + 1 := by simpa [tauPref] using h1
              have hi' : i = n := by omega
              subst hi'
              rfl
        rw [hofFn, List.reverse_append, List.reverse_singleton, List.singleton_append]
    have heq : tauPref = fun k : ℕ =>
        ((fun st : ℕ × List ℕ => (st.1 + 1, 4 * (st.1 * st.1) :: st.2))^[k] (0, ([] : List ℕ))).2.reverse := by
      funext k
      rw [hiter_eq k, List.reverse_reverse]
    rw [heq]
    exact hiter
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
  have hrep_eq : ∀ M, List.ofFn (fun _ : Fin M => false) = List.replicate M false := by
    intro M
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  have hr₀_comp : ComputableRat r₀ :=
    computableRat_archR_spec rF hrF_comp tauPref htauPref_prim
      (fun k => List.replicate k false) hrep_prim
  have hcApprox_comp : ComputableRat₂ cApprox :=
    computableRat₂_archCApprox_spec cApproxF hcApproxF_comp tauPref htauPref_prim
  have hC_comp : ComputableRat C := by
    have htau1 : Computable (fun n : ℕ => tauPref (n + 1)) :=
      (htauPref_prim.comp Primrec.succ).to_comp
    exact ⟨hCF_comp.1.comp htau1 Computable.id, hCF_comp.2.comp htau1 Computable.id⟩
  refine ⟨Φ ε0, r₀, cApprox, C, (hrange ε0).1, (hrange ε0).2, hr₀_comp, hcApprox_comp, hC_comp,
    hArchConst, ?_, (hreal ε0).1, (hreal ε0).2.1, (hreal ε0).2.2, hcomplex ε0⟩
  intro M hM
  have h := happrox ε0 M hM
  change |Φ ε0 - (rF (tauPref (M + 2)) (List.ofFn (fun _ : Fin M => false)) M : ℝ)| < (2 : ℝ)⁻¹ ^ M at h
  rw [hrep_eq M] at h
  exact h

end EffectiveMahlerTNumbers
