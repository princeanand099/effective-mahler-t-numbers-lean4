import ChallengeDefs
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Section 3: Hermite-Padé Approximants and Theorem 1.4

This file formalizes Subsections 2.1, 2.2, and all of Section 3 (Lemmas 2.1, 2.2, 3.1, 3.2,
Propositions 3.3, 3.4, and Theorem 1.4(i)-(ii)) of
*Effective Constructions of Real, Complex, and p-Adic Mahler T-Numbers* (Prince Anand, 2026).
-/

namespace EffectiveMahlerTNumbers

open scoped BigOperators

/-! ### Helper lemma for `padicValNat` of a finite product -/

lemma padicValNat_finset_prod {ι : Type*} [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat q (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat q (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    have ha : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [padicValNat.mul ha hs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-! ### Subsection 2.1: Primorials and Least Common Multiples -/

/-- The primorial `ϑ(m) := ∏_{p ≤ m, p prime} p`. -/
def primorial (m : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 m).filter Nat.Prime, p

lemma primorial_pos (m : ℕ) : 0 < primorial m := by
  unfold primorial
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

lemma primorial_succ_of_not_prime {m : ℕ} (h : ¬ Nat.Prime (m + 1)) :
    primorial (m + 1) = primorial m := by
  unfold primorial
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    refine ⟨⟨h1, ?_⟩, hp⟩
    rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · exact absurd hp h
    · omega
  · rintro ⟨⟨h1, h2⟩, hp⟩
    exact ⟨⟨h1, by omega⟩, hp⟩

lemma choose_two_mul_add_one_le (r : ℕ) : Nat.choose (2 * r + 1) r ≤ 4 ^ r := by
  have hsymm : Nat.choose (2 * r + 1) r = Nat.choose (2 * r + 1) (r + 1) := by
    have h := Nat.choose_symm (show r ≤ 2 * r + 1 by omega)
    have heq : 2 * r + 1 - r = r + 1 := by omega
    rw [heq] at h
    exact h.symm
  have hsum : ∑ k ∈ Finset.range (2 * r + 2), Nat.choose (2 * r + 1) k = 2 ^ (2 * r + 1) :=
    Nat.sum_range_choose (2 * r + 1)
  have hsub : ({r, r + 1} : Finset ℕ) ⊆ Finset.range (2 * r + 2) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range]
    omega
  have hle : ∑ k ∈ ({r, r + 1} : Finset ℕ), Nat.choose (2 * r + 1) k ≤ 2 ^ (2 * r + 1) := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair (by omega : r ≠ r + 1), ← hsymm] at hle
  have hpow : 2 ^ (2 * r + 1) = 2 * 4 ^ r := by
    rw [pow_succ, pow_mul]
    ring
  omega

/-- Lemma 2.1 (first part): `ϑ(m) ≤ 4 ^ m` for every integer `m ≥ 1`. -/
theorem primorial_le_four_pow (m : ℕ) (hm : 1 ≤ m) : primorial m ≤ 4 ^ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1; decide
    by_cases hm2 : m = 2
    · subst hm2; decide
    have hm3 : 3 ≤ m := by omega
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hnotp : ¬ Nat.Prime m := by
        intro hp
        have h2 : 2 ∣ m := ⟨r, by omega⟩
        rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
      have hsub : primorial m = primorial (m - 1) := by
        have hm' : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm']
        exact primorial_succ_of_not_prime (by rwa [← hm'])
      rw [hsub]
      calc primorial (m - 1) ≤ 4 ^ (m - 1) := ih (m - 1) (by omega) (by omega)
        _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    · have hr1 : 1 ≤ r := by omega
      subst hr
      set S1 := (Finset.Icc 1 (r + 1)).filter Nat.Prime
      set S2 := (Finset.Icc (r + 2) (2 * r + 1)).filter Nat.Prime
      have hsplit : (Finset.Icc 1 (2 * r + 1)).filter Nat.Prime = S1 ∪ S2 := by
        ext p
        simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩
          by_cases hle : p ≤ r + 1
          · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
        · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [S1, S2, Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
        omega
      have hprod_eq : primorial (2 * r + 1) = primorial (r + 1) * ∏ p ∈ S2, p := by
        unfold primorial
        rw [hsplit, Finset.prod_union hdisj]
      have hdvd : ∏ p ∈ S2, p ∣ Nat.choose (2 * r + 1) r := by
        have hprime_dvd : ∀ p ∈ S2, p ∣ Nat.choose (2 * r + 1) r := by
          intro p hp
          simp only [S2, Finset.mem_filter, Finset.mem_Icc] at hp
          rcases hp with ⟨⟨hlo, hhi⟩, hprime⟩
          have hfac : Nat.choose (2 * r + 1) r * (r.factorial * (r + 1).factorial) =
              (2 * r + 1).factorial := by
            have h := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r + 1 by omega)
            have heq : 2 * r + 1 - r = r + 1 := by omega
            rw [heq] at h
            linarith
          have hdvd_num : p ∣ (2 * r + 1).factorial := (Nat.Prime.dvd_factorial hprime).mpr hhi
          have hndvd_den : ¬ p ∣ r.factorial * (r + 1).factorial := by
            rw [hprime.dvd_mul]
            push Not
            exact ⟨fun h => by have := (Nat.Prime.dvd_factorial hprime).mp h; omega,
                   fun h => by have := (Nat.Prime.dvd_factorial hprime).mp h; omega⟩
          rw [← hfac] at hdvd_num
          exact (hprime.dvd_mul.mp hdvd_num).resolve_right hndvd_den
        have hprimes : ∀ p ∈ S2, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
        clear hprod_eq hdisj hsplit S1
        revert hprime_dvd hprimes
        induction S2 using Finset.induction_on with
        | empty => intro _ _; simp
        | @insert p s hps ih =>
          intro hprime_dvd hprimes
          rw [Finset.prod_insert hps]
          have hp_pr : p.Prime := hprimes p (Finset.mem_insert_self p s)
          have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
            refine Nat.Coprime.prod_right fun q hq => ?_
            have hq_pr : q.Prime := hprimes q (Finset.mem_insert_of_mem hq)
            exact (Nat.coprime_primes hp_pr hq_pr).mpr (fun h => hps (h ▸ hq))
          exact hcop.mul_dvd_of_dvd_of_dvd (hprime_dvd p (Finset.mem_insert_self p s))
            (ih (fun q hq => hprime_dvd q (Finset.mem_insert_of_mem hq))
                (fun q hq => hprimes q (Finset.mem_insert_of_mem hq)))
      have hchoose_pos : 0 < Nat.choose (2 * r + 1) r :=
        Nat.choose_pos (by omega)
      have hS2_le : ∏ p ∈ S2, p ≤ 4 ^ r :=
        le_trans (Nat.le_of_dvd hchoose_pos hdvd) (choose_two_mul_add_one_le r)
      have hS1_le : primorial (r + 1) ≤ 4 ^ (r + 1) :=
        ih (r + 1) (by omega) (by omega)
      rw [hprod_eq]
      calc primorial (r + 1) * ∏ p ∈ S2, p ≤ 4 ^ (r + 1) * 4 ^ r :=
            Nat.mul_le_mul hS1_le hS2_le
        _ = 4 ^ (2 * r + 1) := by rw [← pow_add]; congr 1; omega

lemma primorial_le_four_pow_all (m : ℕ) : primorial m ≤ 4 ^ m := by
  by_cases hm : 1 ≤ m
  · exact primorial_le_four_pow m hm
  · have hm0 : m = 0 := by omega
    subst hm0
    decide

private lemma sq_succ_le_two_pow_succ (t : ℕ) (ht : 3 ≤ t) : (t + 1) ^ 2 ≤ 2 ^ (t + 1) := by
  induction t with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 3
    · have hk2 : k = 2 := by omega
      subst hk2; norm_num
    · have hk3 : 3 ≤ k := by omega
      have h1 := ih hk3
      have h2 : (k + 2) ^ 2 ≤ 2 * (k + 1) ^ 2 := by nlinarith
      calc (k + 1 + 1) ^ 2 = (k + 2) ^ 2 := by ring
        _ ≤ 2 * (k + 1) ^ 2 := h2
        _ ≤ 2 * 2 ^ (k + 1) := Nat.mul_le_mul_left 2 h1
        _ = 2 ^ (k + 1 + 1) := by ring

lemma lcm_Icc_pos (M : ℕ) : 0 < (Finset.Icc 1 M).lcm id := by
  refine Nat.pos_of_ne_zero ?_
  intro h
  rw [Finset.lcm_eq_zero_iff] at h
  rcases h with ⟨k, hk, hk0⟩
  simp only [Finset.mem_Icc, id_eq] at hk hk0
  omega

lemma padicValNat_lcm_Icc_le {p M : ℕ} [Fact p.Prime] (_hM : 1 ≤ M) :
    padicValNat p ((Finset.Icc 1 M).lcm id) ≤ Nat.log p M := by
  have hp : p.Prime := Fact.out
  have hbound : ∀ k ∈ Finset.Icc 1 M, padicValNat p k ≤ Nat.log p M := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hpk_le : p ^ padicValNat p k ≤ M :=
      le_trans (Nat.le_of_dvd (by omega) pow_padicValNat_dvd) hk.2
    exact Nat.le_log_of_pow_le hp.one_lt hpk_le
  have hfin : ∀ S : Finset ℕ, (∀ k ∈ S, k ≠ 0) →
      (∀ k ∈ S, padicValNat p k ≤ Nat.log p M) →
      padicValNat p (S.lcm id) ≤ Nat.log p M := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ _
      simp
    | @insert a s has ih =>
      intro hne hle
      rw [Finset.lcm_insert]
      have ha0 : a ≠ 0 := hne a (Finset.mem_insert_self a s)
      have hs0 : s.lcm id ≠ 0 := by
        intro h0
        rw [Finset.lcm_eq_zero_iff] at h0
        rcases h0 with ⟨k, hk, hk0⟩
        exact hne k (Finset.mem_insert_of_mem hk) hk0
      change padicValNat p (Nat.lcm a (s.lcm id)) ≤ Nat.log p M
      rw [← Nat.factorization_def _ hp, Nat.factorization_lcm ha0 hs0, Finsupp.sup_apply]
      simp only [Nat.factorization_def _ hp]
      exact max_le (hle a (Finset.mem_insert_self a s))
        (ih (fun k hk => hne k (Finset.mem_insert_of_mem hk))
            (fun k hk => hle k (Finset.mem_insert_of_mem hk)))
  exact hfin (Finset.Icc 1 M)
    (fun k hk => by simp only [Finset.mem_Icc] at hk; omega)
    hbound

/-- Lemma 2.1 (second part): `lcm(1, 2, ..., M) ≤ 16 ^ M` for every integer `M ≥ 1`. -/
theorem lcm_range_le_sixteen_pow (M : ℕ) (hM : 1 ≤ M) :
    (Finset.Icc 1 M).lcm id ≤ 16 ^ M := by
  by_cases hM9 : M < 9
  · interval_cases M <;> decide
  have hMge9 : 9 ≤ M := by omega
  set L := (Finset.Icc 1 M).lcm id
  set t := Nat.sqrt M
  have ht3 : 3 ≤ t := by
    rw [Nat.le_sqrt]
    omega
  have hM_lt_sq : M < (t + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt M
    nlinarith
  have hlog2_le : Nat.log 2 M ≤ t := by
    have hlt : M < 2 ^ (t + 1) := lt_of_lt_of_le hM_lt_sq (sq_succ_le_two_pow_succ t ht3)
    exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hlt)
  set B := primorial M * (primorial t) ^ (Nat.log 2 M - 1)
  have hBpos : 0 < B := Nat.mul_pos (primorial_pos M) (pow_pos (primorial_pos t) _)
  have hLpos : 0 < L := lcm_Icc_pos M
  have hdvd : L ∣ B := by
    rw [← Nat.factorization_le_iff_dvd hLpos.ne' hBpos.ne']
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      rw [Nat.factorization_def L hp, Nat.factorization_def B hp]
      have hLle : padicValNat p L ≤ Nat.log p M := padicValNat_lcm_Icc_le hM
      by_cases hvp0 : padicValNat p L = 0
      · rw [hvp0]; exact Nat.zero_le _
      have hvp1 : 1 ≤ padicValNat p L := by omega
      have hlogp1 : 1 ≤ Nat.log p M := le_trans hvp1 hLle
      have hp_le_M : p ≤ M := by
        have h1 : p ^ 1 ≤ M := Nat.pow_log_le_self p (by omega) |> fun h =>
          le_trans (Nat.pow_le_pow_right hp.pos hlogp1) h
        simpa using h1
      have hp_dvd_primM : p ∣ primorial M := by
        unfold primorial
        exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hp_le_M⟩, hp⟩)
      have hv_primM : 1 ≤ padicValNat p (primorial M) :=
        one_le_padicValNat_of_dvd (primorial_pos M).ne' hp_dvd_primM
      rw [padicValNat.mul (primorial_pos M).ne' (pow_pos (primorial_pos t) _).ne',
          padicValNat.pow (primorial t) (Nat.log 2 M - 1)]
      by_cases hvp_eq1 : padicValNat p L = 1
      · omega
      · have hvp2 : 2 ≤ padicValNat p L := by omega
        have hlogp2 : 2 ≤ Nat.log p M := le_trans hvp2 hLle
        have hp2_le_M : p * p ≤ M := by
          have h := Nat.pow_log_le_self p (show M ≠ 0 by omega)
          calc p * p = p ^ 2 := by ring
            _ ≤ p ^ Nat.log p M := Nat.pow_le_pow_right hp.pos hlogp2
            _ ≤ M := h
        have hp_le_t : p ≤ t := Nat.le_sqrt.mpr hp2_le_M
        have hp_dvd_primt : p ∣ primorial t := by
          unfold primorial
          exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hp_le_t⟩, hp⟩)
        have hv_primt : 1 ≤ padicValNat p (primorial t) :=
          one_le_padicValNat_of_dvd (primorial_pos t).ne' hp_dvd_primt
        have hlogp_le_log2 : Nat.log p M ≤ Nat.log 2 M :=
          Nat.log_anti_left (by norm_num) hp.two_le
        have hle_sum : padicValNat p L ≤ 1 + (Nat.log 2 M - 1) := by omega
        calc padicValNat p L ≤ 1 + (Nat.log 2 M - 1) := hle_sum
          _ ≤ padicValNat p (primorial M) + (Nat.log 2 M - 1) * padicValNat p (primorial t) := by
            have : Nat.log 2 M - 1 ≤ (Nat.log 2 M - 1) * padicValNat p (primorial t) :=
              Nat.le_mul_of_pos_right _ (by omega)
            omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hLleB : L ≤ B := Nat.le_of_dvd hBpos hdvd
  have hB_le : B ≤ 4 ^ (M + (Nat.log 2 M - 1) * t) := by
    calc B = primorial M * (primorial t) ^ (Nat.log 2 M - 1) := rfl
      _ ≤ 4 ^ M * (4 ^ t) ^ (Nat.log 2 M - 1) :=
        Nat.mul_le_mul (primorial_le_four_pow_all M)
          (Nat.pow_le_pow_left (primorial_le_four_pow_all t) _)
      _ = 4 ^ M * 4 ^ (t * (Nat.log 2 M - 1)) := by rw [← pow_mul]
      _ = 4 ^ (M + (Nat.log 2 M - 1) * t) := by rw [← pow_add, mul_comm t]
  have hexp : M + (Nat.log 2 M - 1) * t ≤ 2 * M := by
    have h1 : (Nat.log 2 M - 1) * t ≤ t * t :=
      Nat.mul_le_mul_right t (by omega)
    have h2 : t * t ≤ M := Nat.sqrt_le M
    omega
  calc L ≤ B := hLleB
    _ ≤ 4 ^ (M + (Nat.log 2 M - 1) * t) := hB_le
    _ ≤ 4 ^ (2 * M) := Nat.pow_le_pow_right (by norm_num) hexp
    _ = 16 ^ M := by rw [pow_mul]; norm_num

/-! ### Subsection 2.2: p-Adic Valuations of Arithmetic Progressions (Lemma 2.2) -/

/-- In `M` consecutive integers `j₀, j₀ + 1, ..., j₀ + M - 1`, if `gcd(q, d) = 1`,
at most `M / q^e + 1` values of `j` satisfy `q^e ∣ (a + d * j)`. -/
lemma card_arith_prog_dvd_le {q e M : ℕ} (hq : q.Prime) (d : ℕ) (hndvd : ¬ q ∣ d)
    (a j₀ : ℤ) :
    ((Finset.range M).filter (fun (k : ℕ) => ((q ^ e : ℕ) : ℤ) ∣ a + (d : ℤ) * (j₀ + (k : ℤ)))).card
      ≤ M / q ^ e + 1 := by
  have hcop : Nat.Coprime (q ^ e) d :=
    (hq.coprime_iff_not_dvd.mpr hndvd).pow_left e
  set S : Finset ℕ :=
    (Finset.range M).filter (fun (k : ℕ) => ((q ^ e : ℕ) : ℤ) ∣ a + (d : ℤ) * (j₀ + (k : ℤ)))
  have hinj : Set.InjOn (fun k => k / q ^ e) (S : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ hdiv
    simp only [S, Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
    have hsub : ((q ^ e : ℕ) : ℤ) ∣ (d : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ)) := by
      have h := dvd_sub hk₁.2 hk₂.2
      convert h using 1
      ring
    have hdvd_diff : ((q ^ e : ℕ) : ℤ) ∣ (k₁ : ℤ) - (k₂ : ℤ) :=
      (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_left hsub
    have hmod : k₁ % q ^ e = k₂ % q ^ e := by
      have h1 : ((k₁ : ℤ) - (k₂ : ℤ)) % (q ^ e : ℤ) = 0 := Int.emod_eq_zero_of_dvd hdvd_diff
      have h2 : (k₁ : ℤ) % (q ^ e : ℤ) = (k₂ : ℤ) % (q ^ e : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h1
      exact_mod_cast h2
    have h₁ := Nat.div_add_mod k₁ (q ^ e)
    have h₂ := Nat.div_add_mod k₂ (q ^ e)
    dsimp only at hdiv; rw [hdiv, hmod] at h₁
    omega
  have hmaps : Set.MapsTo (fun k => k / q ^ e) (S : Set ℕ)
      ((Finset.range (M / q ^ e + 1) : Finset ℕ) : Set ℕ) := by
    intro k hk
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hk.1.le)
  calc S.card ≤ (Finset.range (M / q ^ e + 1)).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ = M / q ^ e + 1 := Finset.card_range _

lemma padicValNat_eq_card_dvd {q x K : ℕ} [Fact q.Prime] (hx0 : x ≠ 0) (hxK : x ≤ K) :
    padicValNat q x = ((Finset.Icc 1 (Nat.log q K)).filter (fun e => q ^ e ∣ x)).card := by
  have hq : q.Prime := Fact.out
  have hv_le : padicValNat q x ≤ Nat.log q K := by
    have h1 : q ^ padicValNat q x ≤ K :=
      le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) pow_padicValNat_dvd) hxK
    exact Nat.le_log_of_pow_le hq.one_lt h1
  have hset : (Finset.Icc 1 (Nat.log q K)).filter (fun e => q ^ e ∣ x) =
      Finset.Icc 1 (padicValNat q x) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, hdvd⟩
      exact ⟨h1, (padicValNat_dvd_iff_le hx0).mp hdvd⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, le_trans h2 hv_le⟩, (padicValNat_dvd_iff_le hx0).mpr h2⟩
  rw [hset, Nat.card_Icc]
  omega

/-- Helper for Lemma 2.2, Case 1 (`q ∤ d`): bounding the `q`-adic valuation of a product of `M`
consecutive terms `a + d * (j₀ + k)` all bounded in absolute value by `K`. -/
lemma padicValNat_prod_arith_prog_coprime {q d M K : ℕ} [Fact q.Prime]
    (hndvd : ¬ q ∣ d) (a j₀ : ℤ) (hK : 1 ≤ K)
    (hne : ∀ k ∈ Finset.range M, a + (d : ℤ) * (j₀ + (k : ℤ)) ≠ 0)
    (hle : ∀ k ∈ Finset.range M, (a + (d : ℤ) * (j₀ + (k : ℤ))).natAbs ≤ K) :
    padicValNat q (∏ k ∈ Finset.range M, (a + (d : ℤ) * (j₀ + (k : ℤ))).natAbs) ≤
      padicValNat q M.factorial + padicValNat q ((Finset.Icc 1 K).lcm id) := by
  have hq : q.Prime := Fact.out
  have hprod_val :
      padicValNat q (∏ k ∈ Finset.range M, (a + (d : ℤ) * (j₀ + (k : ℤ))).natAbs) =
      ∑ k ∈ Finset.range M, padicValNat q (a + (d : ℤ) * (j₀ + (k : ℤ))).natAbs :=
    padicValNat_finset_prod _ _ fun k hk => Int.natAbs_ne_zero.mpr (hne k hk)
  rw [hprod_val]
  have hstep1 :
      ∑ k ∈ Finset.range M, padicValNat q (a + (d : ℤ) * (j₀ + (k : ℤ))).natAbs =
      ∑ e ∈ Finset.Icc 1 (Nat.log q K),
        ((Finset.range M).filter (fun (k : ℕ) => q ^ e ∣ (a + (d : ℤ) * (j₀ + (k : ℤ))).natAbs)).card := by
    trans ∑ k ∈ Finset.range M,
        ((Finset.Icc 1 (Nat.log q K)).filter (fun e => q ^ e ∣ (a + (d : ℤ) * (j₀ + (k : ℤ))).natAbs)).card
    · refine Finset.sum_congr rfl fun k hk => ?_
      exact padicValNat_eq_card_dvd (Int.natAbs_ne_zero.mpr (hne k hk)) (hle k hk)
    · simp_rw [Finset.card_filter]
      exact Finset.sum_comm
  rw [hstep1]
  have hstep2 :
      ∑ e ∈ Finset.Icc 1 (Nat.log q K),
        ((Finset.range M).filter (fun (k : ℕ) => q ^ e ∣ (a + (d : ℤ) * (j₀ + (k : ℤ))).natAbs)).card ≤
      ∑ e ∈ Finset.Icc 1 (Nat.log q K), (M / q ^ e + 1) := by
    refine Finset.sum_le_sum fun e _ => ?_
    have heq : (Finset.range M).filter (fun (k : ℕ) => q ^ e ∣ (a + (d : ℤ) * (j₀ + (k : ℤ))).natAbs) =
        (Finset.range M).filter (fun (k : ℕ) => ((q ^ e : ℕ) : ℤ) ∣ a + (d : ℤ) * (j₀ + (k : ℤ))) := by
      ext k
      simp only [Finset.mem_filter, Int.natCast_dvd]
    rw [heq]
    exact card_arith_prog_dvd_le hq d hndvd a j₀
  have hfac : ∑ e ∈ Finset.Icc 1 (Nat.log q K), M / q ^ e ≤ padicValNat q M.factorial := by
    set b := max (Nat.log q M + 1) (Nat.log q K + 1)
    rw [padicValNat_factorial (b := b) (by omega)]
    refine Finset.sum_le_sum_of_subset ?_
    intro e he
    simp only [Finset.mem_Icc, Finset.mem_Ico] at he ⊢
    omega
  have hlcm : Nat.log q K ≤ padicValNat q ((Finset.Icc 1 K).lcm id) := by
    have hpow_le : q ^ Nat.log q K ≤ K := Nat.pow_log_le_self q (by omega)
    have hpow_pos : 1 ≤ q ^ Nat.log q K := Nat.one_le_pow _ _ hq.pos
    have hdvd : q ^ Nat.log q K ∣ (Finset.Icc 1 K).lcm id :=
      Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hpow_pos, hpow_le⟩)
    exact (padicValNat_dvd_iff_le (lcm_Icc_pos K).ne').mp hdvd
  calc ∑ e ∈ Finset.Icc 1 (Nat.log q K),
        ((Finset.range M).filter (fun (k : ℕ) => q ^ e ∣ (a + (d : ℤ) * (j₀ + (k : ℤ))).natAbs)).card
      ≤ ∑ e ∈ Finset.Icc 1 (Nat.log q K), (M / q ^ e + 1) := hstep2
    _ = (∑ e ∈ Finset.Icc 1 (Nat.log q K), M / q ^ e) + Nat.log q K := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
        omega
    _ ≤ padicValNat q M.factorial + padicValNat q ((Finset.Icc 1 K).lcm id) :=
        Nat.add_le_add hfac hlcm

/-- Lemma 2.2 (valuation inequality (2.1)): For `d ≥ 2`, `N ≥ 1`, `M ≤ N + 1`, `0 ≤ ℓ ≤ N`,
`1 ≤ |a| < d`, and every prime `q`,
`v_q(∏_{ℓ'=0}^{M-1} |a + d(ℓ - ℓ')|) ≤ v_q(d^M) + v_q(M!) + v_q(lcm(1, ..., d(N+1)))`. -/
theorem lemma_2_2_padicValNat {q d N M ℓ : ℕ} [Fact q.Prime]
    (hd : 2 ≤ d) (_hN : 1 ≤ N) (hM : M ≤ N + 1) (hℓ : ℓ ≤ N)
    (a : ℤ) (ha1 : 1 ≤ a.natAbs) (ha2 : a.natAbs < d) :
    padicValNat q (∏ ℓ' ∈ Finset.range M, (a + (d : ℤ) * ((ℓ : ℤ) - (ℓ' : ℤ))).natAbs) ≤
      padicValNat q (d ^ M) + padicValNat q M.factorial +
        padicValNat q ((Finset.Icc 1 (d * (N + 1))).lcm id) := by
  have hq : q.Prime := Fact.out
  set j₀ : ℤ := (ℓ : ℤ) - (M : ℤ) + 1
  have hreindex :
      ∏ ℓ' ∈ Finset.range M, (a + (d : ℤ) * ((ℓ : ℤ) - (ℓ' : ℤ))).natAbs =
      ∏ k ∈ Finset.range M, (a + (d : ℤ) * (j₀ + (k : ℤ))).natAbs := by
    refine Finset.prod_bij (fun ℓ' _ => M - 1 - ℓ') ?_ ?_ ?_ ?_
    · intro ℓ' hℓ'; simp only [Finset.mem_range] at hℓ' ⊢; omega
    · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq; simp only [Finset.mem_range] at hℓ₁ hℓ₂; omega
    · intro k hk; simp only [Finset.mem_range] at hk
      exact ⟨M - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro ℓ' hℓ'
      simp only [Finset.mem_range] at hℓ'
      congr 2
      have hcast : ((M - 1 - ℓ' : ℕ) : ℤ) = (M : ℤ) - 1 - (ℓ' : ℤ) := by omega
      rw [hcast]
      simp only [j₀]
      ring
  rw [hreindex]
  have hne : ∀ k ∈ Finset.range M, a + (d : ℤ) * (j₀ + (k : ℤ)) ≠ 0 := by
    intro k _ h0
    have hdvd_a : (d : ℤ) ∣ a := by
      refine ⟨-(j₀ + (k : ℤ)), ?_⟩
      linarith
    have hdvd_nat : d ∣ a.natAbs := Int.natCast_dvd.mp hdvd_a
    have hle_a : d ≤ a.natAbs := Nat.le_of_dvd (by omega) hdvd_nat
    omega
  have hle : ∀ k ∈ Finset.range M, (a + (d : ℤ) * (j₀ + (k : ℤ))).natAbs ≤ d * (N + 1) := by
    intro k hk
    simp only [Finset.mem_range] at hk
    have hj_abs : (j₀ + (k : ℤ)).natAbs ≤ N := by
      simp only [j₀]
      omega
    have htri : (a + (d : ℤ) * (j₀ + (k : ℤ))).natAbs ≤
        a.natAbs + ((d : ℤ) * (j₀ + (k : ℤ))).natAbs := Int.natAbs_add_le _ _
    rw [Int.natAbs_mul, Int.natAbs_natCast] at htri
    calc (a + (d : ℤ) * (j₀ + (k : ℤ))).natAbs
        ≤ a.natAbs + d * (j₀ + (k : ℤ)).natAbs := htri
      _ ≤ d + d * N := by
          have := Nat.mul_le_mul_left d hj_abs
          omega
      _ = d * (N + 1) := by ring
  have hK1 : 1 ≤ d * (N + 1) := by nlinarith
  by_cases hqd : q ∣ d
  · set u := padicValNat q d
    have hu1 : 1 ≤ u := one_le_padicValNat_of_dvd (by omega) hqd
    have hd0 : d ≠ 0 := by omega
    have ha0 : a.natAbs ≠ 0 := by omega
    set g := padicValNat q a.natAbs
    by_cases hgu : g < u
    · have hterm : ∀ k ∈ Finset.range M,
          padicValNat q (a + (d : ℤ) * (j₀ + (k : ℤ))).natAbs = g := by
        intro k hk
        have hqgu : q ^ (g + 1) ∣ d := (padicValNat_dvd_iff_le hd0).mpr (by omega)
        have hqg_a : q ^ g ∣ a.natAbs := pow_padicValNat_dvd
        have hqg1_na : ¬ q ^ (g + 1) ∣ a.natAbs := by
          intro h
          have := (padicValNat_dvd_iff_le ha0).mp h
          omega
        have hqg_dvd : q ^ g ∣ (a + (d : ℤ) * (j₀ + (k : ℤ))).natAbs := by
          rw [← Int.natCast_dvd]
          refine dvd_add (Int.natCast_dvd.mpr hqg_a) ?_
          exact dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (dvd_trans (pow_dvd_pow q (by omega)) hqgu)) _
        have hqg1_ndvd : ¬ q ^ (g + 1) ∣ (a + (d : ℤ) * (j₀ + (k : ℤ))).natAbs := by
          intro h
          rw [← Int.natCast_dvd] at h
          have h2 : ((q ^ (g + 1) : ℕ) : ℤ) ∣ (d : ℤ) * (j₀ + (k : ℤ)) :=
            dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hqgu) _
          have h3 : ((q ^ (g + 1) : ℕ) : ℤ) ∣ a := by
            have := dvd_sub h h2
            simpa using this
          exact hqg1_na (Int.natCast_dvd.mp h3)
        have hge := (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr (hne k hk))).mp hqg_dvd
        have hlt : padicValNat q (a + (d : ℤ) * (j₀ + (k : ℤ))).natAbs < g + 1 := by
          by_contra hnot
          push Not at hnot
          exact hqg1_ndvd ((padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr (hne k hk))).mpr hnot)
        omega
      rw [padicValNat_finset_prod _ _ (fun k hk => Int.natAbs_ne_zero.mpr (hne k hk)),
          Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul,
          padicValNat.pow d M]
      have : M * g ≤ M * padicValNat q d := Nat.mul_le_mul_left M (by omega)
      omega
    · push Not at hgu
      have hqu_d : q ^ u ∣ d := pow_padicValNat_dvd
      have hqu_a : q ^ u ∣ a.natAbs := (padicValNat_dvd_iff_le ha0).mpr hgu
      rcases hqu_d with ⟨d', hd'⟩
      rcases Int.natCast_dvd.mpr hqu_a with ⟨a', ha'⟩
      have hndvd_d' : ¬ q ∣ d' := by
        intro h
        rcases h with ⟨d'', rfl⟩
        have h1 : q ^ (u + 1) ∣ d := ⟨d'', by rw [hd']; ring⟩
        have := (padicValNat_dvd_iff_le hd0).mp h1
        omega
      have hfactor : ∀ k ∈ Finset.range M,
          (a + (d : ℤ) * (j₀ + (k : ℤ))).natAbs =
            q ^ u * (a' + (d' : ℤ) * (j₀ + (k : ℤ))).natAbs := by
        intro k _
        have heq : a + (d : ℤ) * (j₀ + (k : ℤ)) =
            ((q ^ u : ℕ) : ℤ) * (a' + (d' : ℤ) * (j₀ + (k : ℤ))) := by
          rw [ha', hd', Nat.cast_mul]; ring
        rw [heq, Int.natAbs_mul, Int.natAbs_natCast]
      have hne' : ∀ k ∈ Finset.range M, a' + (d' : ℤ) * (j₀ + (k : ℤ)) ≠ 0 := by
        intro k hk h0
        have := hne k hk
        rw [ha', hd', Nat.cast_mul] at this
        apply this
        calc ((q ^ u : ℕ) : ℤ) * a' + ((q ^ u : ℕ) : ℤ) * (d' : ℤ) * (j₀ + (k : ℤ))
            = ((q ^ u : ℕ) : ℤ) * (a' + (d' : ℤ) * (j₀ + (k : ℤ))) := by ring
          _ = 0 := by rw [h0, mul_zero]
      have hle' : ∀ k ∈ Finset.range M,
          (a' + (d' : ℤ) * (j₀ + (k : ℤ))).natAbs ≤ d * (N + 1) := by
        intro k hk
        have h1 := hle k hk
        rw [hfactor k hk] at h1
        exact le_trans (Nat.le_mul_of_pos_left _ (pow_pos hq.pos u)) h1
      rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_range]
      have hprod'_ne : ∏ k ∈ Finset.range M, (a' + (d' : ℤ) * (j₀ + (k : ℤ))).natAbs ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun k hk => Int.natAbs_ne_zero.mpr (hne' k hk))
      rw [padicValNat.mul (pow_pos (pow_pos hq.pos u) M).ne' hprod'_ne,
          ← pow_mul, padicValNat.prime_pow, padicValNat.pow d M]
      have hcase1 := padicValNat_prod_arith_prog_coprime (q := q) hndvd_d' a' j₀ hK1 hne' hle'
      have hmul : u * M = M * padicValNat q d := mul_comm u M
      omega
  · have hcase1 := padicValNat_prod_arith_prog_coprime (q := q) hqd a j₀ hK1 hne hle
    omega

/-- Divisibility form of Lemma 2.2: `∏_{ℓ'=0}^{M-1} (a + d(ℓ - ℓ'))` divides
`d^M * M! * lcm(1, ..., d(N+1))` in `ℤ`. -/
theorem lemma_2_2_dvd {d N M ℓ : ℕ}
    (hd : 2 ≤ d) (_hN : 1 ≤ N) (hM : M ≤ N + 1) (hℓ : ℓ ≤ N)
    (a : ℤ) (ha1 : 1 ≤ a.natAbs) (ha2 : a.natAbs < d) :
    (∏ ℓ' ∈ Finset.range M, (a + (d : ℤ) * ((ℓ : ℤ) - (ℓ' : ℤ)))) ∣
      ((d ^ M * M.factorial * (Finset.Icc 1 (d * (N + 1))).lcm id : ℕ) : ℤ) := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  set P := ∏ ℓ' ∈ Finset.range M, (a + (d : ℤ) * ((ℓ : ℤ) - (ℓ' : ℤ))).natAbs
  have hPeq : (∏ ℓ' ∈ Finset.range M, (a + (d : ℤ) * ((ℓ : ℤ) - (ℓ' : ℤ)))).natAbs = P := by
    dsimp only [P]
    clear hM
    induction M with
    | zero => simp
    | succ k ih =>
      simp only [Finset.prod_range_succ, Int.natAbs_mul, ih]
  rw [hPeq]
  have hP0 : P ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun ℓ' _ => Int.natAbs_ne_zero.mpr fun h0 => ?_
    have hdvd_a : (d : ℤ) ∣ a := ⟨-((ℓ : ℤ) - (ℓ' : ℤ)), by linarith⟩
    have hle_a : d ≤ a.natAbs := Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp hdvd_a)
    omega
  set RHS := d ^ M * M.factorial * (Finset.Icc 1 (d * (N + 1))).lcm id
  have hRHS0 : RHS ≠ 0 := by
    have h1 : d ^ M ≠ 0 := pow_ne_zero M (by omega)
    have h2 : M.factorial ≠ 0 := Nat.factorial_ne_zero M
    have h3 : (Finset.Icc 1 (d * (N + 1))).lcm id ≠ 0 := (lcm_Icc_pos _).ne'
    exact mul_ne_zero (mul_ne_zero h1 h2) h3
  rw [← Nat.factorization_le_iff_dvd hP0 hRHS0]
  intro q
  by_cases hq : q.Prime
  · have : Fact q.Prime := ⟨hq⟩
    rw [Nat.factorization_def P hq, Nat.factorization_def RHS hq]
    have h1 : d ^ M ≠ 0 := pow_ne_zero M (by omega)
    have h2 : M.factorial ≠ 0 := Nat.factorial_ne_zero M
    have h3 : (Finset.Icc 1 (d * (N + 1))).lcm id ≠ 0 := (lcm_Icc_pos _).ne'
    simp only [RHS]
    rw [padicValNat.mul (mul_ne_zero h1 h2) h3, padicValNat.mul h1 h2]
    exact lemma_2_2_padicValNat hd _hN hM hℓ a ha1 ha2
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]


/-! ### Subsection 3.1: Hermite-Padé Polynomials and Algebraic Vanishing (Lemma 3.1) -/

/-- Helper: top coefficient of a product of two polynomials with bounded degree. -/
lemma poly_coeff_mul_of_natDegree_le {R : Type*} [Semiring R] (p q : Polynomial R) {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (a, b)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    by_cases h1 : a < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    · have h2 : b < x.2 := by
        by_contra hle
        apply hne
        exact Prod.ext (by omega) (by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (by omega), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr (rfl : (a, b).1 + (a, b).2 = a + b)) hnot

/-- Multiplicity vector `ρ^{(h)}_r := N + 1` if `r = h`, else `N`. -/
def padeRho (h r N : ℕ) : ℕ :=
  if r = h then N + 1 else N

/-- Rational exponent `ω_r := r / d`. -/
def padeOmega (d r : ℕ) : ℚ :=
  (r : ℚ) / (d : ℚ)

/-- Interpolation node `ω_r + ℓ` indexed by `(r, ℓ) : ℕ × ℕ`. -/
def padeNode (d : ℕ) (x : ℕ × ℕ) : ℚ :=
  padeOmega d x.1 + (x.2 : ℚ)

/-- Finite index set `{(r, ℓ) | 0 ≤ r ≤ n, 0 ≤ ℓ < ρ^{(h)}_r}` of size `(n + 1) * N + 1`. -/
def padeIndexSet (n h N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1)).biUnion fun r =>
    (Finset.range (padeRho h r N)).map ⟨fun ℓ => (r, ℓ), fun _ _ h => (Prod.mk.inj h).2⟩

lemma mem_padeIndexSet {n h N : ℕ} {x : ℕ × ℕ} :
    x ∈ padeIndexSet n h N ↔ x.1 ≤ n ∧ x.2 < padeRho h x.1 N := by
  simp only [padeIndexSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map]
  constructor
  · rintro ⟨r, hr, ℓ, hℓ, hmk⟩
    have : (r, ℓ) = x := hmk
    subst this
    exact ⟨Nat.lt_succ_iff.mp hr, hℓ⟩
  · rintro ⟨h1, h2⟩
    exact ⟨x.1, Nat.lt_succ_iff.mpr h1, x.2, h2, Prod.eta x⟩

lemma card_padeIndexSet {n h N : ℕ} (hh : h ≤ n) :
    (padeIndexSet n h N).card = (n + 1) * N + 1 := by
  unfold padeIndexSet
  rw [Finset.card_biUnion]
  · simp only [Finset.card_map, Finset.card_range, padeRho]
    have hsplit : ∑ x ∈ Finset.range (n + 1), (if x = h then N + 1 else N) =
        ∑ x ∈ Finset.range (n + 1), (N + if x = h then 1 else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> omega
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        Finset.sum_ite_eq']
    simp [Finset.mem_range.mpr (by omega : h < n + 1)]
  · intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨ℓ₁, _, rfl⟩
    rcases hx₂ with ⟨ℓ₂, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

lemma padeNode_injOn {d n h N : ℕ} (hnd : n < d) :
    Set.InjOn (padeNode d) (padeIndexSet n h N : Set (ℕ × ℕ)) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, mem_padeIndexSet] at hx hy
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [padeNode, padeOmega] at hxy
  have hmul : (x.1 : ℚ) + (x.2 : ℚ) * (d : ℚ) = (y.1 : ℚ) + (y.2 : ℚ) * (d : ℚ) := by
    have := congrArg (· * (d : ℚ)) hxy
    field_simp [hd0] at this
    linarith
  have hnat : x.1 + x.2 * d = y.1 + y.2 * d := by exact_mod_cast hmul
  have h1 : x.1 = y.1 := by
    have hmod := congrArg (· % d) hnat
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : x.1 < d),
      Nat.mod_eq_of_lt (by omega : y.1 < d)] at hmod
    exact hmod
  have h2 : x.2 = y.2 := by
    have hdpos : 0 < d := by omega
    have : x.2 * d = y.2 * d := by omega
    exact Nat.eq_of_mul_eq_mul_right hdpos this
  exact Prod.ext h1 h2

/-- Rational residue coefficient `c_{h,r,ℓ}` from (3.3). -/
def padeCoeff (d n h N r ℓ : ℕ) : ℚ :=
  ∏ x ∈ (padeIndexSet n h N).erase (r, ℓ), (padeNode d (r, ℓ) - padeNode d x)⁻¹

lemma padeCoeff_ne_zero {d n h N r ℓ : ℕ} (hnd : n < d)
    (hmem : (r, ℓ) ∈ padeIndexSet n h N) :
    padeCoeff d n h N r ℓ ≠ 0 := by
  unfold padeCoeff
  refine Finset.prod_ne_zero_iff.mpr fun x hx => ?_
  rw [Finset.mem_erase] at hx
  refine inv_ne_zero (sub_ne_zero.mpr fun heq => hx.1 ?_)
  exact (padeNode_injOn hnd hmem hx.2 heq).symm

/-- Hermite-Padé polynomial `P_{h,r}(u) = ∑_{ℓ=0}^{ρ^{(h)}_r - 1} c_{h,r,ℓ} u^ℓ ∈ ℚ[u]`. -/
noncomputable def padePoly (d n h N r : ℕ) : Polynomial ℚ :=
  ∑ ℓ ∈ Finset.range (padeRho h r N),
    Polynomial.C (padeCoeff d n h N r ℓ) * Polynomial.X ^ ℓ

lemma padePoly_coeff (d n h N r ℓ : ℕ) :
    (padePoly d n h N r).coeff ℓ =
      if ℓ < padeRho h r N then padeCoeff d n h N r ℓ else 0 := by
  unfold padePoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hlt : ℓ < padeRho h r N
  · simp only [hlt, ↓reduceIte]; rw [Finset.sum_eq_single ℓ]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
  · simp only [hlt, ↓reduceIte]; rw [Finset.sum_eq_zero]
    intro b hb
    have hne : ℓ ≠ b := by
      intro heq; subst heq
      exact hlt (Finset.mem_range.mp hb)
    simp [hne]

lemma padePoly_natDegree_le (d n h N r : ℕ) :
    (padePoly d n h N r).natDegree ≤ padeRho h r N - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [padePoly_coeff]
  split_ifs with hlt
  · omega
  · rfl

private lemma linear_factor_natDegree_le (a b : ℚ) :
    (Polynomial.C a * (Polynomial.X - Polynomial.C b)).natDegree ≤ 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  have h1 : (1 : ℕ) ≠ k := by omega
  have h0 : k ≠ 0 := by omega
  simp [h1, h0]

/-- Leading coefficient of a Lagrange basis polynomial `Lagrange.basis s v i`. -/
lemma lagrange_basis_coeff_card_sub_one {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (v : ι → ℚ) {i : ι} (hi : i ∈ s) :
    (Lagrange.basis s v i).coeff (s.card - 1) = ∏ j ∈ s.erase i, (v i - v j)⁻¹ := by
  unfold Lagrange.basis Lagrange.basisDivisor
  have hcard : (s.erase i).card = s.card - 1 := Finset.card_erase_of_mem hi
  rw [← hcard]
  generalize s.erase i = t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat, Finset.card_insert_of_notMem hat]
    set p := Polynomial.C (v i - v a)⁻¹ * (Polynomial.X - Polynomial.C (v a))
    set q := ∏ j ∈ t, Polynomial.C (v i - v j)⁻¹ * (Polynomial.X - Polynomial.C (v j))
    have hp_deg : p.natDegree ≤ 1 := linear_factor_natDegree_le _ _
    have hq_deg : q.natDegree ≤ t.card := by
      refine le_trans (Polynomial.natDegree_prod_le t (fun j => Polynomial.C (v i - v j)⁻¹ * (Polynomial.X - Polynomial.C (v j)))) ?_
      have h1 : ∑ j ∈ t, (Polynomial.C (v i - v j)⁻¹ * (Polynomial.X - Polynomial.C (v j))).natDegree ≤
          ∑ _j ∈ t, (1 : ℕ) := Finset.sum_le_sum fun j _ => linear_factor_natDegree_le _ _
      simpa using h1
    have hcoeff : (p * q).coeff (1 + t.card) = p.coeff 1 * q.coeff t.card :=
      poly_coeff_mul_of_natDegree_le p q hp_deg hq_deg
    rw [add_comm 1 t.card] at hcoeff
    rw [hcoeff, ih]
    congr 1
    simp [p]

/-- Algebraic Lemma 3.1 (Lagrange vanishing): For any polynomial `f ∈ ℚ[t]` of degree
strictly less than `(n + 1) * N`, `∑_{(r,ℓ)} c_{h,r,ℓ} f(ω_r + ℓ) = 0`. -/
theorem padeCoeff_sum_eval_eq_zero {d n h N : ℕ} (hnd : n < d) (hh : h ≤ n)
    (f : Polynomial ℚ) (hf : f.natDegree < (n + 1) * N) :
    ∑ x ∈ padeIndexSet n h N, padeCoeff d n h N x.1 x.2 * f.eval (padeNode d x) = 0 := by
  by_cases hf0 : f = 0
  · subst hf0; simp
  have hcard : (padeIndexSet n h N).card = (n + 1) * N + 1 := card_padeIndexSet hh
  have hdeg : f.degree < ((padeIndexSet n h N).card : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hf0, hcard]
    exact_mod_cast (by omega : f.natDegree < (n + 1) * N + 1)
  have hinterp := Lagrange.eq_interpolate (padeNode_injOn (h := h) (N := N) hnd) hdeg
  have hcoeff0 : f.coeff ((n + 1) * N) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hf
  rw [hinterp] at hcoeff0
  unfold Lagrange.interpolate at hcoeff0
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul] at hcoeff0
  have hrew : ∑ x ∈ padeIndexSet n h N,
      f.eval (padeNode d x) * (Lagrange.basis (padeIndexSet n h N) (padeNode d) x).coeff ((n + 1) * N) =
      ∑ x ∈ padeIndexSet n h N, padeCoeff d n h N x.1 x.2 * f.eval (padeNode d x) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsub : (n + 1) * N = (padeIndexSet n h N).card - 1 := by omega
    rw [hsub, lagrange_basis_coeff_card_sub_one (padeIndexSet n h N) (padeNode d) hx]
    rw [mul_comm]
    rfl
  rw [← hrew]
  exact hcoeff0

/-- The `ν`-th Taylor coefficient `b_{h,ν}` of `I_h(z) = ∑_r P_{h,r}(1-z)(1-z)^{ω_r}`. -/
noncomputable def padeTaylorCoeff (d n h N ν : ℕ) : ℚ :=
  (-1 : ℚ) ^ ν *
    ∑ r ∈ Finset.range (n + 1),
      ∑ ℓ ∈ Finset.range (padeRho h r N),
        padeCoeff d n h N r ℓ * Ring.choose (padeOmega d r + (ℓ : ℚ)) ν

lemma descPochhammer_eval_eq_choose (q : ℚ) (ν : ℕ) :
    (Polynomial.C ((ν.factorial : ℚ)⁻¹) * descPochhammer ℚ ν).eval q = Ring.choose q ν := by
  rw [Polynomial.eval_mul, Polynomial.eval_C, Ring.choose_eq_smul, smul_eq_mul]
  congr 1
  induction ν with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.eval_mul,
        Polynomial.smeval_mul, ih]
    simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]

lemma descPochhammer_natDegree_le (ν : ℕ) :
    (Polynomial.C ((ν.factorial : ℚ)⁻¹) * descPochhammer ℚ ν).natDegree ≤ ν := by
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C, zero_add]
  induction ν with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right]
    refine le_trans Polynomial.natDegree_mul_le ?_
    have h1 : (Polynomial.X - (k : Polynomial ℚ)).natDegree ≤ 1 := by
      have : (Polynomial.X - (k : Polynomial ℚ)) =
          Polynomial.C (1 : ℚ) * (Polynomial.X - Polynomial.C (k : ℚ)) := by simp
      rw [this]
      exact linear_factor_natDegree_le 1 (k : ℚ)
    omega

/-- Lemma 3.1 (vanishing order): `b_{h,ν} = 0` for all `0 ≤ ν < (n + 1) * N`. -/
theorem padeTaylorCoeff_eq_zero {d n h N ν : ℕ} (hnd : n < d) (hh : h ≤ n)
    (hν : ν < (n + 1) * N) :
    padeTaylorCoeff d n h N ν = 0 := by
  unfold padeTaylorCoeff
  suffices hsum : ∑ r ∈ Finset.range (n + 1),
      ∑ ℓ ∈ Finset.range (padeRho h r N),
        padeCoeff d n h N r ℓ * Ring.choose (padeOmega d r + (ℓ : ℚ)) ν = 0 by
    rw [hsum, mul_zero]
  set f : Polynomial ℚ := Polynomial.C ((ν.factorial : ℚ)⁻¹) * descPochhammer ℚ ν
  have hf_deg : f.natDegree < (n + 1) * N := lt_of_le_of_lt (descPochhammer_natDegree_le ν) hν
  have hvan := padeCoeff_sum_eval_eq_zero (d := d) hnd hh f hf_deg
  have hbi : ∑ x ∈ padeIndexSet n h N, padeCoeff d n h N x.1 x.2 * f.eval (padeNode d x) =
      ∑ r ∈ Finset.range (n + 1),
        ∑ ℓ ∈ Finset.range (padeRho h r N),
          padeCoeff d n h N r ℓ * Ring.choose (padeOmega d r + (ℓ : ℚ)) ν := by
    unfold padeIndexSet
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      change padeCoeff d n h N r ℓ * f.eval (padeOmega d r + (ℓ : ℚ)) = _
      rw [descPochhammer_eval_eq_choose]
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_map] at hx₁ hx₂
      rcases hx₁ with ⟨ℓ₁, _, rfl⟩
      rcases hx₂ with ⟨ℓ₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  rw [← hbi]
  exact hvan

/-! ### Subsection 3.2: Nonvanishing of the Padé Determinant (Lemma 3.2) -/

/-- Formal binomial power series `(1 - X)^q = ∑_{ν=0}^∞ (-1)^ν C(q, ν) X^ν ∈ ℚ[[X]]`. -/
noncomputable def binomPS (q : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun ν => (-1 : ℚ) ^ ν * Ring.choose q ν

lemma binomPS_coeff (q : ℚ) (ν : ℕ) :
    PowerSeries.coeff ν (binomPS q) = (-1 : ℚ) ^ ν * Ring.choose q ν := by
  simp [binomPS]

lemma binomPS_zero : binomPS 0 = 1 := by
  ext ν
  rw [binomPS_coeff, PowerSeries.coeff_one]
  cases ν with
  | zero => simp
  | succ k => simp

lemma binomPS_one : binomPS 1 = 1 - PowerSeries.X := by
  ext ν
  rw [binomPS_coeff, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X]
  match ν with
  | 0 => simp
  | 1 => simp
  | k + 2 =>
    have h0 : Ring.choose (1 : ℚ) (k + 2) = 0 := by
      rw [← Nat.cast_one, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    simp [h0]

lemma binomPS_add (q₁ q₂ : ℚ) : binomPS (q₁ + q₂) = binomPS q₁ * binomPS q₂ := by
  ext ν
  rw [binomPS_coeff, PowerSeries.coeff_mul, Ring.add_choose_eq ν (Commute.all q₁ q₂),
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [binomPS_coeff, binomPS_coeff, ← hij, pow_add]
  ring

lemma binomPS_natCast (ℓ : ℕ) : binomPS (ℓ : ℚ) = (1 - PowerSeries.X) ^ ℓ := by
  induction ℓ with
  | zero => simp [binomPS_zero]
  | succ k ih =>
    rw [Nat.cast_succ, binomPS_add, ih, binomPS_one, pow_succ]

/-- The `(n + 1) × (n + 1)` Padé polynomial matrix `(P_{h,r}(1 - X))_{0 ≤ h, r ≤ n}`. -/
noncomputable def padeMatrix (d n N : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial ℚ) :=
  Matrix.of fun h r => (padePoly d n h.val N r.val).comp (1 - Polynomial.X)

private lemma one_sub_X_natDegree_le : (1 - Polynomial.X : Polynomial ℚ).natDegree ≤ 1 := by
  have : (1 - Polynomial.X : Polynomial ℚ) =
      Polynomial.C (-1 : ℚ) * (Polynomial.X - Polynomial.C 1) := by
    simp only [map_neg, map_one]; ring
  rw [this]
  exact linear_factor_natDegree_le (-1) 1

lemma comp_one_sub_X_natDegree_le (p : Polynomial ℚ) {k : ℕ} (hp : p.natDegree ≤ k) :
    (p.comp (1 - Polynomial.X)).natDegree ≤ k := by
  calc (p.comp (1 - Polynomial.X)).natDegree
      ≤ p.natDegree * (1 - Polynomial.X : Polynomial ℚ).natDegree := Polynomial.natDegree_comp_le
    _ ≤ k * 1 := Nat.mul_le_mul hp one_sub_X_natDegree_le
    _ = k := mul_one k

private lemma one_sub_X_pow_natDegree_le (i : ℕ) :
    ((1 - Polynomial.X : Polynomial ℚ) ^ i).natDegree ≤ i := by
  calc ((1 - Polynomial.X : Polynomial ℚ) ^ i).natDegree
      ≤ i * (1 - Polynomial.X : Polynomial ℚ).natDegree := Polynomial.natDegree_pow_le
    _ ≤ i * 1 := Nat.mul_le_mul_left i one_sub_X_natDegree_le
    _ = i := mul_one i

lemma comp_one_sub_X_coeff_top (p : Polynomial ℚ) {k : ℕ} (hp : p.natDegree ≤ k) :
    (p.comp (1 - Polynomial.X)).coeff k = (-1 : ℚ) ^ k * p.coeff k := by
  have hsum : p = ∑ i ∈ Finset.range (k + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow' p (n := k + 1) (by omega)
  conv_lhs => rw [hsum]
  rw [Polynomial.sum_comp]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  rw [Finset.sum_eq_single k]
  · have hpow : ((1 - Polynomial.X : Polynomial ℚ) ^ k).coeff k = (-1 : ℚ) ^ k := by
      clear hp hsum p
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, poly_coeff_mul_of_natDegree_le _ _ (one_sub_X_pow_natDegree_le m)
            one_sub_X_natDegree_le, ih, pow_succ]
        simp [Polynomial.coeff_one]
    rw [hpow, mul_comm]
  · intro i hi hne
    rw [Finset.mem_range] at hi
    have h0 : ((1 - Polynomial.X : Polynomial ℚ) ^ i).coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (one_sub_X_pow_natDegree_le i) (by omega))
    rw [h0, mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

lemma padePoly_comp_coe_mul_binomPS (d n h N r : ℕ) :
    (((padePoly d n h N r).comp (1 - Polynomial.X) : Polynomial ℚ) : PowerSeries ℚ) *
      binomPS (padeOmega d r) =
    ∑ ℓ ∈ Finset.range (padeRho h r N),
      PowerSeries.C (padeCoeff d n h N r ℓ) * binomPS (padeOmega d r + (ℓ : ℚ)) := by
  unfold padePoly
  rw [Polynomial.sum_comp]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
  change Polynomial.coeToPowerSeries.ringHom
      (∑ x ∈ Finset.range (padeRho h r N), Polynomial.C (padeCoeff d n h N r x) * (1 - Polynomial.X) ^ x) *
      binomPS (padeOmega d r) = _
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  change (((Polynomial.C (padeCoeff d n h N r ℓ) * (1 - Polynomial.X) ^ ℓ : Polynomial ℚ) : PowerSeries ℚ)) *
      binomPS (padeOmega d r) = _
  rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_X, mul_assoc, ← binomPS_natCast ℓ, ← binomPS_add,
      add_comm (ℓ : ℚ)]

lemma powerSeries_det_coeff_zero_of_col0 {m K : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) (PowerSeries ℚ))
    (hcol : ∀ h : Fin (m + 1), ∀ ν < K, PowerSeries.coeff ν (A h 0) = 0) :
    ∀ ν < K, PowerSeries.coeff ν A.det = 0 := by
  intro ν hν
  rw [Matrix.det_apply, map_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [Units.smul_def, map_zsmul]
  suffices hprod : PowerSeries.coeff ν (∏ i : Fin (m + 1), A (σ i) i) = 0 by
    rw [hprod, smul_zero]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => A (σ i) i) (Finset.mem_univ (0 : Fin (m + 1)))]
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [hcol (σ 0) ij.1 (by omega), zero_mul]

/-- Lemma 3.2: The Padé determinant `Δ(z) = det(P_{h,r}(1 - z))_{0 ≤ h,r ≤ n}` equals
`((-1)^((n+1)N) ∏_{h=0}^n c_{h,h,N}) z^((n+1)N)`. -/
theorem padeDet_eq_monomial {d n N : ℕ} (hnd : n < d) (hN : 1 ≤ N) :
    (padeMatrix d n N).det =
      Polynomial.C ((-1 : ℚ) ^ ((n + 1) * N) *
        ∏ h : Fin (n + 1), padeCoeff d n h.val N h.val N) *
        Polynomial.X ^ ((n + 1) * N) := by
  set Δ := (padeMatrix d n N).det
  have hEntryDeg : ∀ h r : Fin (n + 1),
      ((padeMatrix d n N) h r).natDegree ≤ if r = h then N else N - 1 := by
    intro h r
    simp only [padeMatrix, Matrix.of_apply]
    refine comp_one_sub_X_natDegree_le _ ?_
    have h1 := padePoly_natDegree_le d n h.val N r.val
    unfold padeRho at h1
    by_cases heq : r = h
    · subst heq; simpa using h1
    · have hne : r.val ≠ h.val := fun hv => heq (Fin.ext hv)
      simpa [heq, hne] using h1
  have hTermDeg : ∀ σ : Equiv.Perm (Fin (n + 1)),
      (∏ h : Fin (n + 1), (padeMatrix d n N) (σ h) h).natDegree ≤
        ∑ h : Fin (n + 1), (if h = σ h then N else N - 1) := by
    intro σ
    refine le_trans (Polynomial.natDegree_prod_le Finset.univ _) ?_
    refine Finset.sum_le_sum fun h _ => hEntryDeg (σ h) h
  have hΔ_deg : Δ.natDegree ≤ (n + 1) * N := by
    dsimp only [Δ]
    rw [Matrix.det_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hunit : ((Equiv.Perm.sign σ : ℤ) : Polynomial ℚ).natDegree = 0 :=
      Polynomial.natDegree_intCast _
    rw [hunit, zero_add]
    refine le_trans (hTermDeg σ) ?_
    calc ∑ h : Fin (n + 1), (if h = σ h then N else N - 1)
        ≤ ∑ _h : Fin (n + 1), N := Finset.sum_le_sum fun h _ => by split_ifs <;> omega
      _ = (n + 1) * N := by simp
  have hΔ_top : Δ.coeff ((n + 1) * N) =
      (-1 : ℚ) ^ ((n + 1) * N) * ∏ h : Fin (n + 1), padeCoeff d n h.val N h.val N := by
    dsimp only [Δ]
    rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (n + 1)))]
    · simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq]
      have hprod_coeff :
          (∏ h : Fin (n + 1), (padeMatrix d n N) h h).coeff ((n + 1) * N) =
          ∏ h : Fin (n + 1), ((padeMatrix d n N) h h).coeff N := by
        have hgen : ∀ S : Finset (Fin (n + 1)),
            (∏ h ∈ S, (padeMatrix d n N) h h).coeff (S.card * N) =
            ∏ h ∈ S, ((padeMatrix d n N) h h).coeff N := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a s has ih =>
            rw [Finset.prod_insert has, Finset.prod_insert has,
                Finset.card_insert_of_notMem has, add_mul, one_mul, add_comm (s.card * N) N]
            have ha_deg : ((padeMatrix d n N) a a).natDegree ≤ N := by
              simpa using hEntryDeg a a
            have hs_deg : (∏ h ∈ s, (padeMatrix d n N) h h).natDegree ≤ s.card * N := by
              refine le_trans (Polynomial.natDegree_prod_le s _) ?_
              calc ∑ h ∈ s, ((padeMatrix d n N) h h).natDegree
                  ≤ ∑ _h ∈ s, N := Finset.sum_le_sum fun h _ => by simpa using hEntryDeg h h
                _ = s.card * N := by simp
            rw [poly_coeff_mul_of_natDegree_le _ _ ha_deg hs_deg, ih]
        simpa using hgen Finset.univ
      rw [hprod_coeff]
      have hdiag : ∀ h : Fin (n + 1),
          ((padeMatrix d n N) h h).coeff N = (-1 : ℚ) ^ N * padeCoeff d n h.val N h.val N := by
        intro h
        simp only [padeMatrix, Matrix.of_apply]
        rw [comp_one_sub_X_coeff_top _ (by
          have := padePoly_natDegree_le d n h.val N h.val
          unfold padeRho at this; simpa using this)]
        rw [padePoly_coeff]
        unfold padeRho
        simp
      simp_rw [hdiag, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← pow_mul, mul_comm N (n + 1)]
    · intro σ _ hσ1
      rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul]
      have hne_exists : ∃ h : Fin (n + 1), h ≠ σ h := by
        by_contra hall
        push Not at hall
        apply hσ1
        ext h
        exact congrArg Fin.val (hall h).symm
      rcases hne_exists with ⟨h₀, hh₀⟩
      have hlt : ∑ h : Fin (n + 1), (if h = σ h then N else N - 1) < (n + 1) * N := by
        have hle : ∀ h ∈ (Finset.univ : Finset (Fin (n + 1))),
            (if h = σ h then N else N - 1) ≤ N := fun h _ => by split_ifs <;> omega
        have hlt₀ : (if h₀ = σ h₀ then N else N - 1) < N := by
          simp [hh₀]; omega
        calc ∑ h : Fin (n + 1), (if h = σ h then N else N - 1)
            < ∑ _h : Fin (n + 1), N := Finset.sum_lt_sum hle ⟨h₀, Finset.mem_univ h₀, hlt₀⟩
          _ = (n + 1) * N := by simp
      have hzero : (∏ h : Fin (n + 1), (padeMatrix d n N) (σ h) h).coeff ((n + 1) * N) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hTermDeg σ) hlt)
      rw [hzero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hΔ_low : ∀ ν < (n + 1) * N, Δ.coeff ν = 0 := by
    set φ : Polynomial ℚ →+* PowerSeries ℚ := Polynomial.coeToPowerSeries.ringHom
    set M_ps : Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries ℚ) := (padeMatrix d n N).map φ
    set U : Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries ℚ) :=
      Matrix.of fun r j => if j = 0 then binomPS (padeOmega d r.val) else if r = j then 1 else 0
    have hU_tri : U.IsLowerTriangular := by
      intro i j hij
      have hij' : i < j := hij
      simp only [U, Matrix.of_apply]
      have hj0 : j ≠ 0 := by
        intro hj; subst hj; exact Fin.not_lt_zero i hij'
      have hne : i ≠ j := ne_of_lt hij'
      simp [hj0, hne]
    have hU_det : U.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular U hU_tri]
      refine Finset.prod_eq_one fun i _ => ?_
      simp only [U, Matrix.of_apply]
      split_ifs with hi0
      · subst hi0; simp [padeOmega, binomPS_zero]
      · simp
    have hdet_eq : (Δ : PowerSeries ℚ) = (M_ps * U).det := by
      rw [Matrix.det_mul, hU_det, mul_one]
      exact RingHom.map_det φ (padeMatrix d n N)
    have hcol0 : ∀ h : Fin (n + 1), ∀ ν < (n + 1) * N,
        PowerSeries.coeff ν ((M_ps * U) h 0) = 0 := by
      intro h ν hν
      simp only [Matrix.mul_apply, M_ps, Matrix.map_apply, U, Matrix.of_apply, ↓reduceIte,
        padeMatrix, φ, Polynomial.coeToPowerSeries.ringHom_apply]
      have hsum_eq :
          ∑ r : Fin (n + 1),
            (((padePoly d n h.val N r.val).comp (1 - Polynomial.X) : Polynomial ℚ) : PowerSeries ℚ) *
              binomPS (padeOmega d r.val) =
          ∑ r ∈ Finset.range (n + 1),
            ∑ ℓ ∈ Finset.range (padeRho h.val r N),
              PowerSeries.C (padeCoeff d n h.val N r ℓ) * binomPS (padeOmega d r + (ℓ : ℚ)) := by
        rw [Fin.sum_univ_eq_sum_range (fun r =>
          (((padePoly d n h.val N r).comp (1 - Polynomial.X) : Polynomial ℚ) : PowerSeries ℚ) *
            binomPS (padeOmega d r))]
        refine Finset.sum_congr rfl fun r _ => padePoly_comp_coe_mul_binomPS d n h.val N r
      rw [hsum_eq]
      simp only [map_sum, PowerSeries.coeff_C_mul, binomPS_coeff]
      have hpull :
          ∑ r ∈ Finset.range (n + 1),
            ∑ ℓ ∈ Finset.range (padeRho h.val r N),
              padeCoeff d n h.val N r ℓ * ((-1 : ℚ) ^ ν * Ring.choose (padeOmega d r + (ℓ : ℚ)) ν) =
          padeTaylorCoeff d n h.val N ν := by
        unfold padeTaylorCoeff
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        ring
      rw [hpull]
      exact padeTaylorCoeff_eq_zero hnd (Nat.lt_succ_iff.mp h.isLt) hν
    intro ν hν
    have hps := powerSeries_det_coeff_zero_of_col0 (M_ps * U) hcol0 ν hν
    rw [← hdet_eq, Polynomial.coeff_coe] at hps
    exact hps
  ext k
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k = (n + 1) * N
  · subst hk; simp [hΔ_top]
  · simp only [hk, ↓reduceIte, mul_zero]
    by_cases hlt : k < (n + 1) * N
    · exact hΔ_low k hlt
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Corollary of Lemma 3.2: `Δ(z) ≠ 0` for every nonzero `z ∈ ℚ`. -/
theorem padeDet_eval_ne_zero {d n N : ℕ} (hnd : n < d) (hN : 1 ≤ N) {z : ℚ} (hz : z ≠ 0) :
    ((padeMatrix d n N).det).eval z ≠ 0 := by
  rw [padeDet_eq_monomial hnd hN, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) (pow_ne_zero _ hz)
  refine Finset.prod_ne_zero_iff.mpr fun h _ => ?_
  refine padeCoeff_ne_zero hnd ?_
  rw [mem_padeIndexSet]
  exact ⟨Nat.lt_succ_iff.mp h.isLt, by simp [padeRho]⟩


/-! ### Subsection 3.3: Archimedean Denominator Clearing and Bounds (Proposition 3.3) -/

/-- Common denominator `D_N := N! * ((N+1)!)^n * lcm(1, ..., d(N+1))^n` from (3.4). -/
def padeDenom (d n N : ℕ) : ℕ :=
  N.factorial * ((N + 1).factorial) ^ n * ((Finset.Icc 1 (d * (N + 1))).lcm id) ^ n

lemma padeDenom_pos (d n N : ℕ) : 0 < padeDenom d n N := by
  unfold padeDenom
  exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos N) (pow_pos (Nat.factorial_pos _) n))
    (pow_pos (lcm_Icc_pos _) n)

/-- Product of `(ℓ - ℓ')` over `ℓ' ∈ (range M).erase ℓ` equals `(-1)^(M-1-ℓ) * ℓ! * (M-1-ℓ)!`. -/
lemma prod_erase_sub_eq_factorial {M ℓ : ℕ} (hℓ : ℓ < M) :
    (∏ ℓ' ∈ (Finset.range M).erase ℓ, ((ℓ : ℚ) - (ℓ' : ℚ))) =
      (-1 : ℚ) ^ (M - 1 - ℓ) * ((ℓ.factorial * (M - 1 - ℓ).factorial : ℕ) : ℚ) := by
  set S1 := (Finset.range M).filter (fun ℓ' => ℓ' < ℓ)
  set S2 := (Finset.range M).filter (fun ℓ' => ℓ < ℓ')
  have hsplit : (Finset.range M).erase ℓ = S1 ∪ S2 := by
    ext ℓ'
    simp only [S1, S2, Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    omega
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro ℓ' h1 h2
    simp only [S1, S2, Finset.mem_filter] at h1 h2
    omega
  rw [hsplit, Finset.prod_union hdisj]
  have hS1_eq : S1 = Finset.range ℓ := by
    ext ℓ'; simp only [S1, Finset.mem_filter, Finset.mem_range]; omega
  have hP1 : ∏ ℓ' ∈ S1, ((ℓ : ℚ) - (ℓ' : ℚ)) = (ℓ.factorial : ℚ) := by
    rw [hS1_eq]
    have hbij : ∏ ℓ' ∈ Finset.range ℓ, ((ℓ : ℚ) - (ℓ' : ℚ)) =
        ∏ k ∈ Finset.range ℓ, ((k + 1 : ℕ) : ℚ) := by
      refine Finset.prod_bij (fun ℓ' _ => ℓ - 1 - ℓ') ?_ ?_ ?_ ?_
      · intro ℓ' h; simp only [Finset.mem_range] at h ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_range] at ha hb; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨ℓ - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro ℓ' h; simp only [Finset.mem_range] at h
        have hc : ((ℓ - 1 - ℓ' + 1 : ℕ) : ℚ) = (ℓ : ℚ) - (ℓ' : ℚ) := by
          have : ℓ - 1 - ℓ' + 1 = ℓ - ℓ' := by omega
          rw [this, Nat.cast_sub (by omega)]
        exact hc.symm
    rw [hbij, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have hP2 : ∏ ℓ' ∈ S2, ((ℓ : ℚ) - (ℓ' : ℚ)) =
      (-1 : ℚ) ^ (M - 1 - ℓ) * ((M - 1 - ℓ).factorial : ℚ) := by
    have hbij : ∏ ℓ' ∈ S2, ((ℓ : ℚ) - (ℓ' : ℚ)) =
        ∏ k ∈ Finset.range (M - 1 - ℓ), (-((k + 1 : ℕ) : ℚ)) := by
      refine Finset.prod_bij (fun ℓ' _ => ℓ' - ℓ - 1) ?_ ?_ ?_ ?_
      · intro ℓ' h; simp only [S2, Finset.mem_filter, Finset.mem_range] at h ⊢; omega
      · intro a ha b hb hab; simp only [S2, Finset.mem_filter, Finset.mem_range] at ha hb; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨ℓ + 1 + k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
      · intro ℓ' h; simp only [S2, Finset.mem_filter, Finset.mem_range] at h
        have hc : ((ℓ' - ℓ - 1 + 1 : ℕ) : ℚ) = (ℓ' : ℚ) - (ℓ : ℚ) := by
          have : ℓ' - ℓ - 1 + 1 = ℓ' - ℓ := by omega
          rw [this, Nat.cast_sub (by omega)]
        rw [hc]; ring
    rw [hbij, Finset.prod_neg, Finset.card_range, ← Nat.cast_prod,
        Finset.prod_range_add_one_eq_factorial]
  rw [hP1, hP2, Nat.cast_mul]
  ring

/-- Factorization (3.8) of `padeCoeff d n h N r ℓ` into `s = r` and `s ≠ r` factors. -/
lemma padeCoeff_factorization {d n h N r ℓ : ℕ} (hd : 2 ≤ d) (hr : r ≤ n)
    (hℓ : ℓ < padeRho h r N) :
    padeCoeff d n h N r ℓ =
      ((-1 : ℚ) ^ (padeRho h r N - 1 - ℓ) /
        ((ℓ.factorial * (padeRho h r N - 1 - ℓ).factorial : ℕ) : ℚ)) *
      ∏ s ∈ (Finset.range (n + 1)).erase r,
        ((d : ℚ) ^ (padeRho h s N) /
          ∏ ℓ' ∈ Finset.range (padeRho h s N),
            ((((r : ℤ) - (s : ℤ)) + (d : ℤ) * ((ℓ : ℤ) - (ℓ' : ℤ)) : ℤ) : ℚ)) := by
  unfold padeCoeff
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set T_eq := ((Finset.range (padeRho h r N)).erase ℓ).map
    ⟨fun ℓ' => (r, ℓ'), fun _ _ h => (Prod.mk.inj h).2⟩
  set T_ne := ((Finset.range (n + 1)).erase r).biUnion fun s =>
    (Finset.range (padeRho h s N)).map ⟨fun ℓ' => (s, ℓ'), fun _ _ h => (Prod.mk.inj h).2⟩
  have hsplit : (padeIndexSet n h N).erase (r, ℓ) = T_eq ∪ T_ne := by
    ext x
    simp only [Finset.mem_erase, mem_padeIndexSet, Finset.mem_union, T_eq, T_ne,
      Finset.mem_map, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hne, hx1, hx2⟩
      by_cases hxr : x.1 = r
      · left
        refine ⟨x.2, ⟨?_, by rwa [← hxr]⟩, Prod.ext hxr.symm rfl⟩
        intro heq; exact hne (Prod.ext hxr heq)
      · right
        exact ⟨x.1, ⟨hxr, Nat.lt_succ_iff.mpr hx1⟩, x.2, hx2, Prod.eta x⟩
    · rintro (⟨ℓ', ⟨hne, hlt⟩, rfl⟩ | ⟨s, ⟨hsr, hsn⟩, ℓ', hlt, rfl⟩)
      · exact ⟨fun h => hne (Prod.mk.inj h).2, hr, hlt⟩
      · exact ⟨fun h => hsr (Prod.mk.inj h).1, Nat.lt_succ_iff.mp hsn, hlt⟩
  have hdisj : Disjoint T_eq T_ne := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [T_eq, T_ne, Finset.mem_map, Finset.mem_biUnion, Finset.mem_erase] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩
    rcases h2 with ⟨s, ⟨hsr, _⟩, _, _, heq⟩
    exact hsr (Prod.mk.inj heq).1
  rw [hsplit, Finset.prod_union hdisj]
  congr 1
  · simp only [T_eq, Finset.prod_map]
    have hcongr : ∏ ℓ' ∈ (Finset.range (padeRho h r N)).erase ℓ,
        (padeNode d (r, ℓ) - padeNode d ((⟨fun ℓ' => (r, ℓ'), fun _ _ h => (Prod.mk.inj h).2⟩ : ℕ ↪ ℕ × ℕ) ℓ'))⁻¹ =
        ∏ ℓ' ∈ (Finset.range (padeRho h r N)).erase ℓ, ((ℓ : ℚ) - (ℓ' : ℚ))⁻¹ := by
      refine Finset.prod_congr rfl fun ℓ' _ => ?_
      change (padeOmega d r + (ℓ : ℚ) - (padeOmega d r + (ℓ' : ℚ)))⁻¹ = _
      congr 1; ring
    rw [hcongr, Finset.prod_inv_distrib, prod_erase_sub_eq_factorial hℓ]
    have hneg1 : ((-1 : ℚ) ^ (padeRho h r N - 1 - ℓ))⁻¹ = (-1 : ℚ) ^ (padeRho h r N - 1 - ℓ) := by
      rw [← inv_pow, inv_neg, inv_one]
    rw [mul_inv, hneg1, div_eq_mul_inv]
  · simp only [T_ne]
    rw [Finset.prod_biUnion]
    · refine Finset.prod_congr rfl fun s _ => ?_
      rw [Finset.prod_map]
      have hcongr : ∏ ℓ' ∈ Finset.range (padeRho h s N),
          (padeNode d (r, ℓ) - padeNode d ((⟨fun ℓ' => (s, ℓ'), fun _ _ h => (Prod.mk.inj h).2⟩ : ℕ ↪ ℕ × ℕ) ℓ'))⁻¹ =
          ∏ ℓ' ∈ Finset.range (padeRho h s N),
            ((d : ℚ) / ((((r : ℤ) - (s : ℤ)) + (d : ℤ) * ((ℓ : ℤ) - (ℓ' : ℤ)) : ℤ) : ℚ)) := by
        refine Finset.prod_congr rfl fun ℓ' _ => ?_
        change ((r : ℚ) / (d : ℚ) + (ℓ : ℚ) - ((s : ℚ) / (d : ℚ) + (ℓ' : ℚ)))⁻¹ = _
        have hterm' : ((r : ℚ) / (d : ℚ) + (ℓ : ℚ) - ((s : ℚ) / (d : ℚ) + (ℓ' : ℚ))) =
            ((((r : ℤ) - (s : ℤ)) + (d : ℤ) * ((ℓ : ℤ) - (ℓ' : ℤ)) : ℤ) : ℚ) / (d : ℚ) := by
          push_cast; field_simp [hd0]; ring
        rw [hterm', inv_div]
      rw [hcongr, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    · intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_map] at hx₁ hx₂
      rcases hx₁ with ⟨_, _, rfl⟩
      rcases hx₂ with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm

/-- Proposition 3.3 (integrality): `D_N * c_{h,r,ℓ} ∈ ℤ`. -/
theorem padeDenom_mul_padeCoeff_isInt {d n h N r ℓ : ℕ}
    (hd : 2 ≤ d) (hnd : n < d) (hN : 1 ≤ N) (hr : r ≤ n) (hℓ : ℓ < padeRho h r N) :
    ∃ z : ℤ, (z : ℚ) = (padeDenom d n N : ℚ) * padeCoeff d n h N r ℓ := by
  have hℓN : ℓ ≤ N := by unfold padeRho at hℓ; split_ifs at hℓ <;> omega
  have hρ_le : padeRho h r N - 1 ≤ N := by unfold padeRho; split_ifs <;> omega
  rw [padeCoeff_factorization hd hr hℓ]
  have hdvd1 : ℓ.factorial * (padeRho h r N - 1 - ℓ).factorial ∣ N.factorial := by
    have h1 : ℓ.factorial * (padeRho h r N - 1 - ℓ).factorial ∣ (padeRho h r N - 1).factorial := by
      refine ⟨Nat.choose (padeRho h r N - 1) ℓ, ?_⟩
      have h := Nat.choose_mul_factorial_mul_factorial (show ℓ ≤ padeRho h r N - 1 by omega)
      linarith
    exact dvd_trans h1 (Nat.factorial_dvd_factorial hρ_le)
  rcases hdvd1 with ⟨q₁, hq₁⟩
  have hs_int : ∀ s ∈ (Finset.range (n + 1)).erase r,
      ∃ z : ℤ, (z : ℚ) =
        (((N + 1).factorial * (Finset.Icc 1 (d * (N + 1))).lcm id : ℕ) : ℚ) *
        ((d : ℚ) ^ (padeRho h s N) /
          ∏ ℓ' ∈ Finset.range (padeRho h s N),
            ((((r : ℤ) - (s : ℤ)) + (d : ℤ) * ((ℓ : ℤ) - (ℓ' : ℤ)) : ℤ) : ℚ)) := by
    intro s hs
    simp only [Finset.mem_erase, Finset.mem_range] at hs
    have ha1 : 1 ≤ ((r : ℤ) - (s : ℤ)).natAbs := by omega
    have ha2 : ((r : ℤ) - (s : ℤ)).natAbs < d := by omega
    have hM_le : padeRho h s N ≤ N + 1 := by unfold padeRho; split_ifs <;> omega
    have hdvd_s := lemma_2_2_dvd hd hN hM_le hℓN ((r : ℤ) - (s : ℤ)) ha1 ha2
    have hfac_dvd : (padeRho h s N).factorial ∣ (N + 1).factorial :=
      Nat.factorial_dvd_factorial hM_le
    rcases hfac_dvd with ⟨c_fac, hc_fac⟩
    rcases hdvd_s with ⟨z_s, hz_s⟩
    refine ⟨z_s * (c_fac : ℤ), ?_⟩
    have hden_ne : (∏ ℓ' ∈ Finset.range (padeRho h s N),
        ((((r : ℤ) - (s : ℤ)) + (d : ℤ) * ((ℓ : ℤ) - (ℓ' : ℤ)) : ℤ) : ℚ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun ℓ' _ => Int.cast_ne_zero.mpr fun h0 => ?_
      have hdvd_a : (d : ℤ) ∣ ((r : ℤ) - (s : ℤ)) := ⟨-((ℓ : ℤ) - (ℓ' : ℤ)), by linarith⟩
      have hle_a : d ≤ ((r : ℤ) - (s : ℤ)).natAbs := Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp hdvd_a)
      omega
    have hz_q : ((d ^ (padeRho h s N) * (padeRho h s N).factorial *
        (Finset.Icc 1 (d * (N + 1))).lcm id : ℕ) : ℚ) =
        (∏ ℓ' ∈ Finset.range (padeRho h s N),
          ((((r : ℤ) - (s : ℤ)) + (d : ℤ) * ((ℓ : ℤ) - (ℓ' : ℤ)) : ℤ) : ℚ)) * (z_s : ℚ) := by
      have hcast := congrArg (Int.cast : ℤ → ℚ) hz_s
      push_cast at hcast ⊢
      exact hcast
    rw [mul_div_assoc', eq_div_iff hden_ne]
    calc ((z_s * (c_fac : ℤ) : ℤ) : ℚ) *
            ∏ ℓ' ∈ Finset.range (padeRho h s N),
              ((((r : ℤ) - (s : ℤ)) + (d : ℤ) * ((ℓ : ℤ) - (ℓ' : ℤ)) : ℤ) : ℚ)
        = (c_fac : ℚ) *
            ((∏ ℓ' ∈ Finset.range (padeRho h s N),
              ((((r : ℤ) - (s : ℤ)) + (d : ℤ) * ((ℓ : ℤ) - (ℓ' : ℤ)) : ℤ) : ℚ)) * (z_s : ℚ)) := by
            push_cast; ring
      _ = (c_fac : ℚ) * ((d ^ (padeRho h s N) * (padeRho h s N).factorial *
            (Finset.Icc 1 (d * (N + 1))).lcm id : ℕ) : ℚ) := by rw [← hz_q]
      _ = (((N + 1).factorial * (Finset.Icc 1 (d * (N + 1))).lcm id : ℕ) : ℚ) *
            (d : ℚ) ^ (padeRho h s N) := by
            rw [hc_fac]; push_cast; ring
  choose zf hzf using hs_int
  have hcard_erase : ((Finset.range (n + 1)).erase r).card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
    omega
  refine ⟨(-1 : ℤ) ^ (padeRho h r N - 1 - ℓ) * (q₁ : ℤ) *
      ∏ s ∈ ((Finset.range (n + 1)).erase r).attach, zf s.1 s.2, ?_⟩
  have hprod_z :
      ((∏ s ∈ ((Finset.range (n + 1)).erase r).attach, zf s.1 s.2 : ℤ) : ℚ) =
      ((((N + 1).factorial * (Finset.Icc 1 (d * (N + 1))).lcm id : ℕ) : ℚ) ^ n) *
      ∏ s ∈ (Finset.range (n + 1)).erase r,
        ((d : ℚ) ^ (padeRho h s N) /
          ∏ ℓ' ∈ Finset.range (padeRho h s N),
            ((((r : ℤ) - (s : ℤ)) + (d : ℤ) * ((ℓ : ℤ) - (ℓ' : ℤ)) : ℤ) : ℚ)) := by
    rw [Int.cast_prod]
    trans ∏ s ∈ ((Finset.range (n + 1)).erase r).attach,
        ((((N + 1).factorial * (Finset.Icc 1 (d * (N + 1))).lcm id : ℕ) : ℚ) *
          ((d : ℚ) ^ (padeRho h s.1 N) /
            ∏ ℓ' ∈ Finset.range (padeRho h s.1 N),
              ((((r : ℤ) - (s.1 : ℤ)) + (d : ℤ) * ((ℓ : ℤ) - (ℓ' : ℤ)) : ℤ) : ℚ)))
    · exact Finset.prod_congr rfl fun s _ => hzf s.1 s.2
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_attach, hcard_erase]
      congr 1
      exact Finset.prod_attach ((Finset.range (n + 1)).erase r) fun s =>
        (d : ℚ) ^ (padeRho h s N) /
          ∏ ℓ' ∈ Finset.range (padeRho h s N),
            ((((r : ℤ) - (s : ℤ)) + (d : ℤ) * ((ℓ : ℤ) - (ℓ' : ℤ)) : ℤ) : ℚ)
  have hden1_ne : ((ℓ.factorial * (padeRho h r N - 1 - ℓ).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  have hq1_eq : (N.factorial : ℚ) *
      ((-1 : ℚ) ^ (padeRho h r N - 1 - ℓ) /
        ((ℓ.factorial * (padeRho h r N - 1 - ℓ).factorial : ℕ) : ℚ)) =
      (-1 : ℚ) ^ (padeRho h r N - 1 - ℓ) * (q₁ : ℚ) := by
    rw [hq₁, Nat.cast_mul]
    field_simp [hden1_ne]
  rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
      hprod_z, ← hq1_eq]
  unfold padeDenom
  push_cast
  rw [mul_pow]
  ring

/-- The cleared integer coefficient `D_N * c_{h,r,ℓ} ∈ ℤ`. -/
def padeClearedCoeff (d n h N r ℓ : ℕ) : ℤ :=
  ((padeDenom d n N : ℚ) * padeCoeff d n h N r ℓ).num

lemma padeClearedCoeff_cast {d n h N r ℓ : ℕ}
    (hd : 2 ≤ d) (hnd : n < d) (hN : 1 ≤ N) (hr : r ≤ n) (hℓ : ℓ < padeRho h r N) :
    (padeClearedCoeff d n h N r ℓ : ℚ) = (padeDenom d n N : ℚ) * padeCoeff d n h N r ℓ := by
  rcases padeDenom_mul_padeCoeff_isInt hd hnd hN hr hℓ with ⟨z, hz⟩
  unfold padeClearedCoeff
  rw [← hz, Rat.num_intCast]

/-- Helper: `∏_{ℓ'=0}^{M-1} |(a/d) + ℓ - ℓ'| ≥ (1/d^3) * (N - 3)! / 2^N`. -/
lemma arith_prog_abs_prod_ge {d N M ℓ : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (hM_lo : N ≤ M) (hM_hi : M ≤ N + 1) (hℓ : ℓ ≤ N)
    (a : ℤ) (ha1 : 1 ≤ a.natAbs) (ha2 : a.natAbs < d) :
    ((N - 3).factorial : ℝ) / ((d : ℝ) ^ 3 * (2 : ℝ) ^ N) ≤
      ∏ ℓ' ∈ Finset.range M,
        |((a : ℝ) / (d : ℝ)) + (ℓ : ℝ) - (ℓ' : ℝ)| := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hfac_ge : ∀ ℓ' : ℕ, (1 : ℝ) / (d : ℝ) ≤ |((a : ℝ) / (d : ℝ)) + (ℓ : ℝ) - (ℓ' : ℝ)| := by
    intro ℓ'
    have hne : a + (d : ℤ) * ((ℓ : ℤ) - (ℓ' : ℤ)) ≠ 0 := by
      intro h0
      have hdvd_a : (d : ℤ) ∣ a := ⟨-((ℓ : ℤ) - (ℓ' : ℤ)), by linarith⟩
      have hle_a : d ≤ a.natAbs := Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp hdvd_a)
      omega
    have hge1 : (1 : ℝ) ≤ |((a + (d : ℤ) * ((ℓ : ℤ) - (ℓ' : ℤ)) : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hne
    have heq : ((a : ℝ) / (d : ℝ)) + (ℓ : ℝ) - (ℓ' : ℝ) =
        ((a + (d : ℤ) * ((ℓ : ℤ) - (ℓ' : ℤ)) : ℤ) : ℝ) / (d : ℝ) := by
      push_cast; field_simp [hd_pos.ne']; ring
    rw [heq, abs_div, abs_of_pos hd_pos]
    exact div_le_div_of_nonneg_right hge1 hd_pos.le
  have hθ_lt1 : |(a : ℝ) / (d : ℝ)| < 1 := by
    rw [abs_div, abs_of_pos hd_pos, div_lt_one hd_pos]
    have h1 : (a.natAbs : ℝ) < (d : ℝ) := by exact_mod_cast ha2
    have h2 : |(a : ℝ)| = (a.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    linarith
  set A := (Finset.range M).filter (fun ℓ' => ℓ' + 2 ≤ ℓ)
  set B := (Finset.range M).filter (fun ℓ' => ℓ + 2 ≤ ℓ')
  set C := (Finset.range M).filter (fun ℓ' => ¬ (ℓ' + 2 ≤ ℓ) ∧ ¬ (ℓ + 2 ≤ ℓ'))
  have hdisj_AB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [A, B, Finset.mem_filter] at hx1 hx2; omega
  have hdisj_ABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter] at hx1 hx2; omega
  have hunion : Finset.range M = (A ∪ B) ∪ C := by
    ext x; simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
  rw [hunion, Finset.prod_union hdisj_ABC, Finset.prod_union hdisj_AB]
  set k₁ := ℓ - 1
  have hA_eq : A = Finset.range k₁ := by
    ext x; simp only [A, k₁, Finset.mem_filter, Finset.mem_range]; omega
  have hPA : (k₁.factorial : ℝ) ≤ ∏ ℓ' ∈ A, |((a : ℝ) / (d : ℝ)) + (ℓ : ℝ) - (ℓ' : ℝ)| := by
    rw [hA_eq]
    have hfac_A : (k₁.factorial : ℝ) = ∏ ℓ' ∈ Finset.range k₁, ((k₁ - ℓ' : ℕ) : ℝ) := by
      have hbij : ∏ ℓ' ∈ Finset.range k₁, ((k₁ - ℓ' : ℕ) : ℝ) =
          ∏ j ∈ Finset.range k₁, ((j + 1 : ℕ) : ℝ) := by
        refine Finset.prod_bij (fun ℓ' _ => k₁ - 1 - ℓ') ?_ ?_ ?_ ?_
        · intro ℓ' h; simp only [Finset.mem_range] at h ⊢; omega
        · intro x hx y hy hxy; simp only [Finset.mem_range] at hx hy; omega
        · intro j hj; simp only [Finset.mem_range] at hj
          exact ⟨k₁ - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro ℓ' h; simp only [Finset.mem_range] at h
          congr 1; omega
      rw [hbij, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
    rw [hfac_A]
    gcongr with ℓ' hℓ'
    rw [Finset.mem_range] at hℓ'
    have hθ_gt : -(1 : ℝ) < (a : ℝ) / (d : ℝ) := (abs_lt.mp hθ_lt1).1
    have hsub : ((k₁ - ℓ' : ℕ) : ℝ) = (ℓ : ℝ) - (ℓ' : ℝ) - 1 := by
      have hk1 : (k₁ : ℝ) = (ℓ : ℝ) - 1 := by
        have : 1 ≤ ℓ := by omega
        rw [Nat.cast_sub this]; simp
      rw [Nat.cast_sub (by omega), hk1]; ring
    rw [hsub]
    calc (ℓ : ℝ) - (ℓ' : ℝ) - 1 ≤ (a : ℝ) / (d : ℝ) + (ℓ : ℝ) - (ℓ' : ℝ) := by linarith
      _ ≤ |(a : ℝ) / (d : ℝ) + (ℓ : ℝ) - (ℓ' : ℝ)| := le_abs_self _
  set k₂ := M - (ℓ + 2)
  have hPB : (k₂.factorial : ℝ) ≤ ∏ ℓ' ∈ B, |((a : ℝ) / (d : ℝ)) + (ℓ : ℝ) - (ℓ' : ℝ)| := by
    have hbij : ∏ ℓ' ∈ B, |((a : ℝ) / (d : ℝ)) + (ℓ : ℝ) - (ℓ' : ℝ)| =
        ∏ j ∈ Finset.range k₂, |((a : ℝ) / (d : ℝ)) + (ℓ : ℝ) - ((ℓ + 2 + j : ℕ) : ℝ)| := by
      refine Finset.prod_bij (fun ℓ' _ => ℓ' - (ℓ + 2)) ?_ ?_ ?_ ?_
      · intro ℓ' h; simp only [B, k₂, Finset.mem_filter, Finset.mem_range] at h ⊢; omega
      · intro x hx y hy hxy; simp only [B, Finset.mem_filter, Finset.mem_range] at hx hy; omega
      · intro j hj; simp only [k₂, Finset.mem_range] at hj
        exact ⟨ℓ + 2 + j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
      · intro ℓ' h; simp only [B, Finset.mem_filter, Finset.mem_range] at h
        congr 3; omega
    rw [hbij]
    have hfac_B : (k₂.factorial : ℝ) = ∏ j ∈ Finset.range k₂, ((j + 1 : ℕ) : ℝ) := by
      rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
    rw [hfac_B]
    gcongr with j _
    have hθ_lt : (a : ℝ) / (d : ℝ) < 1 := (abs_lt.mp hθ_lt1).2
    push_cast
    calc (j : ℝ) + 1 ≤ -((a : ℝ) / (d : ℝ) + (ℓ : ℝ) - ((ℓ : ℝ) + 2 + (j : ℝ))) := by linarith
      _ ≤ |(a : ℝ) / (d : ℝ) + (ℓ : ℝ) - ((ℓ : ℝ) + 2 + (j : ℝ))| := neg_le_abs _
  have hC_card : C.card ≤ 3 := by
    have hsub : C ⊆ ({ℓ - 1, ℓ, ℓ + 1} : Finset ℕ) := by
      intro x hx
      simp only [C, Finset.mem_filter, Finset.mem_range] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    calc C.card ≤ ({ℓ - 1, ℓ, ℓ + 1} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 3 := by
        refine le_trans (Finset.card_insert_le _ _) ?_
        refine le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) ?_
        simp
  have hPC : (1 : ℝ) / (d : ℝ) ^ 3 ≤ ∏ ℓ' ∈ C, |((a : ℝ) / (d : ℝ)) + (ℓ : ℝ) - (ℓ' : ℝ)| := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have h1 : ((1 : ℝ) / (d : ℝ)) ^ 3 ≤ ((1 : ℝ) / (d : ℝ)) ^ C.card := by
      simp only [one_div, inv_pow]
      exact inv_anti₀ (pow_pos hd_pos _) (pow_le_pow_right₀ hd1 hC_card)
    have h2 : ((1 : ℝ) / (d : ℝ)) ^ C.card ≤
        ∏ ℓ' ∈ C, |((a : ℝ) / (d : ℝ)) + (ℓ : ℝ) - (ℓ' : ℝ)| := by
      rw [← Finset.prod_const]
      gcongr with ℓ' _
      exact hfac_ge ℓ'
    simpa [one_div, inv_pow] using le_trans h1 h2
  have hk_lo : N - 3 ≤ k₁ + k₂ := by omega
  have hk_hi : k₁ + k₂ ≤ N := by omega
  have hcomb : ((N - 3).factorial : ℝ) / (2 : ℝ) ^ N ≤ (k₁.factorial : ℝ) * (k₂.factorial : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hnat : (N - 3).factorial ≤ k₁.factorial * k₂.factorial * 2 ^ N := by
      have h1 : (N - 3).factorial ≤ (k₁ + k₂).factorial := Nat.factorial_le hk_lo
      have h2 : (k₁ + k₂).factorial = Nat.choose (k₁ + k₂) k₁ * (k₁.factorial * k₂.factorial) := by
        have h := Nat.choose_mul_factorial_mul_factorial (show k₁ ≤ k₁ + k₂ by omega)
        have : k₁ + k₂ - k₁ = k₂ := by omega
        rw [this] at h
        linarith
      have h3 : Nat.choose (k₁ + k₂) k₁ ≤ 2 ^ (k₁ + k₂) :=
        le_trans (Finset.single_le_sum (f := Nat.choose (k₁ + k₂)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))) (Nat.sum_range_choose (k₁ + k₂)).le
      have h4 : 2 ^ (k₁ + k₂) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hk_hi
      calc (N - 3).factorial ≤ (k₁ + k₂).factorial := h1
        _ = Nat.choose (k₁ + k₂) k₁ * (k₁.factorial * k₂.factorial) := h2
        _ ≤ 2 ^ N * (k₁.factorial * k₂.factorial) := Nat.mul_le_mul_right _ (le_trans h3 h4)
        _ = k₁.factorial * k₂.factorial * 2 ^ N := mul_comm _ _
    exact_mod_cast hnat
  have hmul : (((N - 3).factorial : ℝ) / (2 : ℝ) ^ N) * ((1 : ℝ) / (d : ℝ) ^ 3) ≤
      (∏ ℓ' ∈ A, |((a : ℝ) / (d : ℝ)) + (ℓ : ℝ) - (ℓ' : ℝ)|) *
      (∏ ℓ' ∈ B, |((a : ℝ) / (d : ℝ)) + (ℓ : ℝ) - (ℓ' : ℝ)|) *
      (∏ ℓ' ∈ C, |((a : ℝ) / (d : ℝ)) + (ℓ : ℝ) - (ℓ' : ℝ)|) := by
    exact mul_le_mul (le_trans hcomb (mul_le_mul hPA hPB (by positivity) (by positivity)))
      hPC (by positivity) (by positivity)
  calc ((N - 3).factorial : ℝ) / ((d : ℝ) ^ 3 * (2 : ℝ) ^ N)
      = (((N - 3).factorial : ℝ) / (2 : ℝ) ^ N) * ((1 : ℝ) / (d : ℝ) ^ 3) := by ring
    _ ≤ _ := hmul

private lemma nat_le_two_pow (k : ℕ) : k ≤ 2 ^ k := Nat.lt_two_pow_self.le

private lemma nat_succ_le_two_pow {N : ℕ} (hN : 1 ≤ N) : N + 1 ≤ 2 ^ N := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have h1 := ih (by omega)
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega

private lemma factorial_div_sub_three_le (N : ℕ) :
    (N + 1).factorial ≤ (N + 1) ^ 4 * (N - 3).factorial := by
  by_cases hN : N < 3
  · interval_cases N <;> norm_num [Nat.factorial]
  · have h1 : N + 1 = (N - 3) + 4 := by omega
    rw [h1]
    set k := N - 3
    simp only [Nat.factorial_succ]
    have h4 : (k + 4) * ((k + 3) * ((k + 2) * (k + 1))) ≤ (k + 4) ^ 4 := by
      have ha : k + 3 ≤ k + 4 := by omega
      have hb : k + 2 ≤ k + 4 := by omega
      have hc : k + 1 ≤ k + 4 := by omega
      calc (k + 4) * ((k + 3) * ((k + 2) * (k + 1)))
          ≤ (k + 4) * ((k + 4) * ((k + 4) * (k + 4))) := by gcongr
        _ = (k + 4) ^ 4 := by ring
    calc (k + 4) * ((k + 3) * ((k + 2) * ((k + 1) * k.factorial)))
        = (k + 4) * ((k + 3) * ((k + 2) * (k + 1))) * k.factorial := by ring
      _ ≤ (k + 4) ^ 4 * k.factorial := Nat.mul_le_mul_right _ h4

/-- Stronger Proposition 3.3 coefficient bound:
`|D_N c_{h,r,ℓ}| ≤ 4^N * (32 * d^3 * 256^d)^(n*N)` (which implies (3.6) with 64). -/
theorem padeClearedCoeff_abs_le_tight {d n h N r ℓ : ℕ}
    (hd : 2 ≤ d) (hnd : n < d) (hN : 1 ≤ N) (hr : r ≤ n) (hℓ : ℓ < padeRho h r N) :
    |(padeClearedCoeff d n h N r ℓ : ℝ)| ≤
      (4 : ℝ) ^ N * (32 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N) := by
  have hcast : (padeClearedCoeff d n h N r ℓ : ℝ) =
      (padeDenom d n N : ℝ) * (padeCoeff d n h N r ℓ : ℝ) := by
    have hq := padeClearedCoeff_cast hd hnd hN hr hℓ
    have hr' := congrArg (Rat.cast : ℚ → ℝ) hq
    simpa using hr'
  rw [hcast]
  have hℓN : ℓ ≤ N := by unfold padeRho at hℓ; split_ifs at hℓ <;> omega
  have hfac_eq := congrArg (Rat.cast : ℚ → ℝ) (padeCoeff_factorization hd hr hℓ)
  push_cast at hfac_eq
  rw [hfac_eq]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hsr_bound :
      (N.factorial : ℝ) / ((ℓ.factorial : ℝ) * ((padeRho h r N - 1 - ℓ).factorial : ℝ)) ≤
        (4 : ℝ) ^ N := by
    rw [div_le_iff₀ (by positivity)]
    have hnat : N.factorial ≤ 4 ^ N * (ℓ.factorial * (padeRho h r N - 1 - ℓ).factorial) := by
      have hρ_lo : N - 1 ≤ padeRho h r N - 1 := by unfold padeRho; split_ifs <;> omega
      have hρ_hi : padeRho h r N - 1 ≤ N := by unfold padeRho; split_ifs <;> omega
      have hN_le : N.factorial ≤ N * (padeRho h r N - 1).factorial := by
        have h1 : N.factorial = N * (N - 1).factorial := by
          cases N with
          | zero => omega
          | succ k => simp [Nat.factorial_succ]
        rw [h1]
        exact Nat.mul_le_mul_left N (Nat.factorial_le hρ_lo)
      have hchoose_eq : (padeRho h r N - 1).factorial =
          Nat.choose (padeRho h r N - 1) ℓ * (ℓ.factorial * (padeRho h r N - 1 - ℓ).factorial) := by
        have h := Nat.choose_mul_factorial_mul_factorial (show ℓ ≤ padeRho h r N - 1 by omega)
        linarith
      have hchoose_le : Nat.choose (padeRho h r N - 1) ℓ ≤ 2 ^ N := by
        have h1 : Nat.choose (padeRho h r N - 1) ℓ ≤ 2 ^ (padeRho h r N - 1) :=
          le_trans (Finset.single_le_sum (f := Nat.choose (padeRho h r N - 1))
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega)))
            (Nat.sum_range_choose _).le
        exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) hρ_hi)
      have hN2 : N * 2 ^ N ≤ 4 ^ N := by
        calc N * 2 ^ N ≤ 2 ^ N * 2 ^ N := Nat.mul_le_mul_right _ (nat_le_two_pow N)
          _ = 4 ^ N := by rw [← mul_pow]; norm_num
      calc N.factorial ≤ N * (padeRho h r N - 1).factorial := hN_le
        _ = N * Nat.choose (padeRho h r N - 1) ℓ * (ℓ.factorial * (padeRho h r N - 1 - ℓ).factorial) := by
            rw [hchoose_eq]; ring
        _ ≤ N * 2 ^ N * (ℓ.factorial * (padeRho h r N - 1 - ℓ).factorial) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left N hchoose_le)
        _ ≤ 4 ^ N * (ℓ.factorial * (padeRho h r N - 1 - ℓ).factorial) :=
            Nat.mul_le_mul_right _ hN2
    exact_mod_cast hnat
  have hsne_bound : ∀ s ∈ (Finset.range (n + 1)).erase r,
      (((N + 1).factorial * (Finset.Icc 1 (d * (N + 1))).lcm id : ℕ) : ℝ) *
      |(d : ℝ) ^ (padeRho h s N) /
        ∏ ℓ' ∈ Finset.range (padeRho h s N),
          ((r : ℝ) - (s : ℝ) + (d : ℝ) * ((ℓ : ℝ) - (ℓ' : ℝ)))| ≤
        (32 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ N := by
    intro s hs
    simp only [Finset.mem_erase, Finset.mem_range] at hs
    have ha1 : 1 ≤ ((r : ℤ) - (s : ℤ)).natAbs := by omega
    have ha2 : ((r : ℤ) - (s : ℤ)).natAbs < d := by omega
    have hM_lo : N ≤ padeRho h s N := by unfold padeRho; split_ifs <;> omega
    have hM_hi : padeRho h s N ≤ N + 1 := by unfold padeRho; split_ifs <;> omega
    have hprod_eq :
        |(d : ℝ) ^ (padeRho h s N) /
          ∏ ℓ' ∈ Finset.range (padeRho h s N),
            ((r : ℝ) - (s : ℝ) + (d : ℝ) * ((ℓ : ℝ) - (ℓ' : ℝ)))| =
        (∏ ℓ' ∈ Finset.range (padeRho h s N),
          |(((r : ℝ) - (s : ℝ)) / (d : ℝ)) + (ℓ : ℝ) - (ℓ' : ℝ)|)⁻¹ := by
      rw [abs_div, abs_of_pos (pow_pos hd_pos _), Finset.abs_prod]
      have hterm : ∀ ℓ' : ℕ,
          |((r : ℝ) - (s : ℝ) + (d : ℝ) * ((ℓ : ℝ) - (ℓ' : ℝ)))| =
          (d : ℝ) * |(((r : ℝ) - (s : ℝ)) / (d : ℝ)) + (ℓ : ℝ) - (ℓ' : ℝ)| := by
        intro ℓ'
        rw [← abs_of_pos hd_pos, ← abs_mul, abs_of_pos hd_pos]
        congr 1
        field_simp [hd_pos.ne']
        ring
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rw [div_mul_eq_div_div, div_self (pow_pos hd_pos _).ne', one_div]
    rw [hprod_eq]
    have hPi := arith_prog_abs_prod_ge hd hN hM_lo hM_hi hℓN ((r : ℤ) - (s : ℤ)) ha1 ha2
    push_cast at hPi
    have hPi_pos : 0 < ∏ ℓ' ∈ Finset.range (padeRho h s N),
        |(((r : ℝ) - (s : ℝ)) / (d : ℝ)) + (ℓ : ℝ) - (ℓ' : ℝ)| :=
      lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (mul_pos (pow_pos hd_pos 3) (pow_pos (by norm_num : (0 : ℝ) < 2) N))) hPi
    have hinv_le :
        (∏ ℓ' ∈ Finset.range (padeRho h s N),
          |(((r : ℝ) - (s : ℝ)) / (d : ℝ)) + (ℓ : ℝ) - (ℓ' : ℝ)|)⁻¹ ≤
        (d : ℝ) ^ 3 * (2 : ℝ) ^ N / ((N - 3).factorial : ℝ) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hPi_pos (by positivity)]
      have h1 := mul_le_mul_of_nonneg_right hPi (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 3 * (2 : ℝ) ^ N)
      have h2 : ((N - 3).factorial : ℝ) / ((d : ℝ) ^ 3 * (2 : ℝ) ^ N) * ((d : ℝ) ^ 3 * (2 : ℝ) ^ N) =
          ((N - 3).factorial : ℝ) := div_mul_cancel₀ _ (by positivity)
      linarith
    have hlcm_le : (((Finset.Icc 1 (d * (N + 1))).lcm id : ℕ) : ℝ) ≤ (16 : ℝ) ^ (d * (N + 1)) := by
      have h := lcm_range_le_sixteen_pow (d * (N + 1)) (by nlinarith)
      exact_mod_cast h
    have hfac_le : ((N + 1).factorial : ℝ) / ((N - 3).factorial : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 4 := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast factorial_div_sub_three_le N
    have hN1_pow4 : ((N + 1 : ℕ) : ℝ) ^ 4 ≤ (16 : ℝ) ^ N := by
      have hnat : (N + 1) ^ 4 ≤ 16 ^ N := by
        calc (N + 1) ^ 4 ≤ (2 ^ N) ^ 4 := Nat.pow_le_pow_left (nat_succ_le_two_pow hN) 4
          _ = (2 ^ 4) ^ N := by rw [← pow_mul, mul_comm, pow_mul]
          _ = 16 ^ N := by norm_num
      exact_mod_cast hnat
    have hd3_le : (d : ℝ) ^ 3 ≤ ((d : ℝ) ^ 3) ^ N := by
      have hd3_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
        exact one_le_pow₀ this
      calc (d : ℝ) ^ 3 = ((d : ℝ) ^ 3) ^ 1 := (pow_one _).symm
        _ ≤ ((d : ℝ) ^ 3) ^ N := pow_le_pow_right₀ hd3_ge1 hN
    have h16_le : (16 : ℝ) ^ (d * (N + 1)) ≤ ((256 : ℝ) ^ d) ^ N := by
      have hnat : 16 ^ (d * (N + 1)) ≤ (256 ^ d) ^ N := by
        have hexp : d * (N + 1) ≤ 2 * (d * N) := by nlinarith
        calc 16 ^ (d * (N + 1)) ≤ 16 ^ (2 * (d * N)) := Nat.pow_le_pow_right (by norm_num) hexp
          _ = (16 ^ 2) ^ (d * N) := by rw [pow_mul]
          _ = (256 ^ d) ^ N := by norm_num [pow_mul]
      exact_mod_cast hnat
    calc (((N + 1).factorial * (Finset.Icc 1 (d * (N + 1))).lcm id : ℕ) : ℝ) *
          (∏ ℓ' ∈ Finset.range (padeRho h s N),
            |(((r : ℝ) - (s : ℝ)) / (d : ℝ)) + (ℓ : ℝ) - (ℓ' : ℝ)|)⁻¹
        ≤ (((N + 1).factorial * (Finset.Icc 1 (d * (N + 1))).lcm id : ℕ) : ℝ) *
            ((d : ℝ) ^ 3 * (2 : ℝ) ^ N / ((N - 3).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = (((N + 1).factorial : ℝ) / ((N - 3).factorial : ℝ)) *
            (((Finset.Icc 1 (d * (N + 1))).lcm id : ℕ) : ℝ) * ((d : ℝ) ^ 3 * (2 : ℝ) ^ N) := by
          push_cast; ring
      _ ≤ ((N + 1 : ℕ) : ℝ) ^ 4 * (16 : ℝ) ^ (d * (N + 1)) * (((d : ℝ) ^ 3) ^ N * (2 : ℝ) ^ N) := by
          gcongr
      _ ≤ (16 : ℝ) ^ N * ((256 : ℝ) ^ d) ^ N * (((d : ℝ) ^ 3) ^ N * (2 : ℝ) ^ N) := by
          gcongr
      _ = (32 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ N := by
          rw [mul_pow, mul_pow]
          have h32 : (32 : ℝ) ^ N = (16 : ℝ) ^ N * (2 : ℝ) ^ N := by rw [← mul_pow]; norm_num
          rw [h32]
          ring
  have hcard_erase : ((Finset.range (n + 1)).erase r).card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
    omega
  rw [abs_mul, abs_of_pos (Nat.cast_pos.mpr (padeDenom_pos d n N)), abs_mul, abs_div,
      abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (ℓ.factorial : ℝ) * ((padeRho h r N - 1 - ℓ).factorial : ℝ)),
      Finset.abs_prod]
  have hrewrite :
      (padeDenom d n N : ℝ) *
        ((1 / ((ℓ.factorial : ℝ) * ((padeRho h r N - 1 - ℓ).factorial : ℝ))) *
          ∏ s ∈ (Finset.range (n + 1)).erase r,
            |(d : ℝ) ^ (padeRho h s N) /
              ∏ ℓ' ∈ Finset.range (padeRho h s N),
                ((r : ℝ) - (s : ℝ) + (d : ℝ) * ((ℓ : ℝ) - (ℓ' : ℝ)))|) =
      ((N.factorial : ℝ) / ((ℓ.factorial : ℝ) * ((padeRho h r N - 1 - ℓ).factorial : ℝ))) *
      ∏ s ∈ (Finset.range (n + 1)).erase r,
        ((((N + 1).factorial * (Finset.Icc 1 (d * (N + 1))).lcm id : ℕ) : ℝ) *
          |(d : ℝ) ^ (padeRho h s N) /
            ∏ ℓ' ∈ Finset.range (padeRho h s N),
              ((r : ℝ) - (s : ℝ) + (d : ℝ) * ((ℓ : ℝ) - (ℓ' : ℝ)))|) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_erase]
    unfold padeDenom
    push_cast
    rw [mul_pow]
    ring
  rw [hrewrite]
  have hprod_le :
      ∏ s ∈ (Finset.range (n + 1)).erase r,
        ((((N + 1).factorial * (Finset.Icc 1 (d * (N + 1))).lcm id : ℕ) : ℝ) *
          |(d : ℝ) ^ (padeRho h s N) /
            ∏ ℓ' ∈ Finset.range (padeRho h s N),
              ((r : ℝ) - (s : ℝ) + (d : ℝ) * ((ℓ : ℝ) - (ℓ' : ℝ)))|) ≤
      ((32 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ N) ^ n := by
    have hle : ∏ s ∈ (Finset.range (n + 1)).erase r,
        ((((N + 1).factorial * (Finset.Icc 1 (d * (N + 1))).lcm id : ℕ) : ℝ) *
          |(d : ℝ) ^ (padeRho h s N) /
            ∏ ℓ' ∈ Finset.range (padeRho h s N),
              ((r : ℝ) - (s : ℝ) + (d : ℝ) * ((ℓ : ℝ) - (ℓ' : ℝ)))|) ≤
        ∏ _s ∈ (Finset.range (n + 1)).erase r, (32 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ N := by
      gcongr with s hs
      exact hsne_bound s hs
    simpa [Finset.prod_const, hcard_erase] using hle
  rw [← pow_mul, mul_comm N n] at hprod_le
  exact mul_le_mul hsr_bound hprod_le (by positivity) (by positivity)

/-- Proposition 3.3 coefficient bound (3.6):
`|D_N c_{h,r,ℓ}| ≤ 4^N * (64 * d^3 * 256^d)^(n*N)`. -/
theorem padeClearedCoeff_abs_le {d n h N r ℓ : ℕ}
    (hd : 2 ≤ d) (hnd : n < d) (hN : 1 ≤ N) (hr : r ≤ n) (hℓ : ℓ < padeRho h r N) :
    |(padeClearedCoeff d n h N r ℓ : ℝ)| ≤
      (4 : ℝ) ^ N * (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N) := by
  refine le_trans (padeClearedCoeff_abs_le_tight hd hnd hN hr hℓ) ?_
  gcongr
  norm_num

/-- Constant `C(n, d) := 16 * (64 * d^3 * 256^d)^n` from Theorem 1.4(i), eq. (1.1). -/
def padeC (n d : ℕ) : ℝ :=
  16 * (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ n

lemma padeC_gt_two {n d : ℕ} (hd : 2 ≤ d) (_hn : 1 ≤ n) : 2 < padeC n d := by
  unfold padeC
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have h1 : (1 : ℝ) ≤ 64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d := by
    have : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
    have : (1 : ℝ) ≤ (256 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    nlinarith
  have h2 : (1 : ℝ) ≤ (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ n := one_le_pow₀ h1
  linarith

/-- Integer coefficients `Q_{h,r} := m^N * D_N * P_{h,r}(1 + 1/m) ∈ ℤ` from (3.5). -/
def padeQArch (d n h N r m : ℕ) : ℤ :=
  ∑ ℓ ∈ Finset.range (padeRho h r N),
    padeClearedCoeff d n h N r ℓ * (m : ℤ) ^ (N - ℓ) * ((m : ℤ) + 1) ^ ℓ

/-- Archimedean linear form `R_h := ∑_{r=0}^n Q_{h,r} * η^r` at `η = (1 + 1/m)^(1/d)`. -/
noncomputable def padeRArch (d n h N m : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (n + 1),
    (padeQArch d n h N r m : ℝ) * ((1 + (1 : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / (d : ℝ))) ^ r

lemma padeQArch_cast_eq {d n h N r m : ℕ}
    (hd : 2 ≤ d) (hnd : n < d) (hN : 1 ≤ N) (hr : r ≤ n) (hm : 1 ≤ m) :
    (padeQArch d n h N r m : ℚ) =
      (m : ℚ) ^ N * (padeDenom d n N : ℚ) *
        ((padePoly d n h N r).comp (1 - Polynomial.X)).eval (-(1 : ℚ) / (m : ℚ)) := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold padeQArch padePoly
  rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_finsetSum]
  have harg : (1 : ℚ) - -(1 : ℚ) / (m : ℚ) = ((m : ℚ) + 1) / (m : ℚ) := by
    field_simp [hm0]; ring
  rw [harg, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  rw [Finset.mem_range] at hℓ
  have hℓN : ℓ ≤ N := by unfold padeRho at hℓ; split_ifs at hℓ <;> omega
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_natCast, Int.cast_one]
  rw [padeClearedCoeff_cast hd hnd hN hr hℓ, div_pow]
  have hmpow : (m : ℚ) ^ (N - ℓ) = (m : ℚ) ^ N / (m : ℚ) ^ ℓ := by
    rw [eq_div_iff (pow_ne_zero ℓ hm0), ← pow_add, Nat.sub_add_cancel hℓN]
  rw [hmpow]
  ring

/-- Proposition 3.3 (nonvanishing determinant): `det(Q_{h,r})_{0 ≤ h,r ≤ n} ≠ 0`. -/
theorem padeQArch_det_ne_zero {d n N m : ℕ}
    (hd : 2 ≤ d) (hnd : n < d) (hN : 1 ≤ N) (hm : 1 ≤ m) :
    (Matrix.of fun h r : Fin (n + 1) => padeQArch d n h.val N r.val m).det ≠ 0 := by
  intro hdet0
  have hdetQ : ((Matrix.of fun h r : Fin (n + 1) => padeQArch d n h.val N r.val m).map
      (Int.castRingHom ℚ)).det = 0 := by
    have h := RingHom.map_det (Int.castRingHom ℚ)
      (Matrix.of fun h r : Fin (n + 1) => padeQArch d n h.val N r.val m)
    rw [hdet0, map_zero] at h
    exact h.symm
  set c : ℚ := (m : ℚ) ^ N * (padeDenom d n N : ℚ)
  have hc0 : c ≠ 0 := mul_ne_zero (pow_ne_zero N (Nat.cast_ne_zero.mpr (by omega)))
    (Nat.cast_ne_zero.mpr (padeDenom_pos d n N).ne')
  set ev : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom (-(1 : ℚ) / (m : ℚ))
  have hmat : (Matrix.of fun h r : Fin (n + 1) => padeQArch d n h.val N r.val m).map
      (Int.castRingHom ℚ) = c • (padeMatrix d n N).map ev := by
    ext h r
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      padeMatrix, ev, Polynomial.coe_evalRingHom, Int.coe_castRingHom]
    exact padeQArch_cast_eq hd hnd hN (Nat.lt_succ_iff.mp r.isLt) hm
  rw [hmat, Matrix.det_smul, Fintype.card_fin] at hdetQ
  have hev_det : ((padeMatrix d n N).map ev).det =
      ((padeMatrix d n N).det).eval (-(1 : ℚ) / (m : ℚ)) :=
    (RingHom.map_det ev (padeMatrix d n N)).symm
  rw [hev_det] at hdetQ
  have hne : ((padeMatrix d n N).det).eval (-(1 : ℚ) / (m : ℚ)) ≠ 0 :=
    padeDet_eval_ne_zero hnd hN (by
      have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact div_ne_zero (by norm_num) hm0)
  exact mul_ne_zero (pow_ne_zero _ hc0) hne hdetQ

/-- Proposition 3.3 (first bound in (3.7)): `|Q_{h,r}| ≤ (C(n, d) * m)^N`. -/
theorem padeQArch_abs_le {d n h N r m : ℕ}
    (hd : 2 ≤ d) (hnd : n < d) (hN : 1 ≤ N) (hr : r ≤ n) (hm : 1 ≤ m) :
    |(padeQArch d n h N r m : ℝ)| ≤ (padeC n d * (m : ℝ)) ^ N := by
  unfold padeQArch
  rw [Int.cast_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hterm : ∀ ℓ ∈ Finset.range (padeRho h r N),
      |((padeClearedCoeff d n h N r ℓ * (m : ℤ) ^ (N - ℓ) * ((m : ℤ) + 1) ^ ℓ : ℤ) : ℝ)| ≤
        (4 : ℝ) ^ N * (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N) * (2 * (m : ℝ)) ^ N := by
    intro ℓ hℓ
    rw [Finset.mem_range] at hℓ
    have hℓN : ℓ ≤ N := by unfold padeRho at hℓ; split_ifs at hℓ <;> omega
    push_cast
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (N - ℓ)),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ ℓ)]
    have hm_le : (m : ℝ) ^ (N - ℓ) * ((m : ℝ) + 1) ^ ℓ ≤ (2 * (m : ℝ)) ^ N := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      calc (m : ℝ) ^ (N - ℓ) * ((m : ℝ) + 1) ^ ℓ
          ≤ (2 * (m : ℝ)) ^ (N - ℓ) * (2 * (m : ℝ)) ^ ℓ := by
            gcongr <;> linarith
        _ = (2 * (m : ℝ)) ^ (N - ℓ + ℓ) := (pow_add _ _ _).symm
        _ = (2 * (m : ℝ)) ^ N := by rw [Nat.sub_add_cancel hℓN]
    have hc := padeClearedCoeff_abs_le hd hnd hN hr hℓ
    rw [mul_assoc]
    exact mul_le_mul hc hm_le (by positivity) (by positivity)
  have hsum_le :
      ∑ ℓ ∈ Finset.range (padeRho h r N),
        |((padeClearedCoeff d n h N r ℓ * (m : ℤ) ^ (N - ℓ) * ((m : ℤ) + 1) ^ ℓ : ℤ) : ℝ)| ≤
      (padeRho h r N : ℝ) *
        ((4 : ℝ) ^ N * (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N) * (2 * (m : ℝ)) ^ N) := by
    calc _ ≤ ∑ _ℓ ∈ Finset.range (padeRho h r N),
          ((4 : ℝ) ^ N * (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N) * (2 * (m : ℝ)) ^ N) :=
        Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hρ_le : (padeRho h r N : ℝ) ≤ (2 : ℝ) ^ N := by
    have h1 : padeRho h r N ≤ N + 1 := by unfold padeRho; split_ifs <;> omega
    exact_mod_cast le_trans h1 (nat_succ_le_two_pow hN)
  calc _ ≤ (padeRho h r N : ℝ) *
        ((4 : ℝ) ^ N * (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N) * (2 * (m : ℝ)) ^ N) := hsum_le
    _ ≤ (2 : ℝ) ^ N *
        ((4 : ℝ) ^ N * (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N) * (2 * (m : ℝ)) ^ N) := by
        gcongr
    _ = (padeC n d * (m : ℝ)) ^ N := by
        unfold padeC
        have h16 : (16 : ℝ) ^ N = (2 : ℝ) ^ N * (4 : ℝ) ^ N * (2 : ℝ) ^ N := by
          rw [← mul_pow, ← mul_pow]; norm_num
        calc (2 : ℝ) ^ N * ((4 : ℝ) ^ N * (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N) * (2 * (m : ℝ)) ^ N)
            = ((2 : ℝ) ^ N * (4 : ℝ) ^ N * (2 : ℝ) ^ N) * ((64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ n) ^ N * (m : ℝ) ^ N := by
              rw [mul_pow, ← pow_mul]; ring
          _ = (16 : ℝ) ^ N * ((64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ n) ^ N * (m : ℝ) ^ N := by rw [← h16]
          _ = (16 * (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ n * (m : ℝ)) ^ N := by
              rw [mul_pow, mul_pow]; ring

/-- Elementary binomial coefficient bound: for `L ≤ x < L + 1` and `ν ≥ L + 1`, `|C(x, ν)| ≤ 1`. -/
lemma abs_ring_choose_le_one {x : ℝ} {L ν : ℕ}
    (hx0 : (L : ℝ) ≤ x) (hx1 : x < (L : ℝ) + 1) (hν : L + 1 ≤ ν) :
    |Ring.choose x ν| ≤ 1 := by
  have hprod : Ring.choose x ν = ∏ j ∈ Finset.range ν, (x - (j : ℝ)) / ((j + 1 : ℕ) : ℝ) := by
    rw [Ring.choose_eq_smul, smul_eq_mul]
    have hdp : (descPochhammer ℤ ν).smeval x = ∏ j ∈ Finset.range ν, (x - (j : ℝ)) := by
      clear hν
      induction ν with
      | zero => simp
      | succ k ih =>
        rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ]
        simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
    rw [hdp, Finset.prod_div_distrib, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial,
        div_eq_inv_mul]
  rw [hprod, Finset.abs_prod]
  have hsplit : Finset.range ν = Finset.range (L + 1) ∪ Finset.Ico (L + 1) ν := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (L + 1)) (Finset.Ico (L + 1) ν) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.prod_union hdisj]
  have hP1 : ∏ j ∈ Finset.range (L + 1), |(x - (j : ℝ)) / ((j + 1 : ℕ) : ℝ)| ≤ 1 := by
    have hnum : ∏ j ∈ Finset.range (L + 1), |x - (j : ℝ)| ≤ ((L + 1).factorial : ℝ) := by
      have hfac : ((L + 1).factorial : ℝ) =
          ∏ j ∈ Finset.range (L + 1), ((L + 1 - j : ℕ) : ℝ) := by
        have hbij : ∏ j ∈ Finset.range (L + 1), ((L + 1 - j : ℕ) : ℝ) =
            ∏ k ∈ Finset.range (L + 1), ((k + 1 : ℕ) : ℝ) := by
          refine Finset.prod_bij (fun j _ => L - j) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
          · intro a ha b hb hab; simp only [Finset.mem_range] at ha hb; omega
          · intro k hk; simp only [Finset.mem_range] at hk
            exact ⟨L - k, Finset.mem_range.mpr (by omega), by omega⟩
          · intro j hj; simp only [Finset.mem_range] at hj
            congr 1; omega
        rw [hbij, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
      rw [hfac]
      gcongr with j hj
      rw [Finset.mem_range] at hj
      have hge0 : (0 : ℝ) ≤ x - (j : ℝ) := by
        have : (j : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : j ≤ L)
        linarith
      rw [abs_of_nonneg hge0, Nat.cast_sub (by omega)]
      push_cast
      linarith
    have hden : ∏ j ∈ Finset.range (L + 1), |((j + 1 : ℕ) : ℝ)| = ((L + 1).factorial : ℝ) := by
      have : ∀ j : ℕ, |((j + 1 : ℕ) : ℝ)| = ((j + 1 : ℕ) : ℝ) := fun j => abs_of_pos (by positivity)
      simp_rw [this, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
    simp_rw [abs_div, Finset.prod_div_distrib, hden]
    exact (div_le_one (by positivity)).mpr hnum
  have hP2 : ∏ j ∈ Finset.Ico (L + 1) ν, |(x - (j : ℝ)) / ((j + 1 : ℕ) : ℝ)| ≤ 1 := by
    have hle1 : ∏ j ∈ Finset.Ico (L + 1) ν, |(x - (j : ℝ)) / ((j + 1 : ℕ) : ℝ)| ≤
        ∏ _j ∈ Finset.Ico (L + 1) ν, (1 : ℝ) := by
      gcongr with j hj
      rw [Finset.mem_Ico] at hj
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((j + 1 : ℕ) : ℝ)),
          div_le_one (by positivity)]
      have hj_ge : (L : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj.1
      have hneg : x - (j : ℝ) ≤ 0 := by linarith
      rw [abs_of_nonpos hneg]
      push_cast
      linarith
    simpa using hle1
  have hP1_nn : 0 ≤ ∏ j ∈ Finset.range (L + 1), |(x - (j : ℝ)) / ((j + 1 : ℕ) : ℝ)| :=
    Finset.prod_nonneg fun _ _ => abs_nonneg _
  have hP2_nn : 0 ≤ ∏ j ∈ Finset.Ico (L + 1) ν, |(x - (j : ℝ)) / ((j + 1 : ℕ) : ℝ)| :=
    Finset.prod_nonneg fun _ _ => abs_nonneg _
  nlinarith

/-- Real binomial series expansion `(1 + x)^a = ∑' ν, Ring.choose a ν * x^ν` for `|x| < 1`. -/
lemma hasSum_one_add_rpow (a : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun ν => Ring.choose a ν * x ^ ν) ((1 + x) ^ a) := by
  have hball : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, ENNReal.ofReal_lt_one]
    exact hx
  have hs := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a) |>.hasSum hball
  simp only [zero_add, binomialSeries_apply, smul_eq_mul, List.prod_ofFn, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at hs
  exact hs

/-- Helper inequality: `2 * ((n + 1) * N + 1) ≤ 4^N * 2^(n * N)` for `n ≥ 1, N ≥ 1`. -/
private lemma two_mul_R_le_four_pow_mul_two_pow {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    2 * ((n + 1) * N + 1) ≤ 4 ^ N * 2 ^ (n * N) := by
  by_cases hN1 : N = 1
  · subst hN1
    have h2n : 2 ≤ 2 ^ n := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hn
      simpa using this
    have hsn : n + 1 ≤ 2 ^ n := nat_succ_le_two_pow hn
    have hpow : 4 ^ 1 * 2 ^ (n * 1) = 4 * 2 ^ n := by ring
    omega
  · have hN2 : 2 ≤ N := by omega
    have h1 : n + 1 ≤ 2 ^ n := nat_succ_le_two_pow hn
    have h2 : N ≤ 2 ^ N := nat_le_two_pow N
    have h3 : 2 ^ n * 2 ^ n ≤ 2 ^ (n * N) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have h4 : 4 * 2 ^ N ≤ 4 ^ N := by
      have : 4 ^ N = 2 ^ N * 2 ^ N := by rw [← mul_pow]; norm_num
      rw [this]
      have : 4 ≤ 2 ^ N := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN2
      exact Nat.mul_le_mul_right _ this
    have h2n : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have hprod : (n + 1) * N ≤ 2 ^ n * 2 ^ N := Nat.mul_le_mul h1 h2
    have hprod1 : 1 ≤ 2 ^ n * 2 ^ N := Nat.mul_pos (by omega) (by omega)
    have h5 : 2 * ((n + 1) * N + 1) ≤ 4 * 2 ^ N * (2 ^ n * 2 ^ n) := by
      calc 2 * ((n + 1) * N + 1)
          ≤ 2 * (2 ^ n * 2 ^ N + 2 ^ n * 2 ^ N) := by omega
        _ = 4 * 2 ^ N * 2 ^ n := by ring
        _ ≤ 4 * 2 ^ N * (2 ^ n * 2 ^ n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))
    exact le_trans h5 (Nat.mul_le_mul h4 h3)

/-- Proposition 3.3 (second bound in (3.7)): `|R_h| ≤ (C(n, d) * m^(-n))^N`. -/
theorem padeRArch_abs_le {d n h N m : ℕ}
    (hd : 2 ≤ d) (hn : 1 ≤ n) (hnd : n < d) (hh : h ≤ n) (hN : 1 ≤ N) (hm : 2 ≤ m) :
    |padeRArch d n h N m| ≤ (padeC n d * ((m : ℝ) ^ (-(n : ℤ)))) ^ N := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hx_lt1 : |(1 : ℝ) / (m : ℝ)| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one hm_pos]
    exact_mod_cast (by omega : 1 < m)
  have hterm_sum : ∀ r ∈ Finset.range (n + 1), ∀ ℓ ∈ Finset.range (padeRho h r N),
      HasSum (fun ν => (padeClearedCoeff d n h N r ℓ : ℝ) *
          Ring.choose ((padeOmega d r + (ℓ : ℚ) : ℚ) : ℝ) ν * ((1 : ℝ) / (m : ℝ)) ^ ν)
        ((padeClearedCoeff d n h N r ℓ : ℝ) *
          (1 + (1 : ℝ) / (m : ℝ)) ^ ((padeOmega d r + (ℓ : ℚ) : ℚ) : ℝ)) := by
    intro r _ ℓ _
    have hs := (hasSum_one_add_rpow ((padeOmega d r + (ℓ : ℚ) : ℚ) : ℝ) hx_lt1).mul_left
      (padeClearedCoeff d n h N r ℓ : ℝ)
    simpa [mul_assoc] using hs
  have hfull_sum :
      HasSum (fun ν =>
        ((padeDenom d n N : ℝ) * (padeTaylorCoeff d n h N ν : ℝ)) * (-(1 : ℝ) / (m : ℝ)) ^ ν)
        (∑ r ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (padeRho h r N),
          (padeClearedCoeff d n h N r ℓ : ℝ) *
            (1 + (1 : ℝ) / (m : ℝ)) ^ ((padeOmega d r + (ℓ : ℚ) : ℚ) : ℝ)) := by
    have hsum := hasSum_sum fun r hr => hasSum_sum fun ℓ hℓ => hterm_sum r hr ℓ hℓ
    refine hsum.congr_fun fun ν => ?_
    unfold padeTaylorCoeff
    push_cast
    have hsign : (-(1 : ℝ) / (m : ℝ)) ^ ν = (-1 : ℝ) ^ ν * ((1 : ℝ) / (m : ℝ)) ^ ν := by
      rw [neg_div, neg_eq_neg_one_mul, mul_pow]
    rw [hsign]
    have hneg1_sq : (-1 : ℝ) ^ ν * (-1 : ℝ) ^ ν = 1 := by
      rw [← mul_pow]; norm_num
    have hpull : (padeDenom d n N : ℝ) * ((-1 : ℝ) ^ ν *
        ∑ r ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (padeRho h r N),
          (padeCoeff d n h N r ℓ : ℝ) * ((Ring.choose (padeOmega d r + (ℓ : ℚ)) ν : ℚ) : ℝ)) *
        ((-1 : ℝ) ^ ν * ((1 : ℝ) / (m : ℝ)) ^ ν) =
        (padeDenom d n N : ℝ) *
        (∑ r ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (padeRho h r N),
          (padeCoeff d n h N r ℓ : ℝ) * ((Ring.choose (padeOmega d r + (ℓ : ℚ)) ν : ℚ) : ℝ)) *
        ((1 : ℝ) / (m : ℝ)) ^ ν := by
      calc _ = ((-1 : ℝ) ^ ν * (-1 : ℝ) ^ ν) * ((padeDenom d n N : ℝ) *
            (∑ r ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (padeRho h r N),
              (padeCoeff d n h N r ℓ : ℝ) * ((Ring.choose (padeOmega d r + (ℓ : ℚ)) ν : ℚ) : ℝ)) *
            ((1 : ℝ) / (m : ℝ)) ^ ν) := by ring
        _ = _ := by rw [hneg1_sq, one_mul]
    rw [hpull, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    rw [Finset.mem_range] at hℓ
    have hc : (padeClearedCoeff d n h N r ℓ : ℝ) =
        (padeDenom d n N : ℝ) * (padeCoeff d n h N r ℓ : ℝ) := by
      have hq := padeClearedCoeff_cast hd hnd hN (Nat.lt_succ_iff.mp hr) hℓ
      have hr' := congrArg (Rat.cast : ℚ → ℝ) hq
      simpa using hr'
    have hch : ((Ring.choose (padeOmega d r + (ℓ : ℚ)) ν : ℚ) : ℝ) =
        Ring.choose ((padeOmega d r + (ℓ : ℚ) : ℚ) : ℝ) ν :=
      Ring.map_choose (Rat.castHom ℝ) (padeOmega d r + (ℓ : ℚ)) ν
    rw [hc, hch]
    push_cast
    ring
  have hR_eq : padeRArch d n h N m = (m : ℝ) ^ N *
      ∑ r ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (padeRho h r N),
        (padeClearedCoeff d n h N r ℓ : ℝ) *
          (1 + (1 : ℝ) / (m : ℝ)) ^ ((padeOmega d r + (ℓ : ℚ) : ℚ) : ℝ) := by
    unfold padeRArch padeQArch
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Int.cast_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    rw [Finset.mem_range] at hℓ
    have hℓN : ℓ ≤ N := by unfold padeRho at hℓ; split_ifs at hℓ <;> omega
    have hbase_pos : (0 : ℝ) < 1 + (1 : ℝ) / (m : ℝ) := by positivity
    have hrpow : (1 + (1 : ℝ) / (m : ℝ)) ^ ((padeOmega d r + (ℓ : ℚ) : ℚ) : ℝ) =
        ((1 + (1 : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / (d : ℝ))) ^ r *
        (1 + (1 : ℝ) / (m : ℝ)) ^ ℓ := by
      unfold padeOmega
      push_cast
      rw [Real.rpow_add hbase_pos, Real.rpow_natCast, ← Real.rpow_mul_natCast hbase_pos.le]
      congr 2
      ring
    rw [hrpow]
    have h1m : (1 + (1 : ℝ) / (m : ℝ)) ^ ℓ = ((m : ℝ) + 1) ^ ℓ / (m : ℝ) ^ ℓ := by
      rw [← div_pow]
      congr 1
      field_simp [hm_pos.ne']
    rw [h1m]
    push_cast
    have hmpow : (m : ℝ) ^ N / (m : ℝ) ^ ℓ = (m : ℝ) ^ (N - ℓ) := by
      rw [div_eq_iff (pow_ne_zero ℓ hm_pos.ne'), ← pow_add, Nat.sub_add_cancel hℓN]
    calc (padeClearedCoeff d n h N r ℓ : ℝ) * (m : ℝ) ^ (N - ℓ) * ((m : ℝ) + 1) ^ ℓ *
            ((1 + 1 / (m : ℝ)) ^ (1 / (d : ℝ))) ^ r
        = (padeClearedCoeff d n h N r ℓ : ℝ) * ((m : ℝ) ^ N / (m : ℝ) ^ ℓ) * ((m : ℝ) + 1) ^ ℓ *
            ((1 + 1 / (m : ℝ)) ^ (1 / (d : ℝ))) ^ r := by rw [hmpow]
      _ = (m : ℝ) ^ N * ((padeClearedCoeff d n h N r ℓ : ℝ) *
            (((1 + 1 / (m : ℝ)) ^ (1 / (d : ℝ))) ^ r * (((m : ℝ) + 1) ^ ℓ / (m : ℝ) ^ ℓ))) := by
          ring
  set M_coeff : ℝ := (((n + 1) * N + 1 : ℕ) : ℝ) *
    ((4 : ℝ) ^ N * (32 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N))
  have hterm_bound : ∀ ν : ℕ,
      |((padeDenom d n N : ℝ) * (padeTaylorCoeff d n h N ν : ℝ)) * (-(1 : ℝ) / (m : ℝ)) ^ ν| ≤
        if (n + 1) * N ≤ ν then M_coeff * ((1 : ℝ) / (m : ℝ)) ^ ν else 0 := by
    intro ν
    by_cases hν : (n + 1) * N ≤ ν
    · simp only [hν, ↓reduceIte]
      have hsign : |(-(1 : ℝ) / (m : ℝ)) ^ ν| = ((1 : ℝ) / (m : ℝ)) ^ ν := by
        rw [abs_pow, neg_div, abs_neg, abs_of_pos (by positivity)]
      rw [abs_mul, hsign]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      unfold padeTaylorCoeff
      push_cast
      have hD_pos : (0 : ℝ) < (padeDenom d n N : ℝ) := Nat.cast_pos.mpr (padeDenom_pos d n N)
      rw [abs_mul, abs_of_pos hD_pos, abs_mul,
          abs_pow, abs_neg, abs_one, one_pow, one_mul,
          ← abs_of_pos hD_pos, ← abs_mul, Finset.mul_sum]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have houter : ∀ r ∈ Finset.range (n + 1),
          |(padeDenom d n N : ℝ) * ∑ ℓ ∈ Finset.range (padeRho h r N),
            (padeCoeff d n h N r ℓ : ℝ) * ((Ring.choose (padeOmega d r + (ℓ : ℚ)) ν : ℚ) : ℝ)| ≤
          (padeRho h r N : ℝ) *
            ((4 : ℝ) ^ N * (32 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N)) := by
        intro r hr
        rw [Finset.mem_range] at hr
        rw [Finset.mul_sum]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        calc ∑ ℓ ∈ Finset.range (padeRho h r N),
              |(padeDenom d n N : ℝ) * ((padeCoeff d n h N r ℓ : ℝ) *
                ((Ring.choose (padeOmega d r + (ℓ : ℚ)) ν : ℚ) : ℝ))|
            ≤ ∑ _ℓ ∈ Finset.range (padeRho h r N),
              ((4 : ℝ) ^ N * (32 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N)) := by
              refine Finset.sum_le_sum fun ℓ hℓ => ?_
              rw [Finset.mem_range] at hℓ
              have hc : (padeClearedCoeff d n h N r ℓ : ℝ) =
                  (padeDenom d n N : ℝ) * (padeCoeff d n h N r ℓ : ℝ) := by
                have hq := padeClearedCoeff_cast hd hnd hN (Nat.lt_succ_iff.mp hr) hℓ
                have hr' := congrArg (Rat.cast : ℚ → ℝ) hq
                simpa using hr'
              rw [← mul_assoc, ← hc, abs_mul]
              have hch_eq : ((Ring.choose (padeOmega d r + (ℓ : ℚ)) ν : ℚ) : ℝ) =
                  Ring.choose ((padeOmega d r + (ℓ : ℚ) : ℚ) : ℝ) ν :=
                Ring.map_choose (Rat.castHom ℝ) _ ν
              rw [hch_eq]
              have hch_le : |Ring.choose ((padeOmega d r + (ℓ : ℚ) : ℚ) : ℝ) ν| ≤ 1 := by
                refine abs_ring_choose_le_one (L := ℓ) ?_ ?_ ?_
                · unfold padeOmega; push_cast
                  have : (0 : ℝ) ≤ (r : ℝ) / (d : ℝ) := by positivity
                  linarith
                · unfold padeOmega; push_cast
                  have : (r : ℝ) / (d : ℝ) < 1 := by
                    rw [div_lt_one (by positivity)]
                    exact_mod_cast (by omega : r < d)
                  linarith
                · unfold padeRho at hℓ; split_ifs at hℓ <;> nlinarith
              calc |(padeClearedCoeff d n h N r ℓ : ℝ)| *
                    |Ring.choose ((padeOmega d r + (ℓ : ℚ) : ℚ) : ℝ) ν|
                  ≤ |(padeClearedCoeff d n h N r ℓ : ℝ)| * 1 :=
                    mul_le_mul_of_nonneg_left hch_le (abs_nonneg _)
                _ = |(padeClearedCoeff d n h N r ℓ : ℝ)| := mul_one _
                _ ≤ _ := padeClearedCoeff_abs_le_tight hd hnd hN (Nat.lt_succ_iff.mp hr) hℓ
          _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hsum_rho : ∑ r ∈ Finset.range (n + 1), padeRho h r N = (n + 1) * N + 1 := by
        have := card_padeIndexSet (n := n) (N := N) hh
        unfold padeIndexSet at this
        rw [Finset.card_biUnion] at this
        · simpa [Finset.card_map, Finset.card_range] using this
        · intro r₁ _ r₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          simp only [Finset.mem_map] at hx₁ hx₂
          rcases hx₁ with ⟨_, _, rfl⟩
          rcases hx₂ with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
      calc ∑ r ∈ Finset.range (n + 1),
            |(padeDenom d n N : ℝ) * ∑ ℓ ∈ Finset.range (padeRho h r N),
              (padeCoeff d n h N r ℓ : ℝ) * ((Ring.choose (padeOmega d r + (ℓ : ℚ)) ν : ℚ) : ℝ)|
          ≤ ∑ r ∈ Finset.range (n + 1),
            ((padeRho h r N : ℝ) * ((4 : ℝ) ^ N * (32 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N))) :=
            Finset.sum_le_sum houter
        _ = (∑ r ∈ Finset.range (n + 1), (padeRho h r N : ℝ)) *
            ((4 : ℝ) ^ N * (32 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N)) :=
            (Finset.sum_mul _ _ _).symm
        _ = M_coeff := by
            rw [← Nat.cast_sum, hsum_rho]
    · simp only [hν, ↓reduceIte]
      have h0 : padeTaylorCoeff d n h N ν = 0 := padeTaylorCoeff_eq_zero hnd hh (by omega)
      simp [h0]
  have hgeom : HasSum (fun ν => if (n + 1) * N ≤ ν then M_coeff * ((1 : ℝ) / (m : ℝ)) ^ ν else 0)
      (M_coeff * (((1 : ℝ) / (m : ℝ)) ^ ((n + 1) * N) / (1 - (1 : ℝ) / (m : ℝ)))) := by
    have hshift : HasSum (fun k => M_coeff * ((1 : ℝ) / (m : ℝ)) ^ (k + (n + 1) * N))
        (M_coeff * (((1 : ℝ) / (m : ℝ)) ^ ((n + 1) * N) / (1 - (1 : ℝ) / (m : ℝ)))) := by
      have hg := hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (m : ℝ))
        (by rw [div_lt_one hm_pos]; exact_mod_cast (by omega : 1 < m))
      have h1 := hg.mul_left (M_coeff * ((1 : ℝ) / (m : ℝ)) ^ ((n + 1) * N))
      have h2 : HasSum (fun k => M_coeff * ((1 : ℝ) / (m : ℝ)) ^ (k + (n + 1) * N))
          (M_coeff * ((1 : ℝ) / (m : ℝ)) ^ ((n + 1) * N) * (1 - (1 : ℝ) / (m : ℝ))⁻¹) :=
        h1.congr_fun (fun k => by rw [pow_add]; ring)
      convert h2 using 1
      ring
    rw [← hasSum_nat_add_iff' ((n + 1) * N)]
    have hzero : ∑ i ∈ Finset.range ((n + 1) * N),
        (if (n + 1) * N ≤ i then M_coeff * ((1 : ℝ) / (m : ℝ)) ^ i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      simp [show ¬ (n + 1) * N ≤ i by omega]
    rw [hzero, sub_zero]
    refine hshift.congr_fun fun k => ?_
    simp [show (n + 1) * N ≤ k + (n + 1) * N by omega]
  have hnorm_bound : ∀ ν,
      ‖((padeDenom d n N : ℝ) * (padeTaylorCoeff d n h N ν : ℝ)) * (-(1 : ℝ) / (m : ℝ)) ^ ν‖ ≤
        if (n + 1) * N ≤ ν then M_coeff * ((1 : ℝ) / (m : ℝ)) ^ ν else 0 := by
    intro ν
    rw [Real.norm_eq_abs]
    exact hterm_bound ν
  have habs_le : |∑ r ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (padeRho h r N),
      (padeClearedCoeff d n h N r ℓ : ℝ) *
        (1 + (1 : ℝ) / (m : ℝ)) ^ ((padeOmega d r + (ℓ : ℚ) : ℚ) : ℝ)| ≤
      M_coeff * (((1 : ℝ) / (m : ℝ)) ^ ((n + 1) * N) / (1 - (1 : ℝ) / (m : ℝ))) := by
    rw [← hfull_sum.tsum_eq]
    have hsumm : Summable (fun ν =>
        ((padeDenom d n N : ℝ) * (padeTaylorCoeff d n h N ν : ℝ)) * (-(1 : ℝ) / (m : ℝ)) ^ ν) :=
      Summable.of_norm_bounded hgeom.summable hnorm_bound
    have hnorm := norm_tsum_le_tsum_norm hsumm.norm
    rw [Real.norm_eq_abs] at hnorm
    refine le_trans hnorm ?_
    rw [← hgeom.tsum_eq]
    exact Summable.tsum_le_tsum hnorm_bound hsumm.norm hgeom.summable
  have h1sub : (1 : ℝ) / 2 ≤ 1 - (1 : ℝ) / (m : ℝ) := by
    have : (1 : ℝ) / (m : ℝ) ≤ (1 : ℝ) / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
    linarith
  have hdiv_le : ((1 : ℝ) / (m : ℝ)) ^ ((n + 1) * N) / (1 - (1 : ℝ) / (m : ℝ)) ≤
      2 * ((1 : ℝ) / (m : ℝ)) ^ ((n + 1) * N) := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left h1sub (by positivity : (0 : ℝ) ≤ 2 * ((1 : ℝ) / (m : ℝ)) ^ ((n + 1) * N))
    linarith
  rw [hR_eq, abs_mul, abs_of_pos (pow_pos hm_pos N)]
  have hstep : (m : ℝ) ^ N *
      |∑ r ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (padeRho h r N),
        (padeClearedCoeff d n h N r ℓ : ℝ) *
          (1 + (1 : ℝ) / (m : ℝ)) ^ ((padeOmega d r + (ℓ : ℚ) : ℚ) : ℝ)| ≤
      (2 * (((n + 1) * N + 1 : ℕ) : ℝ)) *
        ((4 : ℝ) ^ N * (32 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N)) *
        ((m : ℝ) ^ (-(n : ℤ))) ^ N := by
    have hpow_m : (m : ℝ) ^ N * ((1 : ℝ) / (m : ℝ)) ^ ((n + 1) * N) = ((m : ℝ) ^ (-(n : ℤ))) ^ N := by
      rw [one_div, inv_pow, add_mul, one_mul, pow_add, mul_inv, zpow_neg, zpow_natCast,
          inv_pow, ← pow_mul]
      field_simp [hm_pos.ne']
    calc _ ≤ (m : ℝ) ^ N * (M_coeff * (2 * ((1 : ℝ) / (m : ℝ)) ^ ((n + 1) * N))) := by
          gcongr
          exact le_trans habs_le (mul_le_mul_of_nonneg_left hdiv_le (by positivity))
      _ = (2 * (((n + 1) * N + 1 : ℕ) : ℝ)) *
          ((4 : ℝ) ^ N * (32 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N)) *
          ((m : ℝ) ^ N * ((1 : ℝ) / (m : ℝ)) ^ ((n + 1) * N)) := by
          dsimp only [M_coeff]; ring
      _ = _ := by rw [hpow_m]
  have hconst : (2 * (((n + 1) * N + 1 : ℕ) : ℝ)) *
      ((4 : ℝ) ^ N * (32 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N)) ≤ (padeC n d) ^ N := by
    have hnat : (2 * (((n + 1) * N + 1 : ℕ) : ℝ)) ≤ (4 : ℝ) ^ N * (2 : ℝ) ^ (n * N) := by
      exact_mod_cast two_mul_R_le_four_pow_mul_two_pow hn hN
    calc _ ≤ ((4 : ℝ) ^ N * (2 : ℝ) ^ (n * N)) *
            ((4 : ℝ) ^ N * (32 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N)) := by gcongr
      _ = (padeC n d) ^ N := by
          unfold padeC
          have h16 : (16 : ℝ) ^ N = (4 : ℝ) ^ N * (4 : ℝ) ^ N := by rw [← mul_pow]; norm_num
          have h64 : (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N) =
              (2 : ℝ) ^ (n * N) * (32 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N) := by
            rw [← mul_pow]; congr 1; ring
          calc ((4 : ℝ) ^ N * (2 : ℝ) ^ (n * N)) *
                ((4 : ℝ) ^ N * (32 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N))
              = ((4 : ℝ) ^ N * (4 : ℝ) ^ N) *
                ((2 : ℝ) ^ (n * N) * (32 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N)) := by ring
            _ = (16 : ℝ) ^ N * (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N) := by
                rw [← h16, ← h64]
            _ = (16 * (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ n) ^ N := by
                rw [mul_pow, ← pow_mul]; ring
  calc _ ≤ (2 * (((n + 1) * N + 1 : ℕ) : ℝ)) *
        ((4 : ℝ) ^ N * (32 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N)) *
        ((m : ℝ) ^ (-(n : ℤ))) ^ N := hstep
    _ ≤ (padeC n d) ^ N * ((m : ℝ) ^ (-(n : ℤ))) ^ N := by gcongr
    _ = (padeC n d * (m : ℝ) ^ (-(n : ℤ))) ^ N := (mul_pow _ _ _).symm


/-! ### Subsection 3.4: p-Adic Evaluation, Binomial Root Uniqueness, and Proposition 3.4 -/

/-- Constant `C_p(n, d) := 72 * (64 * d^3 * 256^d)^n` from Proposition 3.4. -/
def padeCp (n d : ℕ) : ℝ :=
  72 * (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ n

/-- Constant `B_p(n, d) := 72 * (64 * d^3 * 256^d)^n * p^(2*(1 + v_p(d)))` from Theorem 1.4(ii), eq. (1.3). -/
def padeBp (p n d : ℕ) : ℝ :=
  72 * (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ n * (p : ℝ) ^ (2 * (1 + padicValNat p d))

lemma padic_norm_finset_sum_le {ι : Type*} {p : ℕ} [Fact p.Prime]
    (s : Finset ι) (f : ι → ℚ_[p]) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact le_trans (Padic.nonarchimedean _ _)
      (max_le (hf a (Finset.mem_insert_self a t))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma padic_norm_tsum_le {p : ℕ} [Fact p.Prime] {f : ℕ → ℚ_[p]} {B : ℝ}
    (hB : 0 ≤ B) (hs : Summable f) (hf : ∀ n, ‖f n‖ ≤ B) :
    ‖∑' n, f n‖ ≤ B := by
  have hlim : Filter.Tendsto (fun N => ‖∑ n ∈ Finset.range N, f n‖) Filter.atTop
      (nhds ‖∑' n, f n‖) :=
    (hs.hasSum.tendsto_sum_nat).norm
  exact le_of_tendsto hlim (Filter.Eventually.of_forall fun N =>
    padic_norm_finset_sum_le (Finset.range N) f hB (fun n _ => hf n))

lemma padic_norm_add_eq_of_lt {p : ℕ} [Fact p.Prime] {x y : ℚ_[p]} (h : ‖y‖ < ‖x‖) :
    ‖x + y‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · exact le_trans (Padic.nonarchimedean x y) (max_le le_rfl h.le)
  · by_contra hlt
    push Not at hlt
    have h1 : ‖x‖ = ‖(x + y) + (-y)‖ := by rw [add_neg_cancel_right]
    rw [h1] at hlt
    have h2 : ‖(x + y) + (-y)‖ ≤ max ‖x + y‖ ‖-y‖ := Padic.nonarchimedean _ _
    rw [norm_neg] at h2
    have h3 : max ‖x + y‖ ‖y‖ < ‖x‖ := max_lt (by linarith) h
    linarith

/-- Legendre upper bound: `v_p(ν!) ≤ ν` for every prime `p` and `ν : ℕ`. -/
lemma padicValNat_factorial_le (p ν : ℕ) [Fact p.Prime] :
    padicValNat p ν.factorial ≤ ν := by
  have hp : p.Prime := Fact.out
  set b := Nat.log p ν + 1
  rw [padicValNat_factorial (b := b) (by omega)]
  have h2 : ∑ i ∈ Finset.Ico 1 b, ν / p ^ i ≤ ∑ i ∈ Finset.Ico 1 b, ν / 2 ^ i := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact Nat.div_le_div_left (Nat.pow_le_pow_left hp.two_le i) (pow_pos (by norm_num) i)
  refine le_trans h2 ?_
  -- Prove ∑_{i=1}^{b-1} ν / 2^i ≤ ν by induction on b (generalizing ν)
  have hsum2 : ∀ m n : ℕ, ∑ i ∈ Finset.Ico 1 m, n / 2 ^ i ≤ n := by
    intro m
    induction m with
    | zero => intro n; simp
    | succ k ih =>
      intro n
      by_cases hk : k = 0
      · subst hk; simp
      · have hsplit : Finset.Ico 1 (k + 1) = insert 1 ((Finset.Ico 1 k).image (· + 1)) := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro ⟨h1, h2⟩
            by_cases hx1 : x = 1
            · exact Or.inl hx1
            · exact Or.inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
          · rintro (rfl | ⟨y, ⟨h1, h2⟩, rfl⟩) <;> omega
        have hnot : (1 : ℕ) ∉ (Finset.Ico 1 k).image (· + 1) := by
          simp only [Finset.mem_image, Finset.mem_Ico]
          rintro ⟨y, ⟨h1, _⟩, hy⟩; omega
        rw [hsplit, Finset.sum_insert hnot, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
        have hrew : ∑ i ∈ Finset.Ico 1 k, n / 2 ^ (i + 1) = ∑ i ∈ Finset.Ico 1 k, (n / 2) / 2 ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_succ', Nat.div_div_eq_div_mul]
        change n / 2 ^ 1 + ∑ i ∈ Finset.Ico 1 k, n / 2 ^ (i + 1) ≤ n
        rw [hrew, pow_one]
        have hih := ih (n / 2)
        omega
  exact hsum2 b ν

/-- p-adic norm bound for `Ring.choose (a / d) ν` in `ℚ_[p]`:
`‖(Ring.choose (a / d : ℚ) ν : ℚ_[p])‖ ≤ p ^ (ν * (1 + v_p(d)))`. -/
lemma padic_norm_choose_div_le {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) (a : ℤ) (ν : ℕ) :
    ‖((Ring.choose ((a : ℚ) / (d : ℚ)) ν : ℚ) : ℚ_[p])‖ ≤
      (p : ℝ) ^ (ν * (1 + padicValNat p d)) := by
  have hp : p.Prime := Fact.out
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnum_eq : Ring.choose ((a : ℚ) / (d : ℚ)) ν =
      ((∏ j ∈ Finset.range ν, (a - (j : ℤ) * (d : ℤ)) : ℤ) : ℚ) /
        ((ν.factorial * d ^ ν : ℕ) : ℚ) := by
    rw [Ring.choose_eq_smul, smul_eq_mul]
    have hdp : (descPochhammer ℤ ν).smeval ((a : ℚ) / (d : ℚ)) =
        ∏ j ∈ Finset.range ν, ((a : ℚ) / (d : ℚ) - (j : ℚ)) := by
      induction ν with
      | zero => simp
      | succ k ih =>
        rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ]
        simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
    rw [hdp]
    have hterm : ∀ j : ℕ, (a : ℚ) / (d : ℚ) - (j : ℚ) =
        ((a - (j : ℤ) * (d : ℤ) : ℤ) : ℚ) / (d : ℚ) := by
      intro j; push_cast; field_simp [hd0]
    simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
      ← Int.cast_prod, Nat.cast_mul, Nat.cast_pow]
    ring
  rw [hnum_eq, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, norm_div]
  have hnum_le : ‖((∏ j ∈ Finset.range ν, (a - (j : ℤ) * (d : ℤ)) : ℤ) : ℚ_[p])‖ ≤ 1 :=
    Padic.norm_int_le_one _
  have hden_ne : (ν.factorial * d ^ ν : ℕ) ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero ν) (pow_ne_zero ν (by omega))
  have hden_norm : ‖((ν.factorial * d ^ ν : ℕ) : ℚ_[p])‖ =
      (p : ℝ) ^ (-(padicValNat p (ν.factorial * d ^ ν) : ℤ)) := by
    rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hden_ne), Padic.valuation_natCast]
  rw [hden_norm, div_eq_mul_inv, ← zpow_neg, neg_neg, zpow_natCast]
  have hval_le : padicValNat p (ν.factorial * d ^ ν) ≤ ν * (1 + padicValNat p d) := by
    rw [padicValNat.mul (Nat.factorial_ne_zero ν) (pow_ne_zero ν (by omega)),
        padicValNat.pow d ν]
    have hfac := padicValNat_factorial_le p ν
    nlinarith
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  calc ‖((∏ j ∈ Finset.range ν, (a - (j : ℤ) * (d : ℤ)) : ℤ) : ℚ_[p])‖ *
        (p : ℝ) ^ padicValNat p (ν.factorial * d ^ ν)
      ≤ 1 * (p : ℝ) ^ padicValNat p (ν.factorial * d ^ ν) :=
        mul_le_mul_of_nonneg_right hnum_le (by positivity)
    _ = (p : ℝ) ^ padicValNat p (ν.factorial * d ^ ν) := one_mul _
    _ ≤ (p : ℝ) ^ (ν * (1 + padicValNat p d)) := pow_le_pow_right₀ hp1 hval_le

/-- The p-adic binomial series `∑' ν, C(q, ν) * x^ν` in `ℚ_[p]`. -/
noncomputable def padicBinomSeries (p : ℕ) [Fact p.Prime] (q : ℚ) (x : ℚ_[p]) : ℚ_[p] :=
  ∑' ν : ℕ, ((Ring.choose q ν : ℚ) : ℚ_[p]) * x ^ ν

lemma padicBinomSeries_term_norm_le {p d v : ℕ} [Fact p.Prime]
    (hd : 1 ≤ d) (_hv : padicValNat p d + 2 ≤ v) {x : ℚ_[p]}
    (hx : ‖x‖ ≤ (p : ℝ) ^ (-(v : ℤ))) (a : ℤ) (ν : ℕ) :
    ‖((Ring.choose ((a : ℚ) / (d : ℚ)) ν : ℚ) : ℚ_[p]) * x ^ ν‖ ≤
      ((p : ℝ) ^ (1 + padicValNat p d) * (p : ℝ) ^ (-(v : ℤ))) ^ ν := by
  rw [norm_mul, norm_pow]
  have h1 := padic_norm_choose_div_le (p := p) hd a ν
  have h2 : ‖x‖ ^ ν ≤ ((p : ℝ) ^ (-(v : ℤ))) ^ ν := pow_le_pow_left₀ (norm_nonneg x) hx ν
  calc ‖((Ring.choose ((a : ℚ) / (d : ℚ)) ν : ℚ) : ℚ_[p])‖ * ‖x‖ ^ ν
      ≤ (p : ℝ) ^ (ν * (1 + padicValNat p d)) * ((p : ℝ) ^ (-(v : ℤ))) ^ ν :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = ((p : ℝ) ^ (1 + padicValNat p d) * (p : ℝ) ^ (-(v : ℤ))) ^ ν := by
        rw [mul_pow, ← pow_mul, mul_comm (1 + padicValNat p d) ν]

lemma padic_ratio_le_inv_p {p d v : ℕ} [Fact p.Prime] (hv : padicValNat p d + 2 ≤ v) :
    (p : ℝ) ^ (1 + padicValNat p d) * (p : ℝ) ^ (-(v : ℤ)) ≤ (p : ℝ)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  rw [← zpow_natCast (p : ℝ), ← zpow_add₀ hp_pos.ne', ← zpow_neg_one]
  exact zpow_le_zpow_right₀ hp1 (by omega)

lemma padicBinomSeries_summable_norm {p d v : ℕ} [Fact p.Prime]
    (hd : 1 ≤ d) (hv : padicValNat p d + 2 ≤ v) {x : ℚ_[p]}
    (hx : ‖x‖ ≤ (p : ℝ) ^ (-(v : ℤ))) (a : ℤ) :
    Summable fun ν : ℕ => ‖((Ring.choose ((a : ℚ) / (d : ℚ)) ν : ℚ) : ℚ_[p]) * x ^ ν‖ := by
  have hp : p.Prime := Fact.out
  have hlt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ν => ?_)
    (summable_geometric_of_lt_one (by positivity) hlt1)
  exact le_trans (padicBinomSeries_term_norm_le hd hv hx a ν)
    (pow_le_pow_left₀ (by positivity) (padic_ratio_le_inv_p hv) ν)

lemma padicBinomSeries_zero {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) :
    padicBinomSeries p 0 x = 1 := by
  unfold padicBinomSeries
  rw [tsum_eq_single 0]
  · simp
  · intro ν hν; cases ν with
    | zero => exact absurd rfl hν
    | succ k => simp

lemma padicBinomSeries_one {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) :
    padicBinomSeries p 1 x = 1 + x := by
  unfold padicBinomSeries
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · simp
  · intro ν hν
    simp only [Finset.mem_insert, Finset.mem_singleton] at hν
    have hge2 : 2 ≤ ν := by omega
    have h0 : Ring.choose (1 : ℚ) ν = 0 := by
      rw [← Nat.cast_one, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    simp [h0]

lemma padicBinomSeries_add {p d v : ℕ} [Fact p.Prime]
    (hd : 1 ≤ d) (hv : padicValNat p d + 2 ≤ v) {x : ℚ_[p]}
    (hx : ‖x‖ ≤ (p : ℝ) ^ (-(v : ℤ))) (a₁ a₂ : ℤ) :
    padicBinomSeries p (((a₁ + a₂ : ℤ) : ℚ) / (d : ℚ)) x =
      padicBinomSeries p ((a₁ : ℚ) / (d : ℚ)) x *
        padicBinomSeries p ((a₂ : ℚ) / (d : ℚ)) x := by
  unfold padicBinomSeries
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (padicBinomSeries_summable_norm hd hv hx a₁)
    (padicBinomSeries_summable_norm hd hv hx a₂)]
  congr 1; ext ν
  have hadd : ((a₁ + a₂ : ℤ) : ℚ) / (d : ℚ) = (a₁ : ℚ) / (d : ℚ) + (a₂ : ℚ) / (d : ℚ) := by
    push_cast; ring
  rw [hadd, Ring.add_choose_eq ν (Commute.all _ _), Rat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [Rat.cast_mul, ← hij, pow_add]
  ring

lemma padicBinomSeries_nsmul {p d v : ℕ} [Fact p.Prime]
    (hd : 1 ≤ d) (hv : padicValNat p d + 2 ≤ v) {x : ℚ_[p]}
    (hx : ‖x‖ ≤ (p : ℝ) ^ (-(v : ℤ))) (a : ℤ) (r : ℕ) :
    padicBinomSeries p (((r : ℤ) * a : ℤ) / (d : ℚ)) x =
      (padicBinomSeries p ((a : ℚ) / (d : ℚ)) x) ^ r := by
  induction r with
  | zero => simp [padicBinomSeries_zero]
  | succ k ih =>
    have heq : (((k + 1 : ℕ) : ℤ) * a : ℤ) = (k : ℤ) * a + a := by push_cast; ring
    rw [heq, padicBinomSeries_add hd hv hx ((k : ℤ) * a) a, ih, pow_succ]

lemma padicBinomSeries_pow_d {p d v : ℕ} [Fact p.Prime]
    (hd : 1 ≤ d) (hv : padicValNat p d + 2 ≤ v) {x : ℚ_[p]}
    (hx : ‖x‖ ≤ (p : ℝ) ^ (-(v : ℤ))) :
    (padicBinomSeries p ((1 : ℚ) / (d : ℚ)) x) ^ d = 1 + x := by
  have h := padicBinomSeries_nsmul hd hv hx 1 d
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq : (d : ℚ) / (d : ℚ) = 1 := div_self hd0
  simpa [hq, padicBinomSeries_one] using h.symm

lemma padicBinomSeries_sub_one_norm_le {p d v : ℕ} [Fact p.Prime]
    (hd : 1 ≤ d) (hv : padicValNat p d + 2 ≤ v) {x : ℚ_[p]}
    (hx : ‖x‖ ≤ (p : ℝ) ^ (-(v : ℤ))) (a : ℤ) :
    ‖padicBinomSeries p ((a : ℚ) / (d : ℚ)) x - 1‖ ≤ (p : ℝ)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hs := (padicBinomSeries_summable_norm hd hv hx a).of_norm
  unfold padicBinomSeries
  rw [Summable.tsum_eq_zero_add hs]
  simp only [Ring.choose_zero_right, Rat.cast_one, pow_zero, mul_one, add_sub_cancel_left]
  refine padic_norm_tsum_le (by positivity) ((summable_nat_add_iff 1).mpr hs) fun k => ?_
  have hle := padicBinomSeries_term_norm_le hd hv hx a (k + 1)
  have hr := padic_ratio_le_inv_p hv
  calc ‖((Ring.choose ((a : ℚ) / (d : ℚ)) (k + 1) : ℚ) : ℚ_[p]) * x ^ (k + 1)‖
      ≤ ((p : ℝ) ^ (1 + padicValNat p d) * (p : ℝ) ^ (-(v : ℤ))) ^ (k + 1) := hle
    _ ≤ ((p : ℝ)⁻¹) ^ (k + 1) := pow_le_pow_left₀ (by positivity) hr (k + 1)
    _ ≤ ((p : ℝ)⁻¹) ^ 1 := pow_le_pow_of_le_one (by positivity)
        (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)) (by omega)
    _ = (p : ℝ)⁻¹ := pow_one _

/-- Torsion-freeness of `1 + pℤ_p` (for odd `p`) and `1 + 4ℤ_2` (for `p = 2`):
any `w ∈ ℚ_[p]` with `w^d = 1` (`d ≥ 1`) and `‖w - 1‖ ≤ (if p = 2 then 1/4 else 1/p)`
must equal `1`. -/
lemma padic_root_of_unity_eq_one {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    {w : ℚ_[p]} (hwd : w ^ d = 1)
    (hw : ‖w - 1‖ ≤ if p = 2 then (4 : ℝ)⁻¹ else (p : ℝ)⁻¹) :
    w = 1 := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hw_lt1 : ‖w - 1‖ < 1 := by
    refine lt_of_le_of_lt hw ?_
    split_ifs
    · norm_num
    · exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  -- Step 1: if u^m = 1, ¬ (p ∣ m), and ‖u - 1‖ < 1, then u = 1
  have hcop_case : ∀ {m : ℕ} {u : ℚ_[p]}, ¬ p ∣ m → u ^ m = 1 → ‖u - 1‖ < 1 → u = 1 := by
    intro m u hndvd hum hu_lt
    by_contra hne
    set x := u - 1
    have hx0 : x ≠ 0 := sub_ne_zero.mpr hne
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hu_eq : u = 1 + x := by simp [x]
    have hexp : (1 + x) ^ m - 1 = (m : ℚ_[p]) * x +
        ∑ j ∈ Finset.Ico 2 (m + 1), (Nat.choose m j : ℚ_[p]) * x ^ j := by
      rw [add_comm 1 x, add_pow]
      have hm1 : 1 ≤ m := by
        by_contra h0; push Not at h0
        have hm0 : m = 0 := by omega
        subst hm0; exact hndvd (dvd_zero p)
      have hsplit : Finset.range (m + 1) = insert 0 (insert 1 (Finset.Ico 2 (m + 1))) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
        pow_one, Nat.choose_one_right, add_sub_cancel_left]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    have hm_norm : ‖(m : ℚ_[p])‖ = 1 := by
      have hm0 : m ≠ 0 := fun h => hndvd (h ▸ dvd_zero p)
      rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hm0), Padic.valuation_natCast,
          padicValNat.eq_zero_of_not_dvd hndvd]
      simp
    have hlead : ‖(m : ℚ_[p]) * x‖ = ‖x‖ := by rw [norm_mul, hm_norm, one_mul]
    have htail : ‖∑ j ∈ Finset.Ico 2 (m + 1), (Nat.choose m j : ℚ_[p]) * x ^ j‖ < ‖x‖ := by
      have hle : ‖∑ j ∈ Finset.Ico 2 (m + 1), (Nat.choose m j : ℚ_[p]) * x ^ j‖ ≤ ‖x‖ ^ 2 := by
        refine padic_norm_finset_sum_le _ _ (by positivity) fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        rw [norm_mul, norm_pow]
        have hc : ‖(Nat.choose m j : ℚ_[p])‖ ≤ 1 := by
          simpa using Padic.norm_int_le_one (p := p) (Nat.choose m j : ℤ)
        calc ‖(Nat.choose m j : ℚ_[p])‖ * ‖x‖ ^ j
            ≤ 1 * ‖x‖ ^ j := mul_le_mul_of_nonneg_right hc (by positivity)
          _ = ‖x‖ ^ j := one_mul _
          _ ≤ ‖x‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg x) hu_lt.le hj.1
      calc _ ≤ ‖x‖ ^ 2 := hle
        _ = ‖x‖ * ‖x‖ := sq ‖x‖
        _ < 1 * ‖x‖ := mul_lt_mul_of_pos_right hu_lt hx_pos
        _ = ‖x‖ := one_mul _
    have hzero : (1 + x) ^ m - 1 = 0 := by rw [← hu_eq, hum, sub_self]
    rw [hexp] at hzero
    have hnorm0 : ‖(m : ℚ_[p]) * x + ∑ j ∈ Finset.Ico 2 (m + 1), (Nat.choose m j : ℚ_[p]) * x ^ j‖ = 0 := by
      rw [hzero, norm_zero]
    rw [padic_norm_add_eq_of_lt (by rwa [hlead]), hlead] at hnorm0
    linarith
  -- Step 2: if u^p = 1 and ‖u - 1‖ ≤ (if p = 2 then 1/4 else 1/p), then u = 1
  have hp_case : ∀ {u : ℚ_[p]}, u ^ p = 1 →
      ‖u - 1‖ ≤ (if p = 2 then (4 : ℝ)⁻¹ else (p : ℝ)⁻¹) → u = 1 := by
    intro u hup hu_le
    by_contra hne
    set x := u - 1
    have hx0 : x ≠ 0 := sub_ne_zero.mpr hne
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hx_lt1 : ‖x‖ < 1 := lt_of_le_of_lt hu_le (by
      split_ifs
      · norm_num
      · exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
    have hu_eq : u = 1 + x := by simp [x]
    have hexp : (1 + x) ^ p - 1 = (p : ℚ_[p]) * x +
        (∑ j ∈ Finset.Ico 2 p, (Nat.choose p j : ℚ_[p]) * x ^ j + x ^ p) := by
      rw [add_comm 1 x, add_pow]
      have hp2 : 2 ≤ p := hp.two_le
      have hsplit : Finset.range (p + 1) =
          insert 0 (insert 1 (insert p (Finset.Ico 2 p))) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp; omega),
          Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
        pow_one, Nat.choose_one_right, Nat.choose_self]
      have hsum_eq : ∑ j ∈ Finset.Ico 2 p, x ^ j * (Nat.choose p j : ℚ_[p]) =
          ∑ j ∈ Finset.Ico 2 p, (Nat.choose p j : ℚ_[p]) * x ^ j :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hsum_eq]
      ring
    have hlead : ‖(p : ℚ_[p]) * x‖ = (p : ℝ)⁻¹ * ‖x‖ := by
      rw [norm_mul, Padic.norm_p]
    have hmid : ‖∑ j ∈ Finset.Ico 2 p, (Nat.choose p j : ℚ_[p]) * x ^ j‖ < (p : ℝ)⁻¹ * ‖x‖ := by
      have hle : ‖∑ j ∈ Finset.Ico 2 p, (Nat.choose p j : ℚ_[p]) * x ^ j‖ ≤ (p : ℝ)⁻¹ * ‖x‖ ^ 2 := by
        refine padic_norm_finset_sum_le _ _ (by positivity) fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        rw [norm_mul, norm_pow]
        have hdvd_ch : p ∣ Nat.choose p j := by
          have hfac := Nat.choose_mul_factorial_mul_factorial (show j ≤ p by omega)
          have h1 : p ∣ p.factorial := (Nat.Prime.dvd_factorial hp).mpr le_rfl
          rw [← hfac] at h1
          have hnd : ¬ p ∣ j.factorial * (p - j).factorial := by
            rw [hp.dvd_mul]; push Not
            exact ⟨fun h => by have := (Nat.Prime.dvd_factorial hp).mp h; omega,
                   fun h => by have := (Nat.Prime.dvd_factorial hp).mp h; omega⟩
          rw [mul_assoc] at h1
          exact (hp.dvd_mul.mp h1).resolve_right hnd
        have hch_norm : ‖(Nat.choose p j : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
          rcases hdvd_ch with ⟨c, hc⟩
          rw [hc, Nat.cast_mul, norm_mul, Padic.norm_p]
          have hc1 : ‖(c : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) (c : ℤ)
          calc (p : ℝ)⁻¹ * ‖(c : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hc1 (by positivity)
            _ = (p : ℝ)⁻¹ := mul_one _
        have hpow_le : ‖x‖ ^ j ≤ ‖x‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg x) hx_lt1.le hj.1
        exact mul_le_mul hch_norm hpow_le (by positivity) (by positivity)
      calc _ ≤ (p : ℝ)⁻¹ * ‖x‖ ^ 2 := hle
        _ = ((p : ℝ)⁻¹ * ‖x‖) * ‖x‖ := by ring
        _ < ((p : ℝ)⁻¹ * ‖x‖) * 1 := mul_lt_mul_of_pos_left hx_lt1 (by positivity)
        _ = (p : ℝ)⁻¹ * ‖x‖ := mul_one _
    have hxp : ‖x ^ p‖ < (p : ℝ)⁻¹ * ‖x‖ := by
      rw [norm_pow]
      by_cases hp2 : p = 2
      · subst hp2
        simp only [↓reduceIte] at hu_le
        calc ‖x‖ ^ 2 = ‖x‖ * ‖x‖ := sq ‖x‖
          _ ≤ (4 : ℝ)⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_right hu_le (norm_nonneg x)
          _ < ((2 : ℕ) : ℝ)⁻¹ * ‖x‖ := by
              refine mul_lt_mul_of_pos_right ?_ hx_pos
              norm_num
      · simp only [hp2, ↓reduceIte] at hu_le
        have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hpow_eq : ‖x‖ ^ p = ‖x‖ ^ (p - 1) * ‖x‖ := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [hpow_eq]
        refine mul_lt_mul_of_pos_right ?_ hx_pos
        calc ‖x‖ ^ (p - 1) ≤ ((p : ℝ)⁻¹) ^ (p - 1) := pow_le_pow_left₀ (norm_nonneg x) hu_le _
          _ ≤ ((p : ℝ)⁻¹) ^ 2 := pow_le_pow_of_le_one (by positivity)
              (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)) (by omega)
          _ = (p : ℝ)⁻¹ * (p : ℝ)⁻¹ := sq _
          _ < 1 * (p : ℝ)⁻¹ := mul_lt_mul_of_pos_right (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) (by positivity)
          _ = (p : ℝ)⁻¹ := one_mul _
    have htail : ‖∑ j ∈ Finset.Ico 2 p, (Nat.choose p j : ℚ_[p]) * x ^ j + x ^ p‖ < (p : ℝ)⁻¹ * ‖x‖ :=
      lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt hmid hxp)
    have hzero : (1 + x) ^ p - 1 = 0 := by rw [← hu_eq, hup, sub_self]
    rw [hexp] at hzero
    have hnorm0 : ‖(p : ℚ_[p]) * x + (∑ j ∈ Finset.Ico 2 p, (Nat.choose p j : ℚ_[p]) * x ^ j + x ^ p)‖ = 0 := by
      rw [hzero, norm_zero]
    rw [padic_norm_add_eq_of_lt (by rwa [hlead]), hlead] at hnorm0
    have : 0 < (p : ℝ)⁻¹ * ‖x‖ := by positivity
    linarith
  -- Step 3: Factor d = p^s * m with ¬ (p ∣ m)
  set s := padicValNat p d
  have hps_dvd : p ^ s ∣ d := pow_padicValNat_dvd
  rcases hps_dvd with ⟨m, hm⟩
  have hndvd_m : ¬ p ∣ m := by
    intro h
    rcases h with ⟨m', rfl⟩
    have h1 : p ^ (s + 1) ∣ d := ⟨m', by rw [hm]; ring⟩
    have := (padicValNat_dvd_iff_le (by omega)).mp h1
    omega
  -- Show ‖w^k - 1‖ ≤ ‖w - 1‖ for any k : ℕ
  have hpow_close : ∀ k : ℕ, ‖w ^ k - 1‖ ≤ ‖w - 1‖ := by
    intro k
    induction k with
    | zero => simp
    | succ r ih =>
      have heq : w ^ (r + 1) - 1 = w * (w ^ r - 1) + (w - 1) := by ring
      rw [heq]
      have hw_norm : ‖w‖ ≤ 1 := by
        have : w = (w - 1) + 1 := by ring
        rw [this]
        exact le_trans (Padic.nonarchimedean _ _) (max_le hw_lt1.le (by simp))
      refine le_trans (Padic.nonarchimedean _ _) (max_le ?_ le_rfl)
      rw [norm_mul]
      calc ‖w‖ * ‖w ^ r - 1‖ ≤ 1 * ‖w - 1‖ := mul_le_mul hw_norm ih (norm_nonneg _) zero_le_one
        _ = ‖w - 1‖ := one_mul _
  have hwps_m : (w ^ (p ^ s)) ^ m = 1 := by rw [← pow_mul, ← hm, hwd]
  have hwps_eq1 : w ^ (p ^ s) = 1 :=
    hcop_case hndvd_m hwps_m (lt_of_le_of_lt (hpow_close _) hw_lt1)
  -- Induction on s: if w^(p^s) = 1 and ‖w - 1‖ ≤ threshold, then w = 1
  clear hwd hm hndvd_m hwps_m hd m
  revert hwps_eq1
  induction s with
  | zero => intro hwps_eq1; simpa using hwps_eq1
  | succ k ih =>
    intro hwps_eq1
    have hstep : (w ^ (p ^ k)) ^ p = 1 := by rw [← pow_mul, ← pow_succ]; exact hwps_eq1
    have hwk1 : w ^ (p ^ k) = 1 :=
      hp_case hstep (le_trans (hpow_close (p ^ k)) hw)
    exact ih hwk1

/-- Hensel uniqueness up to sign: if `η₁, η₂ ∈ ℤ_[p]` satisfy `η₁^d = η₂^d` (`d ≥ 1`)
and `‖η₁ - 1‖ ≤ p⁻¹`, `‖η₂ - 1‖ ≤ p⁻¹`, then `η₁ = η₂ ∨ η₁ = -η₂`. -/
theorem padic_root_eq_or_neg {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    {η₁ η₂ : ℚ_[p]} (hpow : η₁ ^ d = η₂ ^ d)
    (h1 : ‖η₁ - 1‖ ≤ (p : ℝ)⁻¹) (h2 : ‖η₂ - 1‖ ≤ (p : ℝ)⁻¹) :
    η₁ = η₂ ∨ η₁ = -η₂ := by
  have hp : p.Prime := Fact.out
  have hlt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hη₂_norm : ‖η₂‖ = 1 := by
    have : η₂ = 1 + (η₂ - 1) := by ring
    rw [this]
    simpa using padic_norm_add_eq_of_lt (x := (1 : ℚ_[p])) (y := η₂ - 1) (by simpa using lt_of_le_of_lt h2 hlt1)
  have hη₂_ne : η₂ ≠ 0 := by intro h; rw [h, norm_zero] at hη₂_norm; norm_num at hη₂_norm
  set ζ : ℚ_[p] := η₁ / η₂
  have hζ_pow : ζ ^ d = 1 := by
    simp only [ζ, div_pow, hpow, div_self (pow_ne_zero d hη₂_ne)]
  have hζ_close : ‖ζ - 1‖ ≤ (p : ℝ)⁻¹ := by
    have heq : ζ - 1 = ((η₁ - 1) - (η₂ - 1)) / η₂ := by
      simp only [ζ]; field_simp [hη₂_ne]; ring
    rw [heq, norm_div, hη₂_norm, div_one, sub_eq_add_neg]
    exact le_trans (Padic.nonarchimedean _ _) (max_le h1 (by rw [norm_neg]; exact h2))
  by_cases hp2 : p = 2
  · subst hp2
    have hζ_plus : ‖ζ + 1‖ ≤ ((2 : ℕ) : ℝ)⁻¹ := by
      have heq : ζ + 1 = (ζ - 1) + (2 : ℚ_[2]) := by ring
      rw [heq]
      have h2norm : ‖(2 : ℚ_[2])‖ = ((2 : ℕ) : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 2)
      exact le_trans (Padic.nonarchimedean _ _) (max_le hζ_close h2norm.le)
    have hζ2_close : ‖ζ ^ 2 - 1‖ ≤ (4 : ℝ)⁻¹ := by
      have heq : ζ ^ 2 - 1 = (ζ - 1) * (ζ + 1) := by ring
      rw [heq, norm_mul]
      calc ‖ζ - 1‖ * ‖ζ + 1‖ ≤ ((2 : ℕ) : ℝ)⁻¹ * ((2 : ℕ) : ℝ)⁻¹ :=
            mul_le_mul hζ_close hζ_plus (norm_nonneg _) (by positivity)
        _ = (4 : ℝ)⁻¹ := by norm_num
    have hζ2_pow : (ζ ^ 2) ^ d = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ_pow, one_pow]
    have hζ2_eq1 : ζ ^ 2 = 1 := padic_root_of_unity_eq_one hd hζ2_pow (by simpa using hζ2_close)
    have hmul0 : (ζ - 1) * (ζ + 1) = 0 := by linear_combination hζ2_eq1
    rcases mul_eq_zero.mp hmul0 with hsub | hadd
    · left; have : ζ = 1 := sub_eq_zero.mp hsub; exact (div_eq_one_iff_eq hη₂_ne).mp this
    · right; have : ζ = -1 := eq_neg_of_add_eq_zero_left hadd
      have h := (div_eq_iff hη₂_ne).mp this; rw [h]; ring
  · have hζ_eq1 : ζ = 1 := padic_root_of_unity_eq_one hd hζ_pow (by simp [hp2, hζ_close])
    left
    exact (div_eq_one_iff_eq hη₂_ne).mp hζ_eq1

/-- Integer coefficients `Q^{(p)}_{h,r} := D_N * P_{h,r}(1 + k * p^v) ∈ ℤ` from (3.9). -/
def padeQPadic (d n h N r p v k : ℕ) : ℤ :=
  ∑ ℓ ∈ Finset.range (padeRho h r N),
    padeClearedCoeff d n h N r ℓ * (1 + (k : ℤ) * (p : ℤ) ^ v) ^ ℓ

lemma padeQPadic_cast_eq {d n h N r p v k : ℕ}
    (hd : 2 ≤ d) (hnd : n < d) (hN : 1 ≤ N) (hr : r ≤ n) :
    (padeQPadic d n h N r p v k : ℚ) =
      (padeDenom d n N : ℚ) *
        ((padePoly d n h N r).comp (1 - Polynomial.X)).eval (-((k : ℚ) * (p : ℚ) ^ v)) := by
  unfold padeQPadic padePoly
  rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  rw [Finset.mem_range] at hℓ
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_one, Int.cast_natCast, sub_neg_eq_add]
  rw [padeClearedCoeff_cast hd hnd hN hr hℓ, mul_assoc]

/-- Proposition 3.4 (nonvanishing determinant): `det(Q^{(p)}_{h,r})_{0 ≤ h,r ≤ n} ≠ 0`. -/
theorem padeQPadic_det_ne_zero {d n N p v k : ℕ} [Fact p.Prime]
    (hd : 2 ≤ d) (hnd : n < d) (hN : 1 ≤ N) (hk : 1 ≤ k) :
    (Matrix.of fun h r : Fin (n + 1) => padeQPadic d n h.val N r.val p v k).det ≠ 0 := by
  have hp : p.Prime := Fact.out
  intro hdet0
  have hdetQ : ((Matrix.of fun h r : Fin (n + 1) => padeQPadic d n h.val N r.val p v k).map
      (Int.castRingHom ℚ)).det = 0 := by
    have h := RingHom.map_det (Int.castRingHom ℚ)
      (Matrix.of fun h r : Fin (n + 1) => padeQPadic d n h.val N r.val p v k)
    rw [hdet0, map_zero] at h
    exact h.symm
  set c : ℚ := (padeDenom d n N : ℚ)
  have hc0 : c ≠ 0 := Nat.cast_ne_zero.mpr (padeDenom_pos d n N).ne'
  set ev : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom (-((k : ℚ) * (p : ℚ) ^ v))
  have hmat : (Matrix.of fun h r : Fin (n + 1) => padeQPadic d n h.val N r.val p v k).map
      (Int.castRingHom ℚ) = c • (padeMatrix d n N).map ev := by
    ext h r
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      padeMatrix, ev, Polynomial.coe_evalRingHom, Int.coe_castRingHom]
    exact padeQPadic_cast_eq hd hnd hN (Nat.lt_succ_iff.mp r.isLt)
  rw [hmat, Matrix.det_smul, Fintype.card_fin] at hdetQ
  have hev_det : ((padeMatrix d n N).map ev).det =
      ((padeMatrix d n N).det).eval (-((k : ℚ) * (p : ℚ) ^ v)) :=
    (RingHom.map_det ev (padeMatrix d n N)).symm
  rw [hev_det] at hdetQ
  have hz0 : -((k : ℚ) * (p : ℚ) ^ v) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (pow_ne_zero v (Nat.cast_ne_zero.mpr hp.ne_zero)))
  exact mul_ne_zero (pow_ne_zero _ hc0) (padeDet_eval_ne_zero hnd hN hz0) hdetQ

/-- Proposition 3.4 (archimedean bound in (3.10)): `|Q^{(p)}_{h,r}| ≤ (C_p(n, d) * p^v)^N`. -/
theorem padeQPadic_abs_le {d n h N r p v k : ℕ} [Fact p.Prime]
    (hd : 2 ≤ d) (hnd : n < d) (hN : 1 ≤ N) (hr : r ≤ n) (hk : k ≤ 8) :
    |(padeQPadic d n h N r p v k : ℝ)| ≤ (padeCp n d * (p : ℝ) ^ v) ^ N := by
  have hp : p.Prime := Fact.out
  have hpv1 : (1 : ℝ) ≤ (p : ℝ) ^ v := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
  unfold padeQPadic
  rw [Int.cast_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hterm : ∀ ℓ ∈ Finset.range (padeRho h r N),
      |((padeClearedCoeff d n h N r ℓ * (1 + (k : ℤ) * (p : ℤ) ^ v) ^ ℓ : ℤ) : ℝ)| ≤
        (4 : ℝ) ^ N * (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N) * (9 * (p : ℝ) ^ v) ^ N := by
    intro ℓ hℓ
    rw [Finset.mem_range] at hℓ
    have hℓN : ℓ ≤ N := by unfold padeRho at hℓ; split_ifs at hℓ <;> omega
    push_cast
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + (k : ℝ) * (p : ℝ) ^ v) ^ ℓ)]
    have hbase : 1 + (k : ℝ) * (p : ℝ) ^ v ≤ 9 * (p : ℝ) ^ v := by
      have hk8 : (k : ℝ) ≤ 8 := by exact_mod_cast hk
      nlinarith
    have hpow_le : (1 + (k : ℝ) * (p : ℝ) ^ v) ^ ℓ ≤ (9 * (p : ℝ) ^ v) ^ N := by
      calc (1 + (k : ℝ) * (p : ℝ) ^ v) ^ ℓ ≤ (9 * (p : ℝ) ^ v) ^ ℓ :=
            pow_le_pow_left₀ (by positivity) hbase ℓ
        _ ≤ (9 * (p : ℝ) ^ v) ^ N := pow_le_pow_right₀ (by linarith) hℓN
    exact mul_le_mul (padeClearedCoeff_abs_le hd hnd hN hr hℓ) hpow_le (by positivity) (by positivity)
  have hsum_le :
      ∑ ℓ ∈ Finset.range (padeRho h r N),
        |((padeClearedCoeff d n h N r ℓ * (1 + (k : ℤ) * (p : ℤ) ^ v) ^ ℓ : ℤ) : ℝ)| ≤
      (padeRho h r N : ℝ) *
        ((4 : ℝ) ^ N * (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N) * (9 * (p : ℝ) ^ v) ^ N) := by
    calc _ ≤ ∑ _ℓ ∈ Finset.range (padeRho h r N),
          ((4 : ℝ) ^ N * (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N) * (9 * (p : ℝ) ^ v) ^ N) :=
        Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hρ_le : (padeRho h r N : ℝ) ≤ (2 : ℝ) ^ N := by
    have h1 : padeRho h r N ≤ N + 1 := by unfold padeRho; split_ifs <;> omega
    exact_mod_cast le_trans h1 (nat_succ_le_two_pow hN)
  calc _ ≤ (padeRho h r N : ℝ) *
        ((4 : ℝ) ^ N * (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N) * (9 * (p : ℝ) ^ v) ^ N) := hsum_le
    _ ≤ (2 : ℝ) ^ N *
        ((4 : ℝ) ^ N * (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N) * (9 * (p : ℝ) ^ v) ^ N) := by
        gcongr
    _ = (padeCp n d * (p : ℝ) ^ v) ^ N := by
        unfold padeCp
        have h72 : (72 : ℝ) ^ N = (2 : ℝ) ^ N * (4 : ℝ) ^ N * (9 : ℝ) ^ N := by
          rw [← mul_pow, ← mul_pow]; norm_num
        calc (2 : ℝ) ^ N * ((4 : ℝ) ^ N * (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ (n * N) * (9 * (p : ℝ) ^ v) ^ N)
            = ((2 : ℝ) ^ N * (4 : ℝ) ^ N * (9 : ℝ) ^ N) * ((64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ n) ^ N * ((p : ℝ) ^ v) ^ N := by
              rw [mul_pow, ← pow_mul]; ring
          _ = (72 : ℝ) ^ N * ((64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ n) ^ N * ((p : ℝ) ^ v) ^ N := by
              rw [← h72]
          _ = (72 * (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ n * (p : ℝ) ^ v) ^ N := by
              rw [mul_pow, mul_pow]; ring

/-- Proposition 3.4 (p-adic remainder bound in (3.10)):
at `η_s := padicBinomSeries p (1 / d) (k * p^v)`,
`‖∑_{r=0}^n Q^{(p)}_{h,r} * η_s^r‖ ≤ (p^(1 + v_p(d)) * p^(-v))^((n + 1) * N)`. -/
theorem padeRPadic_norm_le {d n h N p v k : ℕ} [Fact p.Prime]
    (hd : 2 ≤ d) (hnd : n < d) (hh : h ≤ n) (hN : 1 ≤ N)
    (hv : padicValNat p d + 2 ≤ v) :
    ‖∑ r ∈ Finset.range (n + 1),
        (padeQPadic d n h N r p v k : ℚ_[p]) *
          (padicBinomSeries p ((1 : ℚ) / (d : ℚ)) ((k : ℚ_[p]) * (p : ℚ_[p]) ^ v)) ^ r‖ ≤
      ((p : ℝ) ^ (1 + padicValNat p d) * (p : ℝ) ^ (-(v : ℤ))) ^ ((n + 1) * N) := by
  have hp : p.Prime := Fact.out
  set x : ℚ_[p] := (k : ℚ_[p]) * (p : ℚ_[p]) ^ v
  have hx : ‖x‖ ≤ (p : ℝ) ^ (-(v : ℤ)) := by
    simp only [x, norm_mul, Padic.norm_p_pow]
    have hk1 : ‖(k : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) (k : ℤ)
    calc ‖(k : ℚ_[p])‖ * (p : ℝ) ^ (-(v : ℤ)) ≤ 1 * (p : ℝ) ^ (-(v : ℤ)) :=
          mul_le_mul_of_nonneg_right hk1 (by positivity)
      _ = (p : ℝ) ^ (-(v : ℤ)) := one_mul _
  -- Step 1: Express ∑_r Q^{(p)}_{h,r} * η_s^r as ∑' ν, (D_N * padeTaylorCoeff) * (-x)^ν
  have hterm_sum : ∀ r ∈ Finset.range (n + 1), ∀ ℓ ∈ Finset.range (padeRho h r N),
      HasSum (fun ν => (padeClearedCoeff d n h N r ℓ : ℚ_[p]) *
          ((Ring.choose (padeOmega d r + (ℓ : ℚ)) ν : ℚ) : ℚ_[p]) * x ^ ν)
        ((padeClearedCoeff d n h N r ℓ : ℚ_[p]) *
          ((1 + x) ^ ℓ * (padicBinomSeries p ((1 : ℚ) / (d : ℚ)) x) ^ r)) := by
    intro r _ ℓ _
    have ha_eq : padeOmega d r + (ℓ : ℚ) = (((r + ℓ * d : ℕ) : ℤ) : ℚ) / (d : ℚ) := by
      unfold padeOmega
      have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hd0]
    have hs : Summable fun ν => ((Ring.choose (padeOmega d r + (ℓ : ℚ)) ν : ℚ) : ℚ_[p]) * x ^ ν := by
      rw [ha_eq]
      exact (padicBinomSeries_summable_norm (by omega : 1 ≤ d) hv hx ((r + ℓ * d : ℕ) : ℤ)).of_norm
    have hval : padicBinomSeries p (padeOmega d r + (ℓ : ℚ)) x =
        (1 + x) ^ ℓ * (padicBinomSeries p ((1 : ℚ) / (d : ℚ)) x) ^ r := by
      have h1 : (((r + ℓ * d : ℕ) : ℤ) : ℚ) / (d : ℚ) =
          ((r : ℤ) + (ℓ : ℤ) * (d : ℤ) : ℤ) / (d : ℚ) := by push_cast; ring
      rw [ha_eq, h1, padicBinomSeries_add (by omega : 1 ≤ d) hv hx (r : ℤ) ((ℓ : ℤ) * (d : ℤ))]
      have hr_pow : padicBinomSeries p ((r : ℤ) / (d : ℚ)) x =
          (padicBinomSeries p ((1 : ℚ) / (d : ℚ)) x) ^ r := by
        simpa using padicBinomSeries_nsmul (by omega : 1 ≤ d) hv hx 1 r
      have hℓ_pow : padicBinomSeries p (((ℓ : ℤ) * (d : ℤ) : ℤ) / (d : ℚ)) x = (1 + x) ^ ℓ := by
        have h2 := padicBinomSeries_nsmul (by omega : 1 ≤ d) hv hx (d : ℤ) ℓ
        have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hdd : (d : ℚ) / (d : ℚ) = 1 := div_self hd0
        simpa [hdd, padicBinomSeries_one] using h2
      rw [hr_pow, hℓ_pow, mul_comm]
    have hmul := (hs.hasSum).mul_left (padeClearedCoeff d n h N r ℓ : ℚ_[p])
    rw [show (∑' ν, ((Ring.choose (padeOmega d r + (ℓ : ℚ)) ν : ℚ) : ℚ_[p]) * x ^ ν) =
        padicBinomSeries p (padeOmega d r + (ℓ : ℚ)) x from rfl, hval] at hmul
    simpa [mul_assoc] using hmul
  have hfull_sum :
      HasSum (fun ν =>
        ((padeDenom d n N : ℚ_[p]) * (padeTaylorCoeff d n h N ν : ℚ_[p])) * (-x) ^ ν)
        (∑ r ∈ Finset.range (n + 1),
          (padeQPadic d n h N r p v k : ℚ_[p]) *
            (padicBinomSeries p ((1 : ℚ) / (d : ℚ)) x) ^ r) := by
    have hsum := hasSum_sum fun r hr => hasSum_sum fun ℓ hℓ => hterm_sum r hr ℓ hℓ
    have hrhs :
        (∑ r ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (padeRho h r N),
          (padeClearedCoeff d n h N r ℓ : ℚ_[p]) *
            ((1 + x) ^ ℓ * (padicBinomSeries p ((1 : ℚ) / (d : ℚ)) x) ^ r)) =
        ∑ r ∈ Finset.range (n + 1),
          (padeQPadic d n h N r p v k : ℚ_[p]) *
            (padicBinomSeries p ((1 : ℚ) / (d : ℚ)) x) ^ r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold padeQPadic
      rw [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_one, Int.cast_natCast, x]
      ring
    rw [hrhs] at hsum
    refine hsum.congr_fun fun ν => ?_
    unfold padeTaylorCoeff
    push_cast
    have hsign : (-x) ^ ν = (-1 : ℚ_[p]) ^ ν * x ^ ν := by
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [hsign]
    have hneg1_sq : (-1 : ℚ_[p]) ^ ν * (-1 : ℚ_[p]) ^ ν = 1 := by
      rw [← mul_pow]; norm_num
    have hpull : (padeDenom d n N : ℚ_[p]) * ((-1 : ℚ_[p]) ^ ν *
        ∑ r ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (padeRho h r N),
          (padeCoeff d n h N r ℓ : ℚ_[p]) * ((Ring.choose (padeOmega d r + (ℓ : ℚ)) ν : ℚ) : ℚ_[p])) *
        ((-1 : ℚ_[p]) ^ ν * x ^ ν) =
        (padeDenom d n N : ℚ_[p]) *
        (∑ r ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (padeRho h r N),
          (padeCoeff d n h N r ℓ : ℚ_[p]) * ((Ring.choose (padeOmega d r + (ℓ : ℚ)) ν : ℚ) : ℚ_[p])) *
        x ^ ν := by
      calc _ = ((-1 : ℚ_[p]) ^ ν * (-1 : ℚ_[p]) ^ ν) * ((padeDenom d n N : ℚ_[p]) *
            (∑ r ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (padeRho h r N),
              (padeCoeff d n h N r ℓ : ℚ_[p]) * ((Ring.choose (padeOmega d r + (ℓ : ℚ)) ν : ℚ) : ℚ_[p])) *
            x ^ ν) := by ring
        _ = _ := by rw [hneg1_sq, one_mul]
    rw [hpull, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    rw [Finset.mem_range] at hℓ
    have hc : (padeClearedCoeff d n h N r ℓ : ℚ_[p]) =
        (padeDenom d n N : ℚ_[p]) * (padeCoeff d n h N r ℓ : ℚ_[p]) := by
      have hq := padeClearedCoeff_cast hd hnd hN (Nat.lt_succ_iff.mp hr) hℓ
      have hcast := congrArg (Rat.cast : ℚ → ℚ_[p]) hq
      simpa using hcast
    rw [hc]
    ring
  -- Step 2: Ultrametric bound on every ν-th term
  rw [← hfull_sum.tsum_eq]
  refine padic_norm_tsum_le (by positivity) hfull_sum.summable fun ν => ?_
  by_cases hν : ν < (n + 1) * N
  · have h0 : padeTaylorCoeff d n h N ν = 0 := padeTaylorCoeff_eq_zero hnd hh hν
    simp [h0]
    positivity
  · push Not at hν
    -- Express the ν-th term as (-1)^ν * ∑ r, ∑ ℓ, (D_N c_{h,r,ℓ}) * C(ω_r + ℓ, ν) * (-x)^ν
    have hrew : ((padeDenom d n N : ℚ_[p]) * (padeTaylorCoeff d n h N ν : ℚ_[p])) * (-x) ^ ν =
        ∑ r ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (padeRho h r N),
          (padeClearedCoeff d n h N r ℓ : ℚ_[p]) *
            ((Ring.choose (padeOmega d r + (ℓ : ℚ)) ν : ℚ) : ℚ_[p]) * x ^ ν := by
      unfold padeTaylorCoeff
      push_cast
      have hsign : (-x) ^ ν = (-1 : ℚ_[p]) ^ ν * x ^ ν := by
        rw [neg_eq_neg_one_mul, mul_pow]
      rw [hsign]
      have hneg1_sq : (-1 : ℚ_[p]) ^ ν * (-1 : ℚ_[p]) ^ ν = 1 := by
        rw [← mul_pow]; norm_num
      have hpull : (padeDenom d n N : ℚ_[p]) * ((-1 : ℚ_[p]) ^ ν *
          ∑ r ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (padeRho h r N),
            (padeCoeff d n h N r ℓ : ℚ_[p]) * ((Ring.choose (padeOmega d r + (ℓ : ℚ)) ν : ℚ) : ℚ_[p])) *
          ((-1 : ℚ_[p]) ^ ν * x ^ ν) =
          (padeDenom d n N : ℚ_[p]) *
          (∑ r ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (padeRho h r N),
            (padeCoeff d n h N r ℓ : ℚ_[p]) * ((Ring.choose (padeOmega d r + (ℓ : ℚ)) ν : ℚ) : ℚ_[p])) *
          x ^ ν := by
        calc _ = ((-1 : ℚ_[p]) ^ ν * (-1 : ℚ_[p]) ^ ν) * ((padeDenom d n N : ℚ_[p]) *
              (∑ r ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (padeRho h r N),
                (padeCoeff d n h N r ℓ : ℚ_[p]) * ((Ring.choose (padeOmega d r + (ℓ : ℚ)) ν : ℚ) : ℚ_[p])) *
              x ^ ν) := by ring
          _ = _ := by rw [hneg1_sq, one_mul]
      rw [hpull, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rw [Finset.mem_range] at hℓ
      have hc : (padeClearedCoeff d n h N r ℓ : ℚ_[p]) =
          (padeDenom d n N : ℚ_[p]) * (padeCoeff d n h N r ℓ : ℚ_[p]) := by
        have hq := padeClearedCoeff_cast hd hnd hN (Nat.lt_succ_iff.mp hr) hℓ
        have hcast := congrArg (Rat.cast : ℚ → ℚ_[p]) hq
        simpa using hcast
      rw [hc]
      ring
    rw [hrew]
    refine padic_norm_finset_sum_le _ _ (by positivity) fun r _ => ?_
    refine padic_norm_finset_sum_le _ _ (by positivity) fun ℓ _ => ?_
    rw [mul_assoc, norm_mul]
    have hz1 : ‖(padeClearedCoeff d n h N r ℓ : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one _
    have ha_eq : padeOmega d r + (ℓ : ℚ) = (((r + ℓ * d : ℕ) : ℤ) : ℚ) / (d : ℚ) := by
      unfold padeOmega
      have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hd0]
    have hterm_le : ‖((Ring.choose (padeOmega d r + (ℓ : ℚ)) ν : ℚ) : ℚ_[p]) * x ^ ν‖ ≤
        ((p : ℝ) ^ (1 + padicValNat p d) * (p : ℝ) ^ (-(v : ℤ))) ^ ν := by
      rw [ha_eq]
      exact padicBinomSeries_term_norm_le (by omega : 1 ≤ d) hv hx ((r + ℓ * d : ℕ) : ℤ) ν
    have hratio_le1 : (p : ℝ) ^ (1 + padicValNat p d) * (p : ℝ) ^ (-(v : ℤ)) ≤ 1 :=
      le_trans (padic_ratio_le_inv_p hv) (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le))
    calc ‖(padeClearedCoeff d n h N r ℓ : ℚ_[p])‖ *
          ‖((Ring.choose (padeOmega d r + (ℓ : ℚ)) ν : ℚ) : ℚ_[p]) * x ^ ν‖
        ≤ 1 * ((p : ℝ) ^ (1 + padicValNat p d) * (p : ℝ) ^ (-(v : ℤ))) ^ ν :=
          mul_le_mul hz1 hterm_le (norm_nonneg _) zero_le_one
      _ = ((p : ℝ) ^ (1 + padicValNat p d) * (p : ℝ) ^ (-(v : ℤ))) ^ ν := one_mul _
      _ ≤ ((p : ℝ) ^ (1 + padicValNat p d) * (p : ℝ) ^ (-(v : ℤ))) ^ ((n + 1) * N) :=
          pow_le_pow_of_le_one (by positivity) hratio_le1 hν


/-! ### Subsection 3.5: Determinant Helpers and Proof of Theorem 1.4(i)-(ii) -/

/-- Archimedean constant `c_1(n, m)` from Theorem 1.4(i). -/
noncomputable def c1Arch (n m : ℕ) : ℝ :=
  ((2 : ℝ) * (Nat.factorial n : ℝ) *
    ((2 : ℝ) ^ n * (Nat.factorial n : ℝ) * (m : ℝ)) ^ ((n : ℝ) + 1 / 2))⁻¹

/-- p-adic constant `c_1^{(p)}(n, v)` from Theorem 1.4(ii). -/
noncomputable def c1Padic (p n v : ℕ) : ℝ :=
  ((Nat.factorial (n + 1) : ℝ) *
    ((2 : ℝ) * (Nat.factorial (n + 1) : ℝ) * (p : ℝ) ^ v) ^ ((n : ℝ) + 1 / 2))⁻¹

lemma polyHeight_pos_of_ne_zero {Q : Polynomial ℤ} (hQ0 : Q ≠ 0) : 1 ≤ polyHeight Q := by
  unfold polyHeight
  have hne : Q.support.Nonempty := Polynomial.support_nonempty.mpr hQ0
  rcases hne with ⟨j, hj⟩
  have hcj : Q.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  have h1 : 1 ≤ (Q.coeff j).natAbs := Int.natAbs_pos.mpr hcj
  exact le_trans h1 (Finset.le_sup (f := fun j => (Q.coeff j).natAbs) hj)

lemma coeff_natAbs_le_polyHeight (Q : Polynomial ℤ) (r : ℕ) :
    (Q.coeff r).natAbs ≤ polyHeight Q := by
  by_cases hr : r ∈ Q.support
  · exact Finset.le_sup (f := fun j => (Q.coeff j).natAbs) hr
  · rw [Polynomial.notMem_support_iff.mp hr]
    simp

lemma poly_aeval_eq_fin_sum {R : Type*} [CommRing R] (Q : Polynomial ℤ) {n : ℕ}
    (hQdeg : Q.natDegree ≤ n) (x : R) :
    Polynomial.aeval x Q = ∑ r : Fin (n + 1), (Q.coeff r.val : R) * x ^ r.val := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hQdeg),
      Fin.sum_univ_eq_sum_range (fun r => (Q.coeff r : R) * x ^ r)]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp

/-- If `M₀ ∈ ℤ^{(n+1)×(n+1)}` has `det M₀ ≠ 0` and `v ∈ ℤ^{n+1}` is nonzero, then some row
of `M₀` can be replaced by `v` while keeping the determinant nonzero. -/
lemma exists_updateRow_det_ne_zero {n : ℕ}
    (M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (hdet : M₀.det ≠ 0)
    (v : Fin (n + 1) → ℤ) (hv : v ≠ 0) :
    ∃ h₀ : Fin (n + 1), (M₀.updateRow h₀ v).det ≠ 0 := by
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := M₀.map (Int.castRingHom ℚ)
  set vQ : Fin (n + 1) → ℚ := fun r => (v r : ℚ)
  have hMdet : M.det ≠ 0 := by
    have h := (RingHom.map_det (Int.castRingHom ℚ) M₀).symm
    change M.det = (M₀.det : ℚ) at h
    rw [h]
    exact Int.cast_ne_zero.mpr hdet
  have hMunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet
  set c : Fin (n + 1) → ℚ := Matrix.vecMul vQ M⁻¹
  have hcM : Matrix.vecMul c M = vQ := by
    simp only [c, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hMunit, Matrix.vecMul_one]
  have hvQ_eq : vQ = ∑ h : Fin (n + 1), c h • M h := by
    ext r
    rw [← hcM]
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hc_ne : ∃ h₀ : Fin (n + 1), c h₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv
    ext r
    have hr : vQ r = 0 := by
      rw [hvQ_eq]
      simp [hall]
    exact Int.cast_eq_zero.mp hr
  rcases hc_ne with ⟨h₀, hh₀⟩
  refine ⟨h₀, ?_⟩
  intro h0
  have hQ0 : (M.updateRow h₀ vQ).det = 0 := by
    have hmap : (M₀.updateRow h₀ v).map (Int.castRingHom ℚ) = M.updateRow h₀ vQ := by
      ext h r
      by_cases hh : h = h₀
      · subst hh; simp [vQ]
      · simp [M, hh]
    have h := (RingHom.map_det (Int.castRingHom ℚ) (M₀.updateRow h₀ v)).symm
    change ((M₀.updateRow h₀ v).map (Int.castRingHom ℚ)).det = ((M₀.updateRow h₀ v).det : ℚ) at h
    rw [hmap, h0, Int.cast_zero] at h
    exact h
  have hdet_calc : (M.updateRow h₀ vQ).det = c h₀ * M.det := by
    rw [hvQ_eq, Matrix.det_updateRow_sum, smul_eq_mul]
  rw [hdet_calc] at hQ0
  exact mul_ne_zero hh₀ hMdet hQ0

/-- Lower-triangular column-0 shear matrix `U` with column 0 equal to `(1, η, ..., η^n)`
and `det U = 1`. -/
lemma det_mul_col0_powers {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (η : R) :
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
      Matrix.of fun r j => if j = 0 then η ^ r.val else if r = j then 1 else 0
    (M * U).det = M.det ∧
    (∀ h : Fin (n + 1), (M * U) h 0 = ∑ r : Fin (n + 1), M h r * η ^ r.val) ∧
    (∀ h j : Fin (n + 1), j ≠ 0 → (M * U) h j = M h j) := by
  intro U
  have hU_tri : U.IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp only [U, Matrix.of_apply]
    have hj0 : j ≠ 0 := by intro h; subst h; exact Fin.not_lt_zero i hij'
    have hne : i ≠ j := ne_of_lt hij'
    simp [hj0, hne]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U hU_tri]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [U, Matrix.of_apply]
    split_ifs with hi0
    · subst hi0; simp
    · simp
  refine ⟨by rw [Matrix.det_mul, hU_det, mul_one], ?_, ?_⟩
  · intro h
    simp [Matrix.mul_apply, U]
  · intro h j hj
    simp only [Matrix.mul_apply, U, Matrix.of_apply, hj, ↓reduceIte, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hr; simp [hr]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot

/-- The number of permutations `σ ∈ S_{n+1}` with `σ 0 = h` is `n!`. -/
lemma card_perm_apply_zero_eq {n : ℕ} (h : Fin (n + 1)) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ 0 = h)).card = n.factorial := by
  set S_h := Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ 0 = h)
  set S_0 := Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ 0 = 0)
  have hcard_eq : S_h.card = S_0.card := by
    refine Finset.card_bij (fun σ _ => Equiv.swap h 0 * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [S_h, S_0, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simp [Equiv.Perm.mul_apply, hσ]
    · intro σ₁ _ σ₂ _ heq
      exact mul_left_cancel heq
    · intro τ hτ
      simp only [S_0, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      refine ⟨Equiv.swap h 0 * τ, ?_, by simp [← mul_assoc]⟩
      simp only [S_h, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [Equiv.Perm.mul_apply, hτ]
  rw [hcard_eq]
  -- S_0 has cardinality (n+1)! / (n+1) = n! because the fibers S_h partition S_{n+1} equally
  have hsum : ∑ k : Fin (n + 1),
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ 0 = k)).card =
      (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext σ
      simp
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro σ h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hall_eq : ∀ k : Fin (n + 1),
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ 0 = k)).card = S_0.card := by
    intro k
    refine Finset.card_bij (fun σ _ => Equiv.swap k 0 * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [S_0, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simp [Equiv.Perm.mul_apply, hσ]
    · intro σ₁ _ σ₂ _ heq
      exact mul_left_cancel heq
    · intro τ hτ
      simp only [S_0, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      refine ⟨Equiv.swap k 0 * τ, ?_, by simp [← mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp [Equiv.Perm.mul_apply, hτ]
  simp_rw [hall_eq] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ] at hsum
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) hsum

/-- Key exponent inequality (3.11) / (3.12):
If `C > 0`, `m ≥ C ^ (2 * n^2 + 3 * n)`, and `A = m / C^n`, then
`(C * m) ^ (n * N) ≤ (A ^ N) ^ ((n : ℝ) + 1 / 2)`. -/
lemma pade_exponent_rpow_le {C m : ℝ} {n N : ℕ}
    (hC : 0 < C) (hm : C ^ (2 * n ^ 2 + 3 * n) ≤ m) :
    (C * m) ^ (n * N) ≤ ((m / C ^ n) ^ N) ^ ((n : ℝ) + 1 / 2) := by
  have hm_pos : 0 < m := lt_of_lt_of_le (pow_pos hC _) hm
  have hA_pos : 0 < m / C ^ n := div_pos hm_pos (pow_pos hC n)
  have hbase : ((C * m) ^ n) ^ 2 ≤ (m / C ^ n) ^ (2 * n + 1) := by
    rw [div_pow, le_div_iff₀ (pow_pos (pow_pos hC n) _)]
    have h1 : ((C * m) ^ n) ^ 2 * (C ^ n) ^ (2 * n + 1) = C ^ (2 * n ^ 2 + 3 * n) * m ^ (2 * n) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have hexp : n * 2 + n * (2 * n + 1) = 2 * n ^ 2 + 3 * n := by ring
      calc C ^ (n * 2) * m ^ (n * 2) * C ^ (n * (2 * n + 1))
          = (C ^ (n * 2) * C ^ (n * (2 * n + 1))) * m ^ (2 * n) := by rw [mul_comm n 2]; ring
        _ = C ^ (n * 2 + n * (2 * n + 1)) * m ^ (2 * n) := by rw [← pow_add]
        _ = C ^ (2 * n ^ 2 + 3 * n) * m ^ (2 * n) := by rw [hexp]
    rw [h1, pow_succ' m (2 * n)]
    exact mul_le_mul_of_nonneg_right hm (pow_nonneg hm_pos.le (2 * n))
  have hpowN : (((C * m) ^ n) ^ 2) ^ N ≤ ((m / C ^ n) ^ (2 * n + 1)) ^ N :=
    pow_le_pow_left₀ (by positivity) hbase N
  have hrpow := Real.rpow_le_rpow (by positivity) hpowN (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
  have hlhs : ((((C * m) ^ n) ^ 2) ^ N) ^ ((1 : ℝ) / 2) = (C * m) ^ (n * N) := by
    rw [← pow_mul, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hexp : ((n * (2 * N) : ℕ) : ℝ) * ((1 : ℝ) / 2) = ((n * N : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_natCast]
  have hrhs : (((m / C ^ n) ^ (2 * n + 1)) ^ N) ^ ((1 : ℝ) / 2) =
      ((m / C ^ n) ^ N) ^ ((n : ℝ) + 1 / 2) := by
    rw [← pow_mul, mul_comm (2 * n + 1) N, pow_mul, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast; ring
  rw [← hlhs, ← hrhs]
  exact hrpow

/-- Existence of minimal `N ≥ 1` such that `K ≤ A ^ N` and `A ^ N < A * K` when `1 < A` and `1 < K`. -/
lemma exists_minimal_pow_ge {A K : ℝ} (hA : 1 < A) (hK : 1 < K) :
    ∃ N : ℕ, 1 ≤ N ∧ K ≤ A ^ N ∧ A ^ N < A * K := by
  have hex : ∃ N : ℕ, K ≤ A ^ N := by
    rcases exists_nat_gt (K / (A - 1)) with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    have hA1 : 0 < A - 1 := by linarith
    have hbern : 1 + (N : ℝ) * (A - 1) ≤ A ^ N := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ A - 1 by linarith) N
      simpa using h
    have hKN : K < (N : ℝ) * (A - 1) := (div_lt_iff₀ hA1).mp hN
    linarith
  classical
  set N := Nat.find hex
  have hN_spec : K ≤ A ^ N := Nat.find_spec hex
  have hN1 : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, pow_zero] at hN_spec
    linarith
  have hprev : A ^ (N - 1) < K := by
    by_contra hge
    push Not at hge
    have := Nat.find_min hex (show N - 1 < N by omega)
    exact this hge
  refine ⟨N, hN1, hN_spec, ?_⟩
  have hpow : A ^ N = A * A ^ (N - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hN1]
  rw [hpow]
  exact mul_lt_mul_of_pos_left hprev (by linarith)

/-- Product formula for a nonzero integer `z ∈ ℤ`: `1 ≤ |z| * ‖(z : ℚ_[p])‖`. -/
lemma int_arch_mul_padic_ge_one {p : ℕ} [Fact p.Prime] {z : ℤ} (hz : z ≠ 0) :
    1 ≤ |(z : ℝ)| * ‖(z : ℚ_[p])‖ := by
  have hp : p.Prime := Fact.out
  have hz_nat : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have hnorm_eq : ‖(z : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValNat p z.natAbs : ℤ)) := by
    have h1 : ‖(z : ℚ_[p])‖ = ‖((z.natAbs : ℕ) : ℚ_[p])‖ := by
      rcases Int.natAbs_eq z with h | h
      · have hc : (z : ℚ_[p]) = ((z.natAbs : ℕ) : ℚ_[p]) := by
          rw [← Int.cast_natCast, ← h]
        rw [hc]
      · have hc : (z : ℚ_[p]) = -((z.natAbs : ℕ) : ℚ_[p]) := by
          rw [← Int.cast_natCast, ← Int.cast_neg, ← h]
        rw [hc, norm_neg]
    rw [h1, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hz_nat), Padic.valuation_natCast]
  have hdvd : p ^ padicValNat p z.natAbs ∣ z.natAbs := pow_padicValNat_dvd
  have hle : (p : ℝ) ^ padicValNat p z.natAbs ≤ |(z : ℝ)| := by
    have h1 : (p ^ padicValNat p z.natAbs : ℝ) ≤ (z.natAbs : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hz_nat) hdvd
    have h2 : |(z : ℝ)| = (z.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [h2]; exact h1
  rw [hnorm_eq, zpow_neg, zpow_natCast]
  have hpos : (0 : ℝ) < (p : ℝ) ^ padicValNat p z.natAbs := pow_pos (by exact_mod_cast hp.pos) _
  calc (1 : ℝ) = (p : ℝ) ^ padicValNat p z.natAbs * ((p : ℝ) ^ padicValNat p z.natAbs)⁻¹ :=
        (mul_inv_cancel₀ hpos.ne').symm
    _ ≤ |(z : ℝ)| * ((p : ℝ) ^ padicValNat p z.natAbs)⁻¹ :=
        mul_le_mul_of_nonneg_right hle (by positivity)

/-- **Theorem 1.4(i) (Archimedean linear independence measure)**:
For `d ≥ 2`, `1 ≤ n < d`, `m ≥ C(n, d)^(2n^2 + 3n)`, and any nonzero `Q ∈ ℤ[Y]` of degree `≤ n`,
`|Q((1 + 1/m)^(1/d))| ≥ c_1(n, m) * H(Q)^{-(n + 1/2)}`. -/
theorem theorem_1_4_arch (d n m : ℕ) (hd : 2 ≤ d) (hn1 : 1 ≤ n) (hnd : n < d)
    (hm : padeC n d ^ (2 * n ^ 2 + 3 * n) ≤ (m : ℝ))
    (Q : Polynomial ℤ) (hQ0 : Q ≠ 0) (hQdeg : Q.natDegree ≤ n) :
    c1Arch n m * (polyHeight Q : ℝ) ^ (-((n : ℝ) + 1 / 2)) ≤
      |Polynomial.aeval ((1 + (1 : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / (d : ℝ))) Q| := by
  set C : ℝ := padeC n d
  set η : ℝ := (1 + (1 : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / (d : ℝ))
  set L : ℝ := Polynomial.aeval η Q
  set H : ℝ := (polyHeight Q : ℝ)
  set A : ℝ := (m : ℝ) / C ^ n
  have hC2 : 2 < C := padeC_gt_two hd hn1
  have hC_pos : 0 < C := by linarith
  have hm_ge_C5 : C ^ 5 ≤ (m : ℝ) := by
    have hexp : 5 ≤ 2 * n ^ 2 + 3 * n := by nlinarith
    exact le_trans (pow_le_pow_right₀ (by linarith) hexp) hm
  have hm2 : 2 ≤ m := by
    have : (2 : ℝ) < (m : ℝ) := by
      have : (2 : ℝ) < C ^ 5 := by
        calc (2 : ℝ) < C := hC2
          _ = C ^ 1 := (pow_one C).symm
          _ ≤ C ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    exact_mod_cast this.le
  have hA2 : 2 < A := by
    dsimp only [A]
    rw [lt_div_iff₀ (pow_pos hC_pos n)]
    have hexp : n + 1 ≤ 2 * n ^ 2 + 3 * n := by nlinarith
    calc 2 * C ^ n < C * C ^ n := mul_lt_mul_of_pos_right hC2 (pow_pos hC_pos n)
      _ = C ^ (n + 1) := (pow_succ' C n).symm
      _ ≤ C ^ (2 * n ^ 2 + 3 * n) := pow_le_pow_right₀ (by linarith) hexp
      _ ≤ (m : ℝ) := hm
  have hA_lt_m : A < (m : ℝ) := by
    dsimp only [A]
    rw [div_lt_iff₀ (pow_pos hC_pos n)]
    have hCn1 : 1 < C ^ n := one_lt_pow₀ (by linarith) (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    nlinarith
  have hH1 : 1 ≤ H := by dsimp only [H]; exact_mod_cast polyHeight_pos_of_ne_zero hQ0
  set K : ℝ := 2 * (n : ℝ) * (n.factorial : ℝ) * H
  have hK1 : 1 < K := by
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hnf : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hprod1 : (1 : ℝ) ≤ (n : ℝ) * (n.factorial : ℝ) := by nlinarith
    have : 2 ≤ K := by
      dsimp only [K]; nlinarith
    linarith
  rcases exists_minimal_pow_ge (by linarith : 1 < A) hK1 with ⟨N, hN1, hAN_ge, hAN_lt⟩
  -- Build integer matrix M₀ from Proposition 3.3 and replace row h₀ by coefficients of Q
  set M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.of fun h r => padeQArch d n h.val N r.val m
  have hM₀_det : M₀.det ≠ 0 := padeQArch_det_ne_zero hd hnd hN1 (by omega)
  set v : Fin (n + 1) → ℤ := fun r => Q.coeff r.val
  have hv_ne : v ≠ 0 := by
    intro h0
    apply hQ0
    ext k
    by_cases hk : k ≤ n
    · exact congrFun h0 ⟨k, Nat.lt_succ_of_le hk⟩
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rcases exists_updateRow_det_ne_zero M₀ hM₀_det v hv_ne with ⟨h₀, hMdet_ne⟩
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := M₀.updateRow h₀ v
  have hdet_ge1 : (1 : ℝ) ≤ |(M.det : ℝ)| := by
    have : (1 : ℤ) ≤ |M.det| := Int.one_le_abs hMdet_ne
    rw [← Int.cast_abs]; exact_mod_cast this
  -- Pass to ℝ and apply column-0 shear
  set MR : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := M.map (Int.castRingHom ℝ)
  have hMR_det : MR.det = (M.det : ℝ) := by
    have h := RingHom.map_det (Int.castRingHom ℝ) M
    exact h.symm
  obtain ⟨hMU_det, hMU_col0, hMU_other⟩ := det_mul_col0_powers MR η
  set U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun r j => if j = 0 then η ^ r.val else if r = j then 1 else 0
  have hcol0_h₀ : (MR * U) h₀ 0 = L := by
    rw [hMU_col0 h₀]
    dsimp only [L]
    rw [poly_aeval_eq_fin_sum Q hQdeg η]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [MR, M, v]
  have hcol0_ne : ∀ h : Fin (n + 1), h ≠ h₀ → (MR * U) h 0 = padeRArch d n h.val N m := by
    intro h hh
    rw [hMU_col0 h]
    unfold padeRArch
    have hsum : ∑ r : Fin (n + 1), MR h r * η ^ r.val =
        ∑ r : Fin (n + 1), (padeQArch d n h.val N r.val m : ℝ) * η ^ r.val :=
      Finset.sum_congr rfl fun r _ => by simp [MR, M, M₀, hh]
    rw [hsum, Fin.sum_univ_eq_sum_range (fun r => (padeQArch d n h.val N r m : ℝ) * η ^ r)]
  -- Bound |det(MR * U)| via Leibniz expansion grouped by σ 0
  have hdet_upper : |(MR * U).det| ≤
      (n.factorial : ℝ) * |L| * (C * (m : ℝ)) ^ (n * N) +
        (n : ℝ) * (n.factorial : ℝ) * H * A ^ (-(N : ℤ)) := by
    rw [Matrix.det_apply]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm_le : ∀ σ : Equiv.Perm (Fin (n + 1)),
        |Equiv.Perm.sign σ • ∏ j : Fin (n + 1), (MR * U) (σ j) j| ≤
        if σ 0 = h₀ then |L| * (C * (m : ℝ)) ^ (n * N)
        else H * (C * (m : ℝ)) ^ ((n - 1) * N) * (C * ((m : ℝ) ^ (-(n : ℤ)))) ^ N := by
      intro σ
      rw [Units.smul_def, zsmul_eq_mul, abs_mul]
      have hsign1 : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign1, one_mul, Finset.abs_prod,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1)))]
      have hQ_bound : ∀ h j : Fin (n + 1), h ≠ h₀ → j ≠ 0 →
          |(MR * U) h j| ≤ (C * (m : ℝ)) ^ N := by
        intro h j hh hj
        rw [hMU_other h j hj]
        simp only [MR, Matrix.map_apply, Int.coe_castRingHom, M, Matrix.updateRow_ne hh,
          M₀, Matrix.of_apply]
        exact padeQArch_abs_le hd hnd hN1 (Nat.lt_succ_iff.mp j.isLt) (by omega)
      have hH_bound : ∀ j : Fin (n + 1), j ≠ 0 → |(MR * U) h₀ j| ≤ H := by
        intro j hj
        rw [hMU_other h₀ j hj]
        simp only [MR, Matrix.map_apply, Int.coe_castRingHom, M, Matrix.updateRow_self, v]
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        dsimp only [H]; exact_mod_cast coeff_natAbs_le_polyHeight Q j.val
      by_cases hσ0 : σ 0 = h₀
      · simp only [hσ0, ↓reduceIte, hcol0_h₀]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg L)
        have hcard : (Finset.univ.erase (0 : Fin (n + 1))).card = n := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        have hle : ∏ j ∈ Finset.univ.erase (0 : Fin (n + 1)), |(MR * U) (σ j) j| ≤
            ∏ _j ∈ Finset.univ.erase (0 : Fin (n + 1)), (C * (m : ℝ)) ^ N := by
          gcongr with j hj
          rw [Finset.mem_erase] at hj
          exact hQ_bound (σ j) j (fun heq => hj.1 (σ.injective (heq.trans hσ0.symm))) hj.1
        rw [Finset.prod_const, hcard, ← pow_mul, mul_comm N n] at hle
        exact hle
      · simp only [hσ0, ↓reduceIte]
        have hR_le : |(MR * U) (σ 0) 0| ≤ (C * ((m : ℝ) ^ (-(n : ℤ)))) ^ N := by
          rw [hcol0_ne (σ 0) hσ0]
          exact padeRArch_abs_le hd hn1 hnd (Nat.lt_succ_iff.mp (σ 0).isLt) hN1 hm2
        set j₀ : Fin (n + 1) := σ.symm h₀
        have hj₀_ne : j₀ ≠ 0 := by
          intro h; apply hσ0
          have : σ j₀ = h₀ := σ.apply_symm_apply h₀
          rwa [h] at this
        have hj₀_mem : j₀ ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
          Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ hj₀_mem]
        have hj₀_bound : |(MR * U) (σ j₀) j₀| ≤ H := by
          have : σ j₀ = h₀ := σ.apply_symm_apply h₀
          rw [this]
          exact hH_bound j₀ hj₀_ne
        have hrest_card : ((Finset.univ.erase (0 : Fin (n + 1))).erase j₀).card = n - 1 := by
          rw [Finset.card_erase_of_mem hj₀_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin]
          omega
        have hrest_le :
            ∏ j ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j₀, |(MR * U) (σ j) j| ≤
              (C * (m : ℝ)) ^ ((n - 1) * N) := by
          have hle : ∏ j ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j₀, |(MR * U) (σ j) j| ≤
              ∏ _j ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j₀, (C * (m : ℝ)) ^ N := by
            gcongr with j hj
            rw [Finset.mem_erase, Finset.mem_erase] at hj
            refine hQ_bound (σ j) j ?_ hj.2.1
            intro heq
            apply hj.1
            exact σ.injective (heq.trans (σ.apply_symm_apply h₀).symm)
          rw [Finset.prod_const, hrest_card, ← pow_mul, mul_comm N (n - 1)] at hle
          exact hle
        calc |(MR * U) (σ 0) 0| *
              (|(MR * U) (σ j₀) j₀| *
                ∏ j ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j₀, |(MR * U) (σ j) j|)
            ≤ (C * ((m : ℝ) ^ (-(n : ℤ)))) ^ N * (H * (C * (m : ℝ)) ^ ((n - 1) * N)) :=
              mul_le_mul hR_le (mul_le_mul hj₀_bound hrest_le (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = H * (C * (m : ℝ)) ^ ((n - 1) * N) * (C * ((m : ℝ) ^ (-(n : ℤ)))) ^ N := by ring
    -- Sum over σ grouped by σ 0 = h₀ vs σ 0 ≠ h₀
    have hsplit_sum :
        ∑ σ : Equiv.Perm (Fin (n + 1)),
          (if σ 0 = h₀ then |L| * (C * (m : ℝ)) ^ (n * N)
           else H * (C * (m : ℝ)) ^ ((n - 1) * N) * (C * ((m : ℝ) ^ (-(n : ℤ)))) ^ N) =
        (n.factorial : ℝ) * |L| * (C * (m : ℝ)) ^ (n * N) +
          (n : ℝ) * (n.factorial : ℝ) * H * (C * (m : ℝ)) ^ ((n - 1) * N) *
            (C * ((m : ℝ) ^ (-(n : ℤ)))) ^ N := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hc1 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ 0 = h₀)).card = n.factorial :=
        card_perm_apply_zero_eq h₀
      have hc2 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => ¬ σ 0 = h₀)).card = n * n.factorial := by
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Equiv.Perm (Fin (n + 1))))) (p := fun σ => σ 0 = h₀)
        rw [hc1, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ] at htot
        have : (n + 1) * n.factorial = n.factorial + n * n.factorial := by ring
        omega
      rw [hc1, hc2]
      push_cast
      ring
    have hAN_eq : (C * (m : ℝ)) ^ ((n - 1) * N) * (C * ((m : ℝ) ^ (-(n : ℤ)))) ^ N = A ^ (-(N : ℤ)) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      rw [zpow_neg A, zpow_natCast A]
      dsimp only [A]
      rw [div_pow, inv_div, mul_pow, mul_pow,
          zpow_neg, zpow_natCast, inv_pow, ← pow_mul, ← pow_mul]
      have hCn : C ^ ((n - 1) * N) * C ^ N = C ^ (n * N) := by
        rw [← pow_add]; congr 1
        cases n with
        | zero => omega
        | succ k => simp; ring
      have hmn : (m : ℝ) ^ ((n - 1) * N) * ((m : ℝ) ^ (n * N))⁻¹ = ((m : ℝ) ^ N)⁻¹ := by
        have h1 : (m : ℝ) ^ (n * N) = (m : ℝ) ^ ((n - 1) * N) * (m : ℝ) ^ N := by
          rw [← pow_add]; congr 1
          cases n with
          | zero => omega
          | succ k => simp; ring
        rw [h1, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hm_pos.ne'), one_mul]
      calc C ^ ((n - 1) * N) * (m : ℝ) ^ ((n - 1) * N) * (C ^ N * ((m : ℝ) ^ (n * N))⁻¹)
          = (C ^ ((n - 1) * N) * C ^ N) * ((m : ℝ) ^ ((n - 1) * N) * ((m : ℝ) ^ (n * N))⁻¹) := by ring
        _ = C ^ (n * N) * ((m : ℝ) ^ N)⁻¹ := by rw [hCn, hmn]
        _ = C ^ (n * N) / (m : ℝ) ^ N := (div_eq_mul_inv _ _).symm
    calc ∑ σ : Equiv.Perm (Fin (n + 1)), |Equiv.Perm.sign σ • ∏ j : Fin (n + 1), (MR * U) (σ j) j|
        ≤ ∑ σ : Equiv.Perm (Fin (n + 1)),
            (if σ 0 = h₀ then |L| * (C * (m : ℝ)) ^ (n * N)
             else H * (C * (m : ℝ)) ^ ((n - 1) * N) * (C * ((m : ℝ) ^ (-(n : ℤ)))) ^ N) :=
          Finset.sum_le_sum fun σ _ => hterm_le σ
      _ = (n.factorial : ℝ) * |L| * (C * (m : ℝ)) ^ (n * N) +
            (n : ℝ) * (n.factorial : ℝ) * H *
              ((C * (m : ℝ)) ^ ((n - 1) * N) * (C * ((m : ℝ) ^ (-(n : ℤ)))) ^ N) := by
          rw [hsplit_sum]; ring
      _ = (n.factorial : ℝ) * |L| * (C * (m : ℝ)) ^ (n * N) +
            (n : ℝ) * (n.factorial : ℝ) * H * A ^ (-(N : ℤ)) := by rw [hAN_eq]
  -- Conclude from 1 ≤ |det| ≤ n! |L| (Cm)^(nN) + 1/2
  rw [hMU_det, hMR_det] at hdet_upper
  have hsecond : (n : ℝ) * (n.factorial : ℝ) * H * A ^ (-(N : ℤ)) ≤ 1 / 2 := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos (by linarith) N) (by norm_num)]
    linarith [hAN_ge]
  have hhalf : (1 : ℝ) / 2 ≤ (n.factorial : ℝ) * |L| * (C * (m : ℝ)) ^ (n * N) := by linarith
  -- Bound (Cm)^(nN) ≤ (A^N)^(n + 1/2) ≤ (2^n * n! * m * H)^(n + 1/2)
  have hCm_bound : (C * (m : ℝ)) ^ (n * N) ≤
      ((2 : ℝ) ^ n * (n.factorial : ℝ) * (m : ℝ)) ^ ((n : ℝ) + 1 / 2) * H ^ ((n : ℝ) + 1 / 2) := by
    have h1 := pade_exponent_rpow_le hC_pos hm (N := N)
    have h2 : A ^ N ≤ (2 : ℝ) ^ n * (n.factorial : ℝ) * (m : ℝ) * H := by
      have h2n : 2 * (n : ℝ) ≤ (2 : ℝ) ^ n := by
        have hnat : 2 * n ≤ 2 ^ n := by
          clear * - hn1
          induction n with
          | zero => omega
          | succ k ih =>
            by_cases hk : k = 0
            · subst hk; norm_num
            · have := ih (by omega)
              have h2k : 2 ≤ 2 ^ k := by
                have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 1 ≤ k by omega)
                simpa using this
              have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
              omega
        exact_mod_cast hnat
      calc A ^ N ≤ A * K := hAN_lt.le
        _ ≤ (m : ℝ) * K := mul_le_mul_of_nonneg_right hA_lt_m.le (by positivity)
        _ = (2 * (n : ℝ)) * ((n.factorial : ℝ) * (m : ℝ) * H) := by dsimp only [K]; ring
        _ ≤ (2 : ℝ) ^ n * ((n.factorial : ℝ) * (m : ℝ) * H) :=
            mul_le_mul_of_nonneg_right h2n (by positivity)
        _ = (2 : ℝ) ^ n * (n.factorial : ℝ) * (m : ℝ) * H := by ring
    calc (C * (m : ℝ)) ^ (n * N) ≤ (A ^ N) ^ ((n : ℝ) + 1 / 2) := h1
      _ ≤ ((2 : ℝ) ^ n * (n.factorial : ℝ) * (m : ℝ) * H) ^ ((n : ℝ) + 1 / 2) :=
          Real.rpow_le_rpow (by positivity) h2 (by positivity)
      _ = ((2 : ℝ) ^ n * (n.factorial : ℝ) * (m : ℝ)) ^ ((n : ℝ) + 1 / 2) * H ^ ((n : ℝ) + 1 / 2) :=
          Real.mul_rpow (by positivity) (by positivity)
  have hden_pos : 0 < (2 : ℝ) * (n.factorial : ℝ) *
      ((2 : ℝ) ^ n * (n.factorial : ℝ) * (m : ℝ)) ^ ((n : ℝ) + 1 / 2) * H ^ ((n : ℝ) + 1 / 2) := by
    positivity
  unfold c1Arch
  rw [Real.rpow_neg (by positivity), ← mul_inv, inv_le_iff_one_le_mul₀' hden_pos]
  calc (1 : ℝ) ≤ 2 * ((n.factorial : ℝ) * |L| * (C * (m : ℝ)) ^ (n * N)) := by linarith
    _ = (2 * (n.factorial : ℝ) * (C * (m : ℝ)) ^ (n * N)) * |L| := by ring
    _ ≤ (2 * (n.factorial : ℝ) *
          (((2 : ℝ) ^ n * (n.factorial : ℝ) * (m : ℝ)) ^ ((n : ℝ) + 1 / 2) * H ^ ((n : ℝ) + 1 / 2))) * |L| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCm_bound (by positivity)) (abs_nonneg L)
    _ = ((2 : ℝ) * (n.factorial : ℝ) *
          ((2 : ℝ) ^ n * (n.factorial : ℝ) * (m : ℝ)) ^ ((n : ℝ) + 1 / 2) * H ^ ((n : ℝ) + 1 / 2)) * |L| := by
        ring

/-- **Theorem 1.4(ii) (p-adic linear independence measure)**:
For prime `p`, `d ≥ 2`, `1 ≤ n < d`, `p^v ≥ B_p(n, d)^(2n^2 + 3n)`, `1 ≤ k ≤ ℓ^2 - 1`,
`η ∈ ℤ_[p]` with `η^d = 1 + k p^v` and `‖η - 1‖ ≤ p⁻¹`, and any nonzero `Q ∈ ℤ[Y]` of degree `≤ n`,
`‖Q(η)‖ ≥ c_1^{(p)}(n, v) * H(Q)^{-(n + 3/2)}`. -/
theorem theorem_1_4_padic (p : ℕ) [Fact p.Prime] (d n v k : ℕ)
    (hd : 2 ≤ d) (hn1 : 1 ≤ n) (hnd : n < d) (hv : 1 ≤ v)
    (hvp : padeBp p n d ^ (2 * n ^ 2 + 3 * n) ≤ (p : ℝ) ^ v)
    (hk1 : 1 ≤ k) (hk2 : k ≤ (if p = 2 then 3 else 2) ^ 2 - 1)
    (η : ℤ_[p]) (hη_pow : η ^ d = 1 + (k : ℤ_[p]) * (p : ℤ_[p]) ^ v)
    (hη_close : ‖((η : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ (p : ℝ)⁻¹)
    (Q : Polynomial ℤ) (hQ0 : Q ≠ 0) (hQdeg : Q.natDegree ≤ n) :
    c1Padic p n v * (polyHeight Q : ℝ) ^ (-((n : ℝ) + 3 / 2)) ≤
      ‖Polynomial.aeval ((η : ℤ_[p]) : ℚ_[p]) Q‖ := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  set B : ℝ := padeBp p n d
  set Cp : ℝ := padeCp n d
  have hCp_gt2 : 2 < Cp := by
    unfold Cp padeCp
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have h1 : (1 : ℝ) ≤ 64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d := by
      have : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
      have : (1 : ℝ) ≤ (256 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      nlinarith
    have h2 : (1 : ℝ) ≤ (64 * (d : ℝ) ^ 3 * (256 : ℝ) ^ d) ^ n := one_le_pow₀ h1
    linarith
  have hB_eq : B = Cp * (p : ℝ) ^ (2 * (1 + padicValNat p d)) := rfl
  have hB_gt2 : 2 < B := by
    rw [hB_eq]
    have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ (2 * (1 + padicValNat p d)) := one_le_pow₀ hp1.le
    nlinarith
  have hB_pos : 0 < B := by linarith
  -- Deduce v ≥ padicValNat p d + 2 from p^v ≥ B^(2n^2 + 3n) ≥ B^5 > p^(10*(1 + v_p(d)))
  have hv_ge : padicValNat p d + 2 ≤ v := by
    have hexp5 : 5 ≤ 2 * n ^ 2 + 3 * n := by nlinarith
    have hB_gt_p : (p : ℝ) ^ (2 * (1 + padicValNat p d)) < B := by
      rw [hB_eq]
      have : (0 : ℝ) < (p : ℝ) ^ (2 * (1 + padicValNat p d)) := by positivity
      nlinarith
    have hpow_lt : (p : ℝ) ^ (padicValNat p d + 2) < (p : ℝ) ^ v := by
      calc (p : ℝ) ^ (padicValNat p d + 2)
          ≤ (p : ℝ) ^ (5 * (2 * (1 + padicValNat p d))) :=
            pow_le_pow_right₀ hp1.le (by omega)
        _ = ((p : ℝ) ^ (2 * (1 + padicValNat p d))) ^ 5 := by rw [← pow_mul, mul_comm]
        _ < B ^ 5 := pow_lt_pow_left₀ hB_gt_p (by positivity) (by norm_num)
        _ ≤ B ^ (2 * n ^ 2 + 3 * n) := pow_le_pow_right₀ (by linarith) hexp5
        _ ≤ (p : ℝ) ^ v := hvp
    have hlt_nat : padicValNat p d + 2 < v := by
      by_contra hle
      push Not at hle
      have := pow_le_pow_right₀ hp1.le hle
      linarith
    omega
  -- Reduce η to the canonical binomial series root η_s (handling η = -η_s via Q(-Y))
  set x : ℚ_[p] := (k : ℚ_[p]) * (p : ℚ_[p]) ^ v
  have hx : ‖x‖ ≤ (p : ℝ) ^ (-(v : ℤ)) := by
    simp only [x, norm_mul, Padic.norm_p_pow]
    have hk_le1 : ‖(k : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) (k : ℤ)
    calc ‖(k : ℚ_[p])‖ * (p : ℝ) ^ (-(v : ℤ)) ≤ 1 * (p : ℝ) ^ (-(v : ℤ)) :=
          mul_le_mul_of_nonneg_right hk_le1 (by positivity)
      _ = (p : ℝ) ^ (-(v : ℤ)) := one_mul _
  set η_s : ℚ_[p] := padicBinomSeries p ((1 : ℚ) / (d : ℚ)) x
  have hηs_pow : η_s ^ d = 1 + x := padicBinomSeries_pow_d (by omega : 1 ≤ d) hv_ge hx
  have hηs_close : ‖η_s - 1‖ ≤ (p : ℝ)⁻¹ :=
    padicBinomSeries_sub_one_norm_le (by omega : 1 ≤ d) hv_ge hx 1
  have hη_pow_Q : ((η : ℤ_[p]) : ℚ_[p]) ^ d = 1 + x := by
    have hcast := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hη_pow
    simpa [x] using hcast
  have hsign_cases : ((η : ℤ_[p]) : ℚ_[p]) = η_s ∨ ((η : ℤ_[p]) : ℚ_[p]) = -η_s :=
    padic_root_eq_or_neg (by omega : 1 ≤ d) (hη_pow_Q.trans hηs_pow.symm) hη_close hηs_close
  -- Suffices to prove the bound for any nonzero Q' of degree ≤ n evaluated at η_s
  suffices hmain : ∀ Q' : Polynomial ℤ, Q' ≠ 0 → Q'.natDegree ≤ n →
      c1Padic p n v * (polyHeight Q' : ℝ) ^ (-((n : ℝ) + 3 / 2)) ≤
        ‖Polynomial.aeval η_s Q'‖ by
    rcases hsign_cases with hpos | hneg
    · rw [hpos]; exact hmain Q hQ0 hQdeg
    · rw [hneg]
      set Q' : Polynomial ℤ := Q.comp (-Polynomial.X)
      have hQ'_eval : Polynomial.aeval (-η_s) Q = Polynomial.aeval η_s Q' := by
        simp [Q', Polynomial.aeval_comp]
      have hQ'_coeff : ∀ r : ℕ, Q'.coeff r = (-1 : ℤ) ^ r * Q.coeff r := by
        intro r
        have hsum : Q = ∑ i ∈ Finset.range (max (Q.natDegree + 1) (r + 1)),
            Polynomial.C (Q.coeff i) * Polynomial.X ^ i :=
          Polynomial.as_sum_range_C_mul_X_pow' Q (by omega)
        conv_lhs => rw [show Q' = Q.comp (-Polynomial.X) from rfl, hsum]
        rw [Polynomial.sum_comp]
        simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
          Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
        rw [Finset.sum_eq_single r]
        · have hnegX : ((-Polynomial.X : Polynomial ℤ) ^ r).coeff r = (-1 : ℤ) ^ r := by
            rw [neg_eq_neg_one_mul, mul_pow,
                show (-1 : Polynomial ℤ) ^ r = Polynomial.C ((-1 : ℤ) ^ r) by simp,
                Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
          rw [hnegX, mul_comm]
        · intro i hi hne
          rw [neg_eq_neg_one_mul, mul_pow,
              show (-1 : Polynomial ℤ) ^ i = Polynomial.C ((-1 : ℤ) ^ i) by simp,
              Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          simp [Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      have hQ'_ne : Q' ≠ 0 := by
        intro h0; apply hQ0; ext r
        have hr := congrArg (fun P => P.coeff r) h0
        rw [hQ'_coeff, Polynomial.coeff_zero] at hr
        exact (mul_eq_zero.mp hr).resolve_left (pow_ne_zero r (by norm_num))
      have hQ'_deg : Q'.natDegree ≤ n := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr => ?_
        rw [hQ'_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      have hQ'_H : polyHeight Q' = polyHeight Q := by
        unfold polyHeight
        have hsupp : Q'.support = Q.support := by
          ext r
          simp [Polynomial.mem_support_iff, hQ'_coeff]
        rw [hsupp]
        refine Finset.sup_congr rfl fun r _ => ?_
        rw [hQ'_coeff, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
            one_pow, one_mul]
      rw [hQ'_eval, ← hQ'_H]
      exact hmain Q' hQ'_ne hQ'_deg
  -- Main proof for Q evaluated at η_s
  intro Q' hQ'0 hQ'deg
  set L : ℚ_[p] := Polynomial.aeval η_s Q'
  set H : ℝ := (polyHeight Q' : ℝ)
  set Ap : ℝ := (p : ℝ) ^ v / B ^ n
  have hAp2 : 2 < Ap := by
    dsimp only [Ap]
    rw [lt_div_iff₀ (pow_pos hB_pos n)]
    have hexp : n + 1 ≤ 2 * n ^ 2 + 3 * n := by nlinarith
    calc 2 * B ^ n < B * B ^ n := mul_lt_mul_of_pos_right hB_gt2 (pow_pos hB_pos n)
      _ = B ^ (n + 1) := (pow_succ' B n).symm
      _ ≤ B ^ (2 * n ^ 2 + 3 * n) := pow_le_pow_right₀ (by linarith) hexp
      _ ≤ (p : ℝ) ^ v := hvp
  have hAp_lt_pv : Ap < (p : ℝ) ^ v := by
    dsimp only [Ap]
    rw [div_lt_iff₀ (pow_pos hB_pos n)]
    have hBn1 : 1 < B ^ n := one_lt_pow₀ (by linarith) (by omega)
    have hpv_pos : (0 : ℝ) < (p : ℝ) ^ v := by positivity
    nlinarith
  have hH1 : 1 ≤ H := by dsimp only [H]; exact_mod_cast polyHeight_pos_of_ne_zero hQ'0
  set K : ℝ := 2 * ((n + 1).factorial : ℝ) * H
  have hK1 : 1 < K := by
    have hnf : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
    have : 2 ≤ K := by dsimp only [K]; nlinarith
    linarith
  rcases exists_minimal_pow_ge (by linarith : 1 < Ap) hK1 with ⟨N, hN1, hAN_ge, hAN_lt⟩
  have hk8 : k ≤ 8 := by
    split_ifs at hk2 <;> omega
  -- Build integer matrix M₀ from Proposition 3.4 and replace row h₀ by coefficients of Q'
  set M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.of fun h r => padeQPadic d n h.val N r.val p v k
  have hM₀_det : M₀.det ≠ 0 := padeQPadic_det_ne_zero (p := p) hd hnd hN1 hk1
  set vec : Fin (n + 1) → ℤ := fun r => Q'.coeff r.val
  have hvec_ne : vec ≠ 0 := by
    intro h0; apply hQ'0; ext r
    by_cases hr : r ≤ n
    · exact congrFun h0 ⟨r, Nat.lt_succ_of_le hr⟩
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rcases exists_updateRow_det_ne_zero M₀ hM₀_det vec hvec_ne with ⟨h₀, hMdet_ne⟩
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := M₀.updateRow h₀ vec
  have hprod_formula : 1 ≤ |(M.det : ℝ)| * ‖(M.det : ℚ_[p])‖ :=
    int_arch_mul_padic_ge_one hMdet_ne
  -- Archimedean upper bound on |det M| ≤ (n+1)! * H * (Cp * p^v)^(n*N)
  have hdet_arch : |(M.det : ℝ)| ≤ ((n + 1).factorial : ℝ) * H * (Cp * (p : ℝ) ^ v) ^ (n * N) := by
    rw [Matrix.det_apply, Int.cast_sum]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ σ : Equiv.Perm (Fin (n + 1)),
        |((Equiv.Perm.sign σ • ∏ j : Fin (n + 1), M (σ j) j : ℤ) : ℝ)| ≤
          H * (Cp * (p : ℝ) ^ v) ^ (n * N) := by
      intro σ
      have hsign_abs : |((Equiv.Perm.sign σ • ∏ j : Fin (n + 1), M (σ j) j : ℤ) : ℝ)| =
          ∏ j : Fin (n + 1), |(M (σ j) j : ℝ)| := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
          simp [h, Int.cast_prod, Finset.abs_prod]
      rw [hsign_abs]
      set j₀ : Fin (n + 1) := σ.symm h₀
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hj₀_le : |(M (σ j₀) j₀ : ℝ)| ≤ H := by
        have hσj₀ : σ j₀ = h₀ := σ.apply_symm_apply h₀
        rw [hσj₀]
        simp only [M, Matrix.updateRow_self, vec]
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        dsimp only [H]; exact_mod_cast coeff_natAbs_le_polyHeight Q' j₀.val
      have hcard : (Finset.univ.erase j₀).card = n := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
        omega
      have hrest : ∏ j ∈ Finset.univ.erase j₀, |(M (σ j) j : ℝ)| ≤ (Cp * (p : ℝ) ^ v) ^ (n * N) := by
        have hle : ∏ j ∈ Finset.univ.erase j₀, |(M (σ j) j : ℝ)| ≤
            ∏ _j ∈ Finset.univ.erase j₀, (Cp * (p : ℝ) ^ v) ^ N := by
          gcongr with j hj
          rw [Finset.mem_erase] at hj
          have hne : σ j ≠ h₀ := fun heq => hj.1 (σ.injective (heq.trans (σ.apply_symm_apply h₀).symm))
          simp only [M, Matrix.updateRow_ne hne, M₀, Matrix.of_apply]
          exact padeQPadic_abs_le hd hnd hN1 (Nat.lt_succ_iff.mp j.isLt) hk8
        rw [Finset.prod_const, hcard, ← pow_mul, mul_comm N n] at hle
        exact hle
      exact mul_le_mul hj₀_le hrest (by positivity) (by positivity)
    calc _ ≤ ∑ _σ : Equiv.Perm (Fin (n + 1)), (H * (Cp * (p : ℝ) ^ v) ^ (n * N)) :=
          Finset.sum_le_sum fun σ _ => hterm σ
      _ = ((n + 1).factorial : ℝ) * H * (Cp * (p : ℝ) ^ v) ^ (n * N) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul, mul_assoc]
  -- p-adic upper bound on ‖det M‖ via column-0 shear
  set MQp : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p] := M.map (Int.castRingHom ℚ_[p])
  have hMQp_det : MQp.det = (M.det : ℚ_[p]) := (RingHom.map_det (Int.castRingHom ℚ_[p]) M).symm
  obtain ⟨hMU_det, hMU_col0, hMU_other⟩ := det_mul_col0_powers MQp η_s
  set U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p] :=
    Matrix.of fun r j => if j = 0 then η_s ^ r.val else if r = j then 1 else 0
  have hcol0_h₀ : (MQp * U) h₀ 0 = L := by
    rw [hMU_col0 h₀]
    dsimp only [L]
    rw [poly_aeval_eq_fin_sum Q' hQ'deg η_s]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [MQp, M, vec]
  have hcol0_ne_norm : ∀ h : Fin (n + 1), h ≠ h₀ →
      ‖(MQp * U) h 0‖ ≤ ((p : ℝ) ^ (1 + padicValNat p d) * (p : ℝ) ^ (-(v : ℤ))) ^ ((n + 1) * N) := by
    intro h hh
    rw [hMU_col0 h]
    have hsum_eq : ∑ r : Fin (n + 1), MQp h r * η_s ^ r.val =
        ∑ r ∈ Finset.range (n + 1), (padeQPadic d n h.val N r p v k : ℚ_[p]) * η_s ^ r := by
      have h1 : ∑ r : Fin (n + 1), MQp h r * η_s ^ r.val =
          ∑ r : Fin (n + 1), (padeQPadic d n h.val N r.val p v k : ℚ_[p]) * η_s ^ r.val :=
        Finset.sum_congr rfl fun r _ => by simp [MQp, M, M₀, hh]
      rw [h1, Fin.sum_univ_eq_sum_range (fun r => (padeQPadic d n h.val N r p v k : ℚ_[p]) * η_s ^ r)]
    rw [hsum_eq]
    exact padeRPadic_norm_le hd hnd (Nat.lt_succ_iff.mp h.isLt) hN1 hv_ge
  set R_bd : ℝ := ((p : ℝ) ^ (1 + padicValNat p d) * (p : ℝ) ^ (-(v : ℤ))) ^ ((n + 1) * N)
  have hdet_padic : ‖(M.det : ℚ_[p])‖ ≤ max ‖L‖ R_bd := by
    rw [← hMQp_det, ← hMU_det, Matrix.det_apply]
    refine padic_norm_finset_sum_le _ _ (le_max_of_le_left (norm_nonneg L)) fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, norm_mul]
    have hsign1 : ‖((Equiv.Perm.sign σ : ℤ) : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one _
    rw [norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1)))]
    have hrest1 : ∏ j ∈ Finset.univ.erase (0 : Fin (n + 1)), ‖(MQp * U) (σ j) j‖ ≤ 1 := by
      have hle : ∏ j ∈ Finset.univ.erase (0 : Fin (n + 1)), ‖(MQp * U) (σ j) j‖ ≤
          ∏ _j ∈ Finset.univ.erase (0 : Fin (n + 1)), (1 : ℝ) := by
        gcongr with j hj
        rw [Finset.mem_erase] at hj
        rw [hMU_other (σ j) j hj.1]
        simp only [MQp, Matrix.map_apply, Int.coe_castRingHom]
        exact Padic.norm_int_le_one _
      simpa using hle
    have hcol0_le : ‖(MQp * U) (σ 0) 0‖ ≤ max ‖L‖ R_bd := by
      by_cases hσ0 : σ 0 = h₀
      · rw [hσ0, hcol0_h₀]; exact le_max_left _ _
      · exact le_trans (hcol0_ne_norm (σ 0) hσ0) (le_max_right _ _)
    calc ‖((Equiv.Perm.sign σ : ℤ) : ℚ_[p])‖ *
          (‖(MQp * U) (σ 0) 0‖ * ∏ j ∈ Finset.univ.erase (0 : Fin (n + 1)), ‖(MQp * U) (σ j) j‖)
        ≤ 1 * (max ‖L‖ R_bd * 1) :=
          mul_le_mul hsign1 (mul_le_mul hcol0_le hrest1 (by positivity) (le_max_of_le_left (norm_nonneg L)))
            (by positivity) zero_le_one
      _ = max ‖L‖ R_bd := by ring
  -- Show |det M| * R_bd ≤ 1/2 < 1, forcing ‖det M‖ ≤ ‖L‖
  have hR_small : |(M.det : ℝ)| * R_bd < 1 := by
    have hCp_pow : Cp ^ n * (p : ℝ) ^ ((n + 1) * (1 + padicValNat p d)) ≤ B ^ n := by
      rw [hB_eq, mul_pow, ← pow_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hexp : (n + 1) * (1 + padicValNat p d) ≤ 2 * (1 + padicValNat p d) * n := by
        have hn2 : n + 1 ≤ 2 * n := by omega
        calc (n + 1) * (1 + padicValNat p d) ≤ (2 * n) * (1 + padicValNat p d) := Nat.mul_le_mul_right _ hn2
          _ = 2 * (1 + padicValNat p d) * n := by ring
      exact pow_le_pow_right₀ hp1.le hexp
    have hfactor : (Cp * (p : ℝ) ^ v) ^ (n * N) * R_bd ≤ Ap ^ (-(N : ℤ)) := by
      rw [zpow_neg Ap, zpow_natCast Ap]
      dsimp only [R_bd, Ap]
      rw [div_pow, inv_div, mul_pow, mul_pow,
          ← pow_mul (p : ℝ) (1 + padicValNat p d), ← pow_mul (p : ℝ) v,
          zpow_neg, zpow_natCast, inv_pow, ← pow_mul (p : ℝ) v]
      have h1 : Cp ^ (n * N) * (p : ℝ) ^ (v * (n * N)) *
          ((p : ℝ) ^ ((1 + padicValNat p d) * ((n + 1) * N)) * ((p : ℝ) ^ (v * ((n + 1) * N)))⁻¹) =
          (Cp ^ n * (p : ℝ) ^ ((n + 1) * (1 + padicValNat p d))) ^ N * (((p : ℝ) ^ v) ^ N)⁻¹ := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul (p : ℝ) v N]
        have hp_cancel : (p : ℝ) ^ (v * (n * N)) * ((p : ℝ) ^ (v * ((n + 1) * N)))⁻¹ =
            ((p : ℝ) ^ (v * N))⁻¹ := by
          have hexp : v * ((n + 1) * N) = v * (n * N) + v * N := by ring
          rw [hexp, pow_add, mul_inv, ← mul_assoc,
              mul_inv_cancel₀ (pow_ne_zero _ hp_pos.ne'), one_mul]
        have hexp2 : (1 + padicValNat p d) * ((n + 1) * N) = (n + 1) * (1 + padicValNat p d) * N := by ring
        rw [hexp2]
        calc Cp ^ (n * N) * (p : ℝ) ^ (v * (n * N)) *
              ((p : ℝ) ^ ((n + 1) * (1 + padicValNat p d) * N) * ((p : ℝ) ^ (v * ((n + 1) * N)))⁻¹)
            = Cp ^ (n * N) * (p : ℝ) ^ ((n + 1) * (1 + padicValNat p d) * N) *
              ((p : ℝ) ^ (v * (n * N)) * ((p : ℝ) ^ (v * ((n + 1) * N)))⁻¹) := by ring
          _ = Cp ^ (n * N) * (p : ℝ) ^ ((n + 1) * (1 + padicValNat p d) * N) *
              ((p : ℝ) ^ (v * N))⁻¹ := by rw [hp_cancel]
      rw [h1, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hCp_pow N) (by positivity)
    have hhalf : ((n + 1).factorial : ℝ) * H * Ap ^ (-(N : ℤ)) ≤ 1 / 2 := by
      rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv,
          div_le_div_iff₀ (pow_pos (by linarith) N) (by norm_num)]
      linarith [hAN_ge]
    calc |(M.det : ℝ)| * R_bd
        ≤ (((n + 1).factorial : ℝ) * H * (Cp * (p : ℝ) ^ v) ^ (n * N)) * R_bd :=
          mul_le_mul_of_nonneg_right hdet_arch (by positivity)
      _ = ((n + 1).factorial : ℝ) * H * ((Cp * (p : ℝ) ^ v) ^ (n * N) * R_bd) := by ring
      _ ≤ ((n + 1).factorial : ℝ) * H * Ap ^ (-(N : ℤ)) :=
          mul_le_mul_of_nonneg_left hfactor (by positivity)
      _ ≤ 1 / 2 := hhalf
      _ < 1 := by norm_num
  have hL_ge : 1 ≤ |(M.det : ℝ)| * ‖L‖ := by
    by_cases hmax : ‖L‖ ≤ R_bd
    · have h1 : max ‖L‖ R_bd = R_bd := max_eq_right hmax
      rw [h1] at hdet_padic
      have h2 := mul_le_mul_of_nonneg_left hdet_padic (abs_nonneg (M.det : ℝ))
      linarith
    · push Not at hmax
      have h1 : max ‖L‖ R_bd = ‖L‖ := max_eq_left hmax.le
      rw [h1] at hdet_padic
      exact le_trans hprod_formula (mul_le_mul_of_nonneg_left hdet_padic (abs_nonneg (M.det : ℝ)))
  -- Bound |det M| ≤ (n+1)! * H * (B * p^v)^(n*N) ≤ (n+1)! * (2*(n+1)! * p^v)^(n+1/2) * H^(n+3/2)
  have hCp_le_B : Cp ≤ B := by
    rw [hB_eq]
    have : (1 : ℝ) ≤ (p : ℝ) ^ (2 * (1 + padicValNat p d)) := one_le_pow₀ hp1.le
    nlinarith
  have hBpv_bound : (B * (p : ℝ) ^ v) ^ (n * N) ≤
      ((2 : ℝ) * ((n + 1).factorial : ℝ) * (p : ℝ) ^ v) ^ ((n : ℝ) + 1 / 2) *
        H ^ ((n : ℝ) + 1 / 2) := by
    have h1 := pade_exponent_rpow_le hB_pos hvp (N := N)
    have h2 : Ap ^ N ≤ (2 : ℝ) * ((n + 1).factorial : ℝ) * (p : ℝ) ^ v * H := by
      calc Ap ^ N ≤ Ap * K := hAN_lt.le
        _ ≤ (p : ℝ) ^ v * K := mul_le_mul_of_nonneg_right hAp_lt_pv.le (by positivity)
        _ = (2 : ℝ) * ((n + 1).factorial : ℝ) * (p : ℝ) ^ v * H := by dsimp only [K]; ring
    calc (B * (p : ℝ) ^ v) ^ (n * N) ≤ (Ap ^ N) ^ ((n : ℝ) + 1 / 2) := h1
      _ ≤ ((2 : ℝ) * ((n + 1).factorial : ℝ) * (p : ℝ) ^ v * H) ^ ((n : ℝ) + 1 / 2) :=
          Real.rpow_le_rpow (by positivity) h2 (by positivity)
      _ = ((2 : ℝ) * ((n + 1).factorial : ℝ) * (p : ℝ) ^ v) ^ ((n : ℝ) + 1 / 2) *
            H ^ ((n : ℝ) + 1 / 2) := Real.mul_rpow (by positivity) (by positivity)
  have hdet_final : |(M.det : ℝ)| ≤
      ((n + 1).factorial : ℝ) *
        ((2 : ℝ) * ((n + 1).factorial : ℝ) * (p : ℝ) ^ v) ^ ((n : ℝ) + 1 / 2) *
        H ^ ((n : ℝ) + 3 / 2) := by
    have hH_add : H * H ^ ((n : ℝ) + 1 / 2) = H ^ ((n : ℝ) + 3 / 2) := by
      have hH_pos : 0 < H := by linarith
      nth_rw 1 [← Real.rpow_one H]
      rw [← Real.rpow_add hH_pos]
      congr 1; ring
    calc |(M.det : ℝ)| ≤ ((n + 1).factorial : ℝ) * H * (Cp * (p : ℝ) ^ v) ^ (n * N) := hdet_arch
      _ ≤ ((n + 1).factorial : ℝ) * H * (B * (p : ℝ) ^ v) ^ (n * N) := by gcongr
      _ ≤ ((n + 1).factorial : ℝ) * H *
            (((2 : ℝ) * ((n + 1).factorial : ℝ) * (p : ℝ) ^ v) ^ ((n : ℝ) + 1 / 2) *
              H ^ ((n : ℝ) + 1 / 2)) := by gcongr
      _ = ((n + 1).factorial : ℝ) *
            ((2 : ℝ) * ((n + 1).factorial : ℝ) * (p : ℝ) ^ v) ^ ((n : ℝ) + 1 / 2) *
            (H * H ^ ((n : ℝ) + 1 / 2)) := by ring
      _ = _ := by rw [hH_add]
  have hden_pos : 0 < ((n + 1).factorial : ℝ) *
      ((2 : ℝ) * ((n + 1).factorial : ℝ) * (p : ℝ) ^ v) ^ ((n : ℝ) + 1 / 2) *
      H ^ ((n : ℝ) + 3 / 2) := by positivity
  unfold c1Padic
  rw [Real.rpow_neg (by positivity), ← mul_inv, inv_le_iff_one_le_mul₀' hden_pos]
  exact le_trans hL_ge (mul_le_mul_of_nonneg_right hdet_final (norm_nonneg L))

end EffectiveMahlerTNumbers
