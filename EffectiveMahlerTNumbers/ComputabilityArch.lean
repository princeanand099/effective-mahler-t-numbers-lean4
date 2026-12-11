import ChallengeDefs
import EffectiveMahlerTNumbers.Sections4And5RealComplex
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Partrec

/-!
# Formal Turing Computability for the Archimedean Construction (Theorem 1.1 & Corollary 1.2)

This file provides rational transcendence-measure witnesses (`archCRat`, `archcRat`),
the finite-prefix modulus (`archModulus`) and finite-prefix rational approximant
(`archRatApproxPrefix`), together with formal Mathlib `Primrec` / `Computable` / `ComputableRat`
proofs for all components of the archimedean construction and the strengthened
`theorem_1_1_and_cor_1_2_computable` matching the first conjunct of `Challenge.lean`.
-/

namespace EffectiveMahlerTNumbers

open Polynomial Filter
open scoped Topology BigOperators

/-! ## Part 1: Rational Transcendence-Measure Witnesses and Finite-Prefix Approximant -/

/-- Rational transcendence-measure exponent `C_n ∈ ℚ`, equal to `archC τ n` when cast to `ℝ`. -/
def archCRat (τ : ℕ → ℕ) (n : ℕ) : ℚ :=
  2 * (n : ℚ) * ((n : ℚ) + 3 / 2) ^ 2 * (archE τ n : ℚ) + (n : ℚ) + 3 / 2

/-- Rational lower bound `c_n ∈ ℚ` on `archc τ hτ n`. -/
def archcRat (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (n : ℕ) : ℚ :=
  if 1 ≤ n then
    ((2 * c2ArchInvNat n (n + 1) *
      (max (archEnv τ (archK0 τ hτ n)).qHigh (archK1 τ n)) ^ (n * (n + 2)) : ℕ) : ℚ)⁻¹
  else 1

/-- Finite-prefix modulus `L(M) := M` for the archimedean rational approximants. -/
def archModulus (M : ℕ) : ℕ := M

/-- Finite-prefix rational approximant taking a finite list of prefix bits. -/
def archRatApproxPrefix (τ : ℕ → ℕ) (bits : List Bool) (M : ℕ) : ℚ :=
  archRatApprox τ (fun i => bits.getD i false) M

/-- Monotonized exponent sequence `τ̃_d := max_{2 ≤ j ≤ d} τ_j`. -/
def archTauMono (τ : ℕ → ℕ) (d : ℕ) : ℕ :=
  (Finset.Icc 2 d).sup τ

/-! ## Part 2: Mathematical Correctness Lemmas -/

lemma archCRat_eq_archC (τ : ℕ → ℕ) (n : ℕ) :
    (archCRat τ n : ℝ) = archC τ n := by
  unfold archCRat archC
  push_cast
  ring

lemma archCRat_pos {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℚ) < archCRat τ n := by
  have hR : (0 : ℝ) < (archCRat τ n : ℝ) := by
    rw [archCRat_eq_archC]
    exact archC_pos hτ hn
  exact_mod_cast hR

lemma archcRat_pos {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℚ) < archcRat τ hτ n := by
  unfold archcRat
  simp only [hn, ↓reduceIte]
  have hc2 : 1 ≤ c2ArchInvNat n (n + 1) := c2ArchInvNat_pos n (n + 1)
  have hK1 : 1 ≤ archK1 τ n := archK1_pos hτ n
  have hmax : 1 ≤ max (archEnv τ (archK0 τ hτ n)).qHigh (archK1 τ n) := le_trans hK1 (le_max_right _ _)
  have hpow : 1 ≤ (max (archEnv τ (archK0 τ hτ n)).qHigh (archK1 τ n)) ^ (n * (n + 2)) :=
    Nat.one_le_pow _ _ hmax
  have hprod : 0 < 2 * c2ArchInvNat n (n + 1) *
      (max (archEnv τ (archK0 τ hτ n)).qHigh (archK1 τ n)) ^ (n * (n + 2)) :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) hc2) hpow
  have hq : (0 : ℚ) < ((2 * c2ArchInvNat n (n + 1) *
      (max (archEnv τ (archK0 τ hτ n)).qHigh (archK1 τ n)) ^ (n * (n + 2)) : ℕ) : ℚ) := by
    exact_mod_cast hprod
  exact inv_pos.mpr hq

lemma archcRat_le_archc {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) {n : ℕ} (hn : 1 ≤ n) :
    (archcRat τ hτ n : ℝ) ≤ archc τ hτ n := by
  unfold archcRat archc
  simp only [hn, ↓reduceIte]
  set qH : ℕ := (archEnv τ (archK0 τ hτ n)).qHigh
  set K1 : ℕ := archK1 τ n
  set M : ℕ := max qH K1
  have hqH_pos : 1 ≤ qH := by
    have hinv := lemma_4_1_i hτ (fun _ => false) (archK0 τ hτ n)
    exact le_trans (Nat.one_le_pow _ 2 (by norm_num)) hinv.q_le_high
  have hK1_pos : 1 ≤ K1 := archK1_pos hτ n
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast le_trans hK1_pos (le_max_right qH K1)
  have hqH_pos_r : (0 : ℝ) < (qH : ℝ) := by exact_mod_cast (by omega : 0 < qH)
  have hK1_pos_r : (0 : ℝ) < (K1 : ℝ) := by exact_mod_cast (by omega : 0 < K1)
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by linarith
  have hc2_pos : 0 < c2Arch n (n + 1) := c2Arch_pos n (n + 1) hn
  have hc2_inv : (c2ArchInvNat n (n + 1) : ℝ)⁻¹ ≤ c2Arch n (n + 1) := by
    have hle := c2Arch_inv_le_c2ArchInvNat n (n + 1) hn
    have hpos : (0 : ℝ) < (c2Arch n (n + 1))⁻¹ := inv_pos.mpr hc2_pos
    simpa using inv_anti₀ hpos hle
  have hexp_le : (n : ℝ) * ((n : ℝ) + 3 / 2) ≤ ((n * (n + 2) : ℕ) : ℝ) := by
    push_cast
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith
  have hM_pow : (M : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 3 / 2)) ≤ (M : ℝ) ^ (n * (n + 2)) := by
    rw [← Real.rpow_natCast (M : ℝ) (n * (n + 2))]
    exact Real.rpow_le_rpow_of_exponent_le hM_ge1 hexp_le
  have hM_inv : ((M : ℝ) ^ (n * (n + 2)))⁻¹ ≤ (M : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) := by
    rw [Real.rpow_neg hM_pos_r.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hM_pos_r _) hM_pow
  have hM_le_min : (M : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) ≤
      min ((qH : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))))
          ((K1 : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2)))) := by
    have hnonneg : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 3 / 2) := by positivity
    have hneg : -((n : ℝ) * ((n : ℝ) + 3 / 2)) ≤ 0 := by linarith
    refine le_min ?_ ?_
    · exact Real.rpow_le_rpow_of_nonpos hqH_pos_r (by exact_mod_cast le_max_left qH K1) hneg
    · exact Real.rpow_le_rpow_of_nonpos hK1_pos_r (by exact_mod_cast le_max_right qH K1) hneg
  have hpow_le : ((M : ℝ) ^ (n * (n + 2)))⁻¹ ≤
      min ((qH : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))))
          ((K1 : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2)))) :=
    le_trans hM_inv hM_le_min
  push_cast
  rw [mul_inv, mul_inv]
  have h1 : (2 : ℝ)⁻¹ * (c2ArchInvNat n (n + 1) : ℝ)⁻¹ ≤ (1 / 2 : ℝ) * c2Arch n (n + 1) := by
    rw [one_div]
    exact mul_le_mul_of_nonneg_left hc2_inv (by positivity)
  exact mul_le_mul h1 hpow_le (by positivity) (by positivity)

lemma archRatApproxPrefix_eq (τ : ℕ → ℕ) (ε : ℕ → Bool) (M : ℕ) :
    archRatApproxPrefix τ (List.ofFn (fun i : Fin (archModulus M) => ε i)) M =
      archRatApprox τ ε M := by
  unfold archRatApproxPrefix archRatApprox archModulus
  have hdata :
      archTreeData τ (fun i => (List.ofFn (fun j : Fin M => ε j)).getD i false) M =
        archTreeData τ ε M := by
    apply archTreeData_congr_prefix
    intro i hi
    simp [List.getD_eq_getElem?_getD, hi]
  rw [hdata]

/-! ## Part 3: Foundational `Primrec` / `Computable` Toolkit for `ℕ`, `ℤ`, and `ℚ` -/

private lemma primrecPred_decide {α : Type*} [Primcodable α] {p : α → Prop} [DecidablePred p]
    (hp : PrimrecPred p) : Primrec (fun a => decide (p a)) := by
  rcases hp with ⟨inst, h⟩
  exact h.of_eq fun a => by by_cases ha : p a <;> simp [ha]

private lemma primrecRel_decide {α β : Type*} [Primcodable α] [Primcodable β]
    {r : α → β → Prop} [DecidableRel r] (hr : PrimrecRel r) :
    Primrec₂ (fun a b => decide (r a b)) :=
  primrecPred_decide hr

private lemma computable_nat_le : Computable₂ (fun a b : ℕ => decide (a ≤ b)) :=
  (primrecRel_decide Primrec.nat_le).to_comp

private lemma computable_nat_lt : Computable₂ (fun a b : ℕ => decide (a < b)) :=
  (primrecRel_decide Primrec.nat_lt).to_comp

private lemma computable_nat_eq : Computable₂ (fun a b : ℕ => decide (a = b)) :=
  (primrecRel_decide (Primrec.eq (α := ℕ))).to_comp

private lemma primrec₂_nat_pow : Primrec₂ (fun a b : ℕ => a ^ b) := by
  have h := Primrec.nat_rec (f := fun _ : ℕ => (1 : ℕ))
    (g := fun a (p : ℕ × ℕ) => p.2 * a)
    (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
  refine h.of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [pow_succ, ih]

private lemma primrec₂_nat_max : Primrec₂ (fun a b : ℕ => max a b) := by
  have h : Primrec₂ (fun a b : ℕ => if a ≤ b then b else a) :=
    Primrec.ite (c := fun p : ℕ × ℕ => p.1 ≤ p.2)
      Primrec.nat_le Primrec.snd Primrec.fst
  refine h.of_eq fun a b => ?_
  by_cases hab : a ≤ b
  · simp [hab, max_eq_right hab]
  · simp [hab, max_eq_left (Nat.le_of_not_le hab)]

private lemma primrec_nat_factorial : Primrec Nat.factorial := by
  have h := Primrec.nat_rec' (f := fun n : ℕ => n) (g := fun _ : ℕ => (1 : ℕ))
    (h := fun (_ : ℕ) (p : ℕ × ℕ) => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Nat.factorial_succ, ih]

private lemma primrec₂_nat_choose : Primrec₂ Nat.choose := by
  have h : Primrec₂ (fun n k : ℕ => if k ≤ n then n.factorial / (k.factorial * (n - k).factorial) else 0) :=
    Primrec.ite (c := fun p : ℕ × ℕ => p.2 ≤ p.1)
      (Primrec.nat_le.comp Primrec.snd Primrec.fst)
      (Primrec.nat_div.comp (primrec_nat_factorial.comp Primrec.fst)
        (Primrec.nat_mul.comp (primrec_nat_factorial.comp Primrec.snd)
          (primrec_nat_factorial.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))))
      (Primrec.const 0)
  refine h.of_eq fun n k => ?_
  by_cases hkn : k ≤ n
  · simp only [hkn, ↓reduceIte]
    exact (Nat.choose_eq_factorial_div_factorial hkn).symm
  · simp only [hkn, ↓reduceIte]
    exact (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn)).symm

private lemma primrec₂_nat_gcd : Primrec₂ Nat.gcd := by
  let step : (ℕ × ℕ) → ℕ × ℕ → ℕ := fun ab p =>
    if ab.1 % (p.1 + 1) = 0 ∧ ab.2 % (p.1 + 1) = 0 then p.1 + 1 else p.2
  have hstep : Primrec₂ step := by
    have hcond : PrimrecPred (fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
        x.1.1 % (x.2.1 + 1) = 0 ∧ x.1.2 % (x.2.1 + 1) = 0) :=
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))) (Primrec.const 0)).and
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))) (Primrec.const 0))
    exact Primrec.ite hcond (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  let loop : ℕ × ℕ → ℕ := fun ab => Nat.rec (motive := fun _ => ℕ) 0 (fun d acc => step ab (d, acc)) ab.1
  have hloop : Primrec loop :=
    Primrec.nat_rec' Primrec.fst (Primrec.const 0) hstep
  have hgcd_loop : ∀ a b : ℕ, 0 < a → 0 < b →
      ∀ k : ℕ, k ≤ a →
        (∀ d, 1 ≤ d → d ≤ k → d ∣ a → d ∣ b →
          d ≤ Nat.rec (motive := fun _ => ℕ) 0 (fun d acc => step (a, b) (d, acc)) k) ∧
        (let r := Nat.rec (motive := fun _ => ℕ) 0 (fun d acc => step (a, b) (d, acc)) k;
          r = 0 ∨ (r ≤ k ∧ r ∣ a ∧ r ∣ b)) := by
    intro a b ha hb k
    induction k with
    | zero =>
      intro _
      refine ⟨fun d hd1 hd0 _ _ => by omega, Or.inl rfl⟩
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with ⟨ih_max, ih_div⟩
      dsimp only [step]
      by_cases hdiv : a % (k + 1) = 0 ∧ b % (k + 1) = 0
      · simp only [hdiv, and_self, ↓reduceIte]
        refine ⟨fun d _ hdk _ _ => hdk,
          Or.inr ⟨le_rfl, Nat.dvd_of_mod_eq_zero hdiv.1, Nat.dvd_of_mod_eq_zero hdiv.2⟩⟩
      · simp only [hdiv, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · intro d hd1 hdk hda hdb
          by_cases hdk' : d = k + 1
          · subst hdk'
            exact absurd ⟨Nat.mod_eq_zero_of_dvd hda, Nat.mod_eq_zero_of_dvd hdb⟩ hdiv
          · exact ih_max d hd1 (by omega) hda hdb
        · rcases ih_div with h0 | ⟨hle, ha', hb'⟩
          · exact Or.inl h0
          · exact Or.inr ⟨Nat.le_succ_of_le hle, ha', hb'⟩
  have hmain : Primrec₂ (fun a b : ℕ => if a = 0 then b else if b = 0 then a else loop (a, b)) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) Primrec.snd
      (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) Primrec.fst hloop)
  refine hmain.of_eq fun a b => ?_
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp [ha]
    · simp only [ha, hb, ↓reduceIte]
      have ha' : 0 < a := Nat.pos_of_ne_zero ha
      have hb' : 0 < b := Nat.pos_of_ne_zero hb
      rcases hgcd_loop a b ha' hb' a le_rfl with ⟨hmax, hdiv⟩
      have hg_pos : 1 ≤ Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha'
      have hg_le_a : Nat.gcd a b ≤ a := Nat.le_of_dvd ha' (Nat.gcd_dvd_left a b)
      have hge : Nat.gcd a b ≤ loop (a, b) :=
        hmax (Nat.gcd a b) hg_pos hg_le_a (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
      rcases hdiv with h0 | ⟨_, hda, hdb⟩
      · change loop (a, b) = 0 at h0
        omega
      · have hle : loop (a, b) ≤ Nat.gcd a b :=
          Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b ha') (Nat.dvd_gcd hda hdb)
        omega

private lemma primrec_nat_clog2 : Primrec (Nat.clog 2) := by
  let step : ℕ → ℕ × ℕ → ℕ := fun n p => if n ≤ 2 ^ p.2 then p.2 else p.1 + 1
  have hstep : Primrec₂ step :=
    Primrec.ite
      (Primrec.nat_le.comp Primrec.fst
        (primrec₂_nat_pow.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
  have hrec := Primrec.nat_rec' (f := fun n : ℕ => n) (g := fun _ : ℕ => (0 : ℕ))
    Primrec.id (Primrec.const 0) hstep
  have hinv : ∀ n k : ℕ,
      let r := Nat.rec (motive := fun _ => ℕ) 0 (fun j acc => step n (j, acc)) k
      (n ≤ 2 ^ k → r = Nat.clog 2 n) ∧ (2 ^ k < n → r = k) := by
    intro n k
    induction k with
    | zero =>
      dsimp only
      simp only [pow_zero]
      refine ⟨fun hle => ?_, fun _ => rfl⟩
      have : Nat.clog 2 n ≤ 0 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by simpa using hle)
      change 0 = Nat.clog 2 n
      omega
    | succ k ih =>
      rcases ih with ⟨ih_le, ih_gt⟩
      dsimp only [step]
      by_cases hk : n ≤ 2 ^ k
      · have hrk : Nat.rec (motive := fun _ => ℕ) 0 (fun j acc => step n (j, acc)) k = Nat.clog 2 n :=
          ih_le hk
        have hclog_le : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
        rw [hrk, if_pos hclog_le]
        refine ⟨fun _ => rfl, fun hgt => ?_⟩
        have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
        omega
      · have hgt : 2 ^ k < n := Nat.lt_of_not_ge hk
        have hrk : Nat.rec (motive := fun _ => ℕ) 0 (fun j acc => step n (j, acc)) k = k := ih_gt hgt
        rw [hrk, if_neg hk]
        refine ⟨fun hle => ?_, fun _ => rfl⟩
        have h1 : Nat.clog 2 n ≤ k + 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
        have h2 : k < Nat.clog 2 n := by
          by_contra h
          push Not at h
          have : n ≤ 2 ^ k := le_trans (Nat.le_pow_clog (by norm_num) n)
            (Nat.pow_le_pow_right (by norm_num) h)
          omega
        omega
  refine hrec.of_eq fun n => ?_
  exact (hinv n n).1 Nat.lt_two_pow_self.le

/-! ### `ℤ` Primrec helpers via `Encodable.encode : ℤ → ℕ` -/

private lemma encode_int_ofNat (n : ℕ) : Encodable.encode (n : ℤ) = 2 * n := by
  change Equiv.intEquivNat (n : ℤ) = 2 * n
  rfl

private lemma encode_int_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = 2 * n + 1
  rfl

private lemma primrec_int_ofEncode : Primrec (fun n : ℕ => (Encodable.decode (α := ℤ) n).getD 0) :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const 0)

private lemma decode_encode_getD_int (z : ℤ) :
    (Encodable.decode (α := ℤ) (Encodable.encode z)).getD 0 = z := by
  rw [Encodable.encodek]
  rfl

private lemma primrec_int_ofNat : Primrec (fun n : ℕ => (n : ℤ)) := by
  refine (primrec_int_ofEncode.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).of_eq fun n => ?_
  dsimp only [id]
  rw [← encode_int_ofNat n, decode_encode_getD_int]

private lemma primrec_int_negSucc : Primrec Int.negSucc := by
  refine (primrec_int_ofEncode.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))).of_eq fun n => ?_
  dsimp only [id]
  rw [Nat.succ_eq_add_one, ← encode_int_negSucc n, decode_encode_getD_int]

private lemma primrec_int_natAbs : Primrec Int.natAbs := by
  have henc : Primrec (Encodable.encode : ℤ → ℕ) := Primrec.encode
  have h := Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp henc (Primrec.const 2)) (Primrec.const 0))
    (Primrec.nat_div.comp henc (Primrec.const 2))
    (Primrec.succ.comp (Primrec.nat_div.comp henc (Primrec.const 2)))
  refine h.of_eq fun z => ?_
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, encode_int_ofNat]
    have hmod : 2 * n % 2 = 0 := by omega
    have hdiv : 2 * n / 2 = n := by omega
    simp [hmod, hdiv]
  | negSucc n =>
    rw [encode_int_negSucc]
    have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simp [hmod, hdiv]

private lemma primrec_int_isNeg : Primrec (fun z : ℤ => decide (z < 0)) := by
  have henc : Primrec (Encodable.encode : ℤ → ℕ) := Primrec.encode
  have h := Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp henc (Primrec.const 2)) (Primrec.const 0))
    (Primrec.const false)
    (Primrec.const true)
  refine h.of_eq fun z => ?_
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, encode_int_ofNat]
    have hmod : 2 * n % 2 = 0 := by omega
    simp [hmod]
  | negSucc n =>
    rw [encode_int_negSucc]
    have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
    have hlt : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    simp [hmod, hlt]

private lemma primrec_int_neg : Primrec (fun z : ℤ => -z) := by
  have h := Primrec.ite
    (Primrec.eq.comp Primrec.id (Primrec.const (0 : ℤ)))
    (Primrec.const (0 : ℤ))
    (Primrec.cond primrec_int_isNeg
      (primrec_int_ofNat.comp primrec_int_natAbs)
      (primrec_int_negSucc.comp (Primrec.nat_sub.comp primrec_int_natAbs (Primrec.const 1))))
  refine h.of_eq fun z => ?_
  cases z with
  | ofNat n =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Int.ofNat_eq_natCast]
      have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have hnotlt : ¬ (((n + 1 : ℕ) : ℤ) < 0) := by omega
      simp [hne, hnotlt]
      omega
  | negSucc n =>
    have hne : Int.negSucc n ≠ 0 := by omega
    have hlt : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    simp [hne, hlt]

private lemma primrec₂_int_add : Primrec₂ (fun a b : ℤ => a + b) := by
  let signedAdd : ℤ → ℤ → ℤ := fun a b =>
    let na := a.natAbs; let nb := b.natAbs
    bif decide (a < 0) then
      bif decide (b < 0) then
        Int.negSucc (na + nb - 1)
      else
        if na ≤ nb then ((nb - na : ℕ) : ℤ) else Int.negSucc (na - nb - 1)
    else
      bif decide (b < 0) then
        if nb ≤ na then ((na - nb : ℕ) : ℤ) else Int.negSucc (nb - na - 1)
      else
        ((na + nb : ℕ) : ℤ)
  have hna : Primrec (fun p : ℤ × ℤ => p.1.natAbs) := primrec_int_natAbs.comp Primrec.fst
  have hnb : Primrec (fun p : ℤ × ℤ => p.2.natAbs) := primrec_int_natAbs.comp Primrec.snd
  have hsa : Primrec₂ signedAdd :=
    Primrec.cond (primrec_int_isNeg.comp Primrec.fst)
      (Primrec.cond (primrec_int_isNeg.comp Primrec.snd)
        (primrec_int_negSucc.comp (Primrec.nat_sub.comp (Primrec.nat_add.comp hna hnb) (Primrec.const 1)))
        (Primrec.ite (Primrec.nat_le.comp hna hnb)
          (primrec_int_ofNat.comp (Primrec.nat_sub.comp hnb hna))
          (primrec_int_negSucc.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hna hnb) (Primrec.const 1)))))
      (Primrec.cond (primrec_int_isNeg.comp Primrec.snd)
        (Primrec.ite (Primrec.nat_le.comp hnb hna)
          (primrec_int_ofNat.comp (Primrec.nat_sub.comp hna hnb))
          (primrec_int_negSucc.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hnb hna) (Primrec.const 1))))
        (primrec_int_ofNat.comp (Primrec.nat_add.comp hna hnb)))
  refine hsa.of_eq fun a b => ?_
  dsimp only [signedAdd]
  cases a with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast]
    cases b with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast]
      have hm : ¬ ((m : ℤ) < 0) := by omega
      have hn : ¬ ((n : ℤ) < 0) := by omega
      simp [hm, hn]
    | negSucc n =>
      have hm : ¬ ((m : ℤ) < 0) := by omega
      have hn : Int.negSucc n < 0 := Int.negSucc_lt_zero n
      simp only [hm, hn, decide_false, decide_true, cond_false, cond_true, Int.natAbs_natCast,
        Int.natAbs_negSucc]
      split_ifs <;> omega
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast]
      have hm : Int.negSucc m < 0 := Int.negSucc_lt_zero m
      have hn : ¬ ((n : ℤ) < 0) := by omega
      simp only [hm, hn, decide_true, decide_false, cond_true, cond_false, Int.natAbs_negSucc,
        Int.natAbs_natCast]
      split_ifs <;> omega
    | negSucc n =>
      have hm : Int.negSucc m < 0 := Int.negSucc_lt_zero m
      have hn : Int.negSucc n < 0 := Int.negSucc_lt_zero n
      simp only [hm, hn, decide_true, cond_true, Int.natAbs_negSucc]
      omega

private lemma primrec₂_int_sub : Primrec₂ (fun a b : ℤ => a - b) := by
  have h : Primrec₂ (fun a b : ℤ => a + (-b)) :=
    primrec₂_int_add.comp Primrec.fst (primrec_int_neg.comp Primrec.snd)
  exact h.of_eq fun a b => (sub_eq_add_neg a b).symm

private lemma primrec₂_int_mul : Primrec₂ (fun a b : ℤ => a * b) := by
  have hmag : Primrec (fun p : ℤ × ℤ => ((p.1.natAbs * p.2.natAbs : ℕ) : ℤ)) :=
    primrec_int_ofNat.comp (Primrec.nat_mul.comp (primrec_int_natAbs.comp Primrec.fst)
      (primrec_int_natAbs.comp Primrec.snd))
  have hsame : Primrec (fun p : ℤ × ℤ => decide (decide (p.1 < 0) = decide (p.2 < 0))) :=
    (primrecRel_decide (Primrec.eq (α := Bool))).comp
      (primrec_int_isNeg.comp Primrec.fst) (primrec_int_isNeg.comp Primrec.snd)
  have h : Primrec₂ (fun a b : ℤ =>
      bif decide (decide (a < 0) = decide (b < 0)) then ((a.natAbs * b.natAbs : ℕ) : ℤ)
      else -((a.natAbs * b.natAbs : ℕ) : ℤ)) :=
    Primrec.cond hsame hmag (primrec_int_neg.comp hmag)
  refine h.of_eq fun a b => ?_
  cases a with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast]
    cases b with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast]
      have hm : ¬ ((m : ℤ) < 0) := by omega
      have hn : ¬ ((n : ℤ) < 0) := by omega
      simp [hm, hn]
    | negSucc n =>
      have hm : ¬ ((m : ℤ) < 0) := by omega
      have hn : Int.negSucc n < 0 := Int.negSucc_lt_zero n
      simp only [hm, hn, decide_false, decide_true, Bool.false_eq_true, cond_false,
        Int.natAbs_natCast, Int.natAbs_negSucc]
      rw [Int.negSucc_eq]
      push_cast
      ring
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast]
      have hm : Int.negSucc m < 0 := Int.negSucc_lt_zero m
      have hn : ¬ ((n : ℤ) < 0) := by omega
      simp only [hm, hn, decide_true, decide_false, Bool.true_eq_false, cond_false,
        Int.natAbs_negSucc, Int.natAbs_natCast]
      rw [Int.negSucc_eq]
      push_cast
      ring
    | negSucc n =>
      have hm : Int.negSucc m < 0 := Int.negSucc_lt_zero m
      have hn : Int.negSucc n < 0 := Int.negSucc_lt_zero n
      simp only [hm, hn, decide_true, cond_true, Int.natAbs_negSucc]
      rw [Int.negSucc_eq, Int.negSucc_eq]
      push_cast
      ring

private lemma primrec₂_int_pow : Primrec₂ (fun (a : ℤ) (n : ℕ) => a ^ n) := by
  have h := Primrec.nat_rec (f := fun _ : ℤ => (1 : ℤ))
    (g := fun a (p : ℕ × ℤ) => p.2 * a)
    (Primrec.const (1 : ℤ))
    (primrec₂_int_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
  refine h.of_eq fun a n => ?_
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ, ih]

private lemma primrec₂_int_le_decide : Primrec₂ (fun a b : ℤ => decide (a ≤ b)) := by
  have h : Primrec₂ (fun a b : ℤ => !(decide (b - a < 0))) :=
    Primrec.not.comp (primrec_int_isNeg.comp (primrec₂_int_sub.comp Primrec.snd Primrec.fst))
  refine h.of_eq fun a b => ?_
  by_cases hab : a ≤ b
  · have hnot : ¬ (b - a < 0) := by omega
    simp [hab, hnot]
  · have hlt : b - a < 0 := by omega
    simp [hab, hlt]

private lemma primrec₂_int_ediv_nat : Primrec₂ (fun (a : ℤ) (b : ℕ) => a / (b : ℤ)) := by
  have h : Primrec₂ (fun (a : ℤ) (b : ℕ) =>
      if b = 0 then (0 : ℤ)
      else bif decide (a < 0) then Int.negSucc ((a.natAbs - 1) / b)
      else ((a.natAbs / b : ℕ) : ℤ)) :=
    Primrec.ite
      (Primrec.eq.comp Primrec.snd (Primrec.const 0))
      (Primrec.const (0 : ℤ))
      (Primrec.cond (primrec_int_isNeg.comp Primrec.fst)
        (primrec_int_negSucc.comp
          (Primrec.nat_div.comp
            (Primrec.nat_sub.comp (primrec_int_natAbs.comp Primrec.fst) (Primrec.const 1))
            Primrec.snd))
        (primrec_int_ofNat.comp
          (Primrec.nat_div.comp (primrec_int_natAbs.comp Primrec.fst) Primrec.snd)))
  refine h.of_eq fun a b => ?_
  by_cases hb : b = 0
  · subst hb; simp
  · simp only [hb, ↓reduceIte]
    have hb_pos : (0 : ℤ) < (b : ℤ) := by omega
    cases a with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast]
      have hnot : ¬ ((n : ℤ) < 0) := by omega
      simp only [hnot, decide_false, cond_false, Int.natAbs_natCast]
      exact Int.ofNat_ediv_ofNat.symm
    | negSucc n =>
      have hlt : Int.negSucc n < 0 := Int.negSucc_lt_zero n
      simp only [hlt, decide_true, cond_true, Int.natAbs_negSucc, Nat.add_sub_cancel]
      rw [Int.negSucc_ediv n hb_pos]
      have hed : (n : ℤ).ediv (b : ℤ) = ((n / b : ℕ) : ℤ) := Int.ofNat_ediv_ofNat
      rw [hed, Int.negSucc_eq]
      simp

/-! ### `ℚ` Representation via `(num, den) : ℤ × ℕ` -/

/-- Canonical `(num, den)` pair of a rational number. -/
private def ratPair (q : ℚ) : ℤ × ℕ := (q.num, q.den)

private lemma computableRat_iff {α : Type*} [Primcodable α] (f : α → ℚ) :
    ComputableRat f ↔ Computable (fun a => ratPair (f a)) := by
  constructor
  · rintro ⟨hnum, hden⟩
    exact hnum.pair hden
  · intro h
    exact ⟨Computable.fst.comp h, Computable.snd.comp h⟩

private lemma computableRat₂_iff {α β : Type*} [Primcodable α] [Primcodable β] (f : α → β → ℚ) :
    ComputableRat₂ f ↔ Computable₂ (fun a b => ratPair (f a b)) := by
  constructor
  · rintro ⟨hnum, hden⟩
    exact hnum.pair hden
  · intro h
    exact ⟨Computable.fst.comp h, Computable.snd.comp h⟩

/-- Normalize `(a, b) : ℤ × ℕ` to the reduced `(num, den)` pair of `(a : ℚ) / (b : ℚ)`. -/
private def ratNorm (a : ℤ) (b : ℕ) : ℤ × ℕ :=
  if b = 0 then (0, 1)
  else
    let g := Nat.gcd b a.natAbs
    (a / (g : ℤ), b / g)

private lemma ratNorm_eq (a : ℤ) (b : ℕ) :
    ratNorm a b = ratPair ((a : ℚ) / (b : ℚ)) := by
  rw [← Rat.mkRat_eq_div]
  unfold ratNorm ratPair
  rw [Rat.num_mkRat, Rat.den_mkRat]
  by_cases hb : b = 0 <;> simp [hb]

private lemma primrec₂_ratNorm : Primrec₂ ratNorm := by
  have hg : Primrec (fun p : ℤ × ℕ => Nat.gcd p.2 p.1.natAbs) :=
    primrec₂_nat_gcd.comp Primrec.snd (primrec_int_natAbs.comp Primrec.fst)
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
    (Primrec.const ((0 : ℤ), (1 : ℕ)))
    ((primrec₂_int_ediv_nat.comp Primrec.fst hg).pair
      (Primrec.nat_div.comp Primrec.snd hg))

private def ratAddPair (p q : ℤ × ℕ) : ℤ × ℕ :=
  ratNorm (p.1 * (q.2 : ℤ) + q.1 * (p.2 : ℤ)) (p.2 * q.2)

private def ratSubPair (p q : ℤ × ℕ) : ℤ × ℕ :=
  ratNorm (p.1 * (q.2 : ℤ) - q.1 * (p.2 : ℤ)) (p.2 * q.2)

private def ratMulPair (p q : ℤ × ℕ) : ℤ × ℕ :=
  ratNorm (p.1 * q.1) (p.2 * q.2)

private def ratInvPair (p : ℤ × ℕ) : ℤ × ℕ :=
  if p.1 = 0 then (0, 1)
  else bif decide (p.1 < 0) then ratNorm (-(p.2 : ℤ)) p.1.natAbs
  else ratNorm (p.2 : ℤ) p.1.natAbs

private def ratDivPair (p q : ℤ × ℕ) : ℤ × ℕ :=
  ratMulPair p (ratInvPair q)

private def ratPowPair (p : ℤ × ℕ) (k : ℕ) : ℤ × ℕ :=
  ratNorm (p.1 ^ k) (p.2 ^ k)

private def ratLeBool (p q : ℤ × ℕ) : Bool :=
  decide (p.1 * (q.2 : ℤ) ≤ q.1 * (p.2 : ℤ))

private def ratFloorPair (p : ℤ × ℕ) : ℤ :=
  p.1 / (p.2 : ℤ)

private lemma ratAddPair_eq (x y : ℚ) :
    ratAddPair (ratPair x) (ratPair y) = ratPair (x + y) := by
  unfold ratAddPair
  rw [ratNorm_eq]
  congr 1
  have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have hy : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
  have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hyd : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
  conv_rhs => rw [hx, hy]
  unfold ratPair
  push_cast
  field_simp

private lemma ratSubPair_eq (x y : ℚ) :
    ratSubPair (ratPair x) (ratPair y) = ratPair (x - y) := by
  unfold ratSubPair
  rw [ratNorm_eq]
  congr 1
  have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have hy : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
  have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hyd : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
  conv_rhs => rw [hx, hy]
  unfold ratPair
  push_cast
  field_simp

private lemma ratMulPair_eq (x y : ℚ) :
    ratMulPair (ratPair x) (ratPair y) = ratPair (x * y) := by
  unfold ratMulPair
  rw [ratNorm_eq]
  congr 1
  have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have hy : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
  conv_rhs => rw [hx, hy]
  unfold ratPair
  push_cast
  ring

private lemma ratInvPair_eq (x : ℚ) :
    ratInvPair (ratPair x) = ratPair (x⁻¹) := by
  unfold ratInvPair ratPair
  by_cases h0 : x.num = 0
  · have hx0 : x = 0 := Rat.num_eq_zero.mp h0
    subst hx0
    simp
  · simp only [h0, ↓reduceIte]
    have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    by_cases hneg : x.num < 0
    · simp only [hneg, decide_true, cond_true]
      rw [ratNorm_eq]
      congr 1
      have hcast : ((x.num.natAbs : ℕ) : ℚ) = -(x.num : ℚ) := by
        rw [Nat.cast_natAbs, abs_of_neg hneg]; push_cast; rfl
      conv_rhs => rw [hx]
      push_cast
      rw [hcast, inv_div]
      ring
    · simp only [hneg, decide_false, cond_false]
      rw [ratNorm_eq]
      congr 1
      have hcast : ((x.num.natAbs : ℕ) : ℚ) = (x.num : ℚ) := by
        rw [Nat.cast_natAbs, abs_of_nonneg (not_lt.mp hneg)]
      conv_rhs => rw [hx]
      push_cast
      rw [hcast, inv_div]

private lemma ratDivPair_eq (x y : ℚ) :
    ratDivPair (ratPair x) (ratPair y) = ratPair (x / y) := by
  unfold ratDivPair
  rw [ratInvPair_eq, ratMulPair_eq, div_eq_mul_inv]

private lemma ratPowPair_eq (x : ℚ) (k : ℕ) :
    ratPowPair (ratPair x) k = ratPair (x ^ k) := by
  unfold ratPowPair
  rw [ratNorm_eq]
  congr 1
  have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  conv_rhs => rw [hx, div_pow]
  unfold ratPair
  push_cast
  rfl

private lemma ratLeBool_eq (x y : ℚ) :
    ratLeBool (ratPair x) (ratPair y) = decide (x ≤ y) := by
  unfold ratLeBool ratPair
  have hiff : x.num * (y.den : ℤ) ≤ y.num * (x.den : ℤ) ↔ x ≤ y := by
    rw [Rat.le_iff_sub_nonneg]
    have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    have hy : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
    have hxd : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.pos
    have hyd : (0 : ℚ) < (y.den : ℚ) := by exact_mod_cast y.pos
    have hdiff : y - x = ((y.num * (x.den : ℤ) - x.num * (y.den : ℤ) : ℤ) : ℚ) /
        ((x.den : ℚ) * (y.den : ℚ)) := by
      conv_lhs => rw [hx, hy]
      push_cast
      field_simp
    rw [hdiff, div_nonneg_iff]
    have hden_pos : (0 : ℚ) < (x.den : ℚ) * (y.den : ℚ) := mul_pos hxd hyd
    constructor
    · intro hle
      left
      refine ⟨?_, hden_pos.le⟩
      have : (0 : ℤ) ≤ y.num * (x.den : ℤ) - x.num * (y.den : ℤ) := by omega
      exact_mod_cast this
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · have h1z : (0 : ℤ) ≤ y.num * (x.den : ℤ) - x.num * (y.den : ℤ) := by exact_mod_cast h1
        omega
      · linarith
  simp [hiff]

private lemma ratFloorPair_eq (x : ℚ) :
    ratFloorPair (ratPair x) = ⌊x⌋ := by
  unfold ratFloorPair ratPair
  exact (Rat.floor_def x).symm

private lemma primrec₂_ratAddPair : Primrec₂ ratAddPair := by
  unfold ratAddPair
  exact primrec₂_ratNorm.comp
    (primrec₂_int_add.comp
      (primrec₂_int_mul.comp (Primrec.fst.comp Primrec.fst)
        (primrec_int_ofNat.comp (Primrec.snd.comp Primrec.snd)))
      (primrec₂_int_mul.comp (Primrec.fst.comp Primrec.snd)
        (primrec_int_ofNat.comp (Primrec.snd.comp Primrec.fst))))
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

private lemma primrec₂_ratSubPair : Primrec₂ ratSubPair := by
  unfold ratSubPair
  exact primrec₂_ratNorm.comp
    (primrec₂_int_sub.comp
      (primrec₂_int_mul.comp (Primrec.fst.comp Primrec.fst)
        (primrec_int_ofNat.comp (Primrec.snd.comp Primrec.snd)))
      (primrec₂_int_mul.comp (Primrec.fst.comp Primrec.snd)
        (primrec_int_ofNat.comp (Primrec.snd.comp Primrec.fst))))
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

private lemma primrec₂_ratMulPair : Primrec₂ ratMulPair := by
  unfold ratMulPair
  exact primrec₂_ratNorm.comp
    (primrec₂_int_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

private lemma primrec_ratInvPair : Primrec ratInvPair := by
  have h1 : Primrec (fun p : ℤ × ℕ => ratNorm (-(p.2 : ℤ)) p.1.natAbs) :=
    primrec₂_ratNorm.comp (primrec_int_neg.comp (primrec_int_ofNat.comp Primrec.snd))
      (primrec_int_natAbs.comp Primrec.fst)
  have h2 : Primrec (fun p : ℤ × ℕ => ratNorm (p.2 : ℤ) p.1.natAbs) :=
    primrec₂_ratNorm.comp (primrec_int_ofNat.comp Primrec.snd)
      (primrec_int_natAbs.comp Primrec.fst)
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const (0 : ℤ)))
    (Primrec.const ((0 : ℤ), (1 : ℕ)))
    (Primrec.cond (primrec_int_isNeg.comp Primrec.fst) h1 h2)

private lemma primrec₂_ratDivPair : Primrec₂ ratDivPair :=
  primrec₂_ratMulPair.comp Primrec.fst (primrec_ratInvPair.comp Primrec.snd)

private lemma primrec₂_ratPowPair : Primrec₂ ratPowPair := by
  unfold ratPowPair
  exact primrec₂_ratNorm.comp
    (primrec₂_int_pow.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (primrec₂_nat_pow.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

private lemma primrec₂_ratLeBool : Primrec₂ ratLeBool := by
  unfold ratLeBool
  exact primrec₂_int_le_decide.comp
    (primrec₂_int_mul.comp (Primrec.fst.comp Primrec.fst)
      (primrec_int_ofNat.comp (Primrec.snd.comp Primrec.snd)))
    (primrec₂_int_mul.comp (Primrec.fst.comp Primrec.snd)
      (primrec_int_ofNat.comp (Primrec.snd.comp Primrec.fst)))

private lemma primrec_ratFloorPair : Primrec ratFloorPair :=
  primrec₂_int_ediv_nat.comp Primrec.fst Primrec.snd

/-! ### General `Computable` Combinators -/

private lemma computable_ite {α σ : Type*} [Primcodable α] [Primcodable σ]
    {p : α → Prop} [DecidablePred p] {f g : α → σ}
    (hp : Computable (fun a => decide (p a))) (hf : Computable f) (hg : Computable g) :
    Computable (fun a => if p a then f a else g a) := by
  refine (Computable.cond hp hf hg).of_eq fun a => ?_
  by_cases h : p a <;> simp [h]

private lemma computable_nat_find {α : Type*} [Primcodable α]
    {p : α → ℕ → Prop} [DecidableRel p]
    (hp : Computable₂ (fun a n => decide (p a n)))
    (hex : ∀ a, ∃ n, p a n) :
    Computable (fun a => Nat.find (hex a)) := by
  have hpart : Partrec (fun a => Nat.rfind (fun n => (Part.some (decide (p a n)) : Part Bool))) :=
    Partrec.rfind (p := fun a n => (Part.some (decide (p a n)) : Part Bool)) hp.partrec
  refine Partrec.of_eq_tot hpart fun a => ?_
  refine (Nat.mem_rfind (p := fun n => (Part.some (decide (p a n)) : Part Bool))).mpr ⟨?_, ?_⟩
  · simp [Nat.find_spec (hex a)]
  · intro m hm
    have hnot : ¬ p a m := Nat.find_min (hex a) hm
    simp [hnot]

private lemma computable_finset_Icc_sup {α : Type*} [Primcodable α]
    {f : α → ℕ → ℕ} (hf : Computable₂ f) {g : α → ℕ} (hg : Computable g) :
    Computable (fun a => (Finset.Icc 2 (g a)).sup (f a)) := by
  have hstep : Computable₂ (fun a (p : ℕ × ℕ) =>
      if 2 ≤ p.1 + 1 then max p.2 (f a (p.1 + 1)) else 0) :=
    computable_ite
      (computable_nat_le.comp (Computable.const 2)
        (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)))
      (primrec₂_nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
        (hf.comp Computable.fst (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd))))
      (Computable.const 0)
  have hrec := Computable.nat_rec hg (Computable.const 0) hstep
  refine hrec.of_eq fun a => ?_
  generalize g a = n
  induction n with
  | zero =>
    have : Finset.Icc 2 0 = ∅ := by decide
    simp [this]
  | succ n ih =>
    by_cases hn : 2 ≤ n + 1
    · simp only [hn, ↓reduceIte, ih]
      have hIcc : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sup_insert, max_comm]
    · simp only [hn, ↓reduceIte]
      have : Finset.Icc 2 (n + 1) = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      simp [this]

private lemma computable_finset_Icc_prod {α : Type*} [Primcodable α]
    {f : α → ℕ → ℕ} (hf : Computable₂ f) {g : α → ℕ} (hg : Computable g) :
    Computable (fun a => ∏ d ∈ Finset.Icc 2 (g a), f a d) := by
  have hstep : Computable₂ (fun a (p : ℕ × ℕ) =>
      if 2 ≤ p.1 + 1 then p.2 * f a (p.1 + 1) else 1) :=
    computable_ite
      (computable_nat_le.comp (Computable.const 2)
        (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)))
      (Primrec.nat_mul.to_comp.comp (Computable.snd.comp Computable.snd)
        (hf.comp Computable.fst (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd))))
      (Computable.const 1)
  have hrec := Computable.nat_rec hg (Computable.const 1) hstep
  refine hrec.of_eq fun a => ?_
  generalize g a = n
  induction n with
  | zero =>
    have : Finset.Icc 2 0 = ∅ := by decide
    simp [this]
  | succ n ih =>
    by_cases hn : 2 ≤ n + 1
    · simp only [hn, ↓reduceIte, ih]
      have hIcc : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), mul_comm]
    · simp only [hn, ↓reduceIte]
      have : Finset.Icc 2 (n + 1) = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      simp [this]

private lemma computable_finset_Ico1_sup {α : Type*} [Primcodable α]
    {f : α → ℕ → ℕ} (hf : Computable₂ f) {g : α → ℕ} (hg : Computable g) :
    Computable (fun a => (Finset.Ico 1 (g a)).sup (f a)) := by
  have hstep : Computable₂ (fun a (p : ℕ × ℕ) =>
      if 1 ≤ p.1 then max p.2 (f a p.1) else 0) :=
    computable_ite
      (computable_nat_le.comp (Computable.const 1) (Computable.fst.comp Computable.snd))
      (primrec₂_nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
        (hf.comp Computable.fst (Computable.fst.comp Computable.snd)))
      (Computable.const 0)
  have hrec := Computable.nat_rec hg (Computable.const 0) hstep
  refine hrec.of_eq fun a => ?_
  generalize g a = n
  induction n with
  | zero =>
    have : Finset.Ico 1 0 = ∅ := by decide
    simp [this]
  | succ n ih =>
    by_cases hn : 1 ≤ n
    · simp only [hn, ↓reduceIte, ih]
      have hIco : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sup_insert, max_comm]
    · simp only [hn, ↓reduceIte]
      have : Finset.Ico 1 (n + 1) = ∅ := by
        ext x; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
      simp [this]

/-! ## Part 4: Computability of All Archimedean Construction Functions -/

lemma computable_archTauMono {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable (archTauMono τ) := by
  unfold archTauMono
  have hf : Computable₂ (fun (_ : ℕ) (d : ℕ) => τ d) := hτc.comp Computable.snd
  exact computable_finset_Icc_sup hf Computable.id

lemma primrec₂_padeCNat : Primrec₂ padeCNat := by
  unfold padeCNat
  exact Primrec.nat_mul.comp (Primrec.const 16)
    (primrec₂_nat_pow.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const 64)
          (primrec₂_nat_pow.comp Primrec.snd (Primrec.const 3)))
        (primrec₂_nat_pow.comp (Primrec.const 256) Primrec.snd))
      Primrec.fst)

lemma primrec_archM : Primrec archM := by
  unfold archM
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 4)
      (primrec₂_nat_pow.comp
        (primrec₂_padeCNat.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)) Primrec.id)
        (Primrec.nat_mul.comp (Primrec.const 2) (primrec₂_nat_pow.comp Primrec.id (Primrec.const 2)))))
    (Primrec.const 2)

lemma primrec₂_c2ArchInvNat : Primrec₂ c2ArchInvNat := by
  unfold c2ArchInvNat
  have hfac : Primrec (fun p : ℕ × ℕ => p.1.factorial) := primrec_nat_factorial.comp Primrec.fst
  have hmax : Primrec (fun p : ℕ × ℕ => max 1 p.1) :=
    primrec₂_nat_max.comp (Primrec.const 1) Primrec.fst
  exact Primrec.nat_mul.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 2) hfac)
      (primrec₂_nat_pow.comp
        (Primrec.nat_mul.comp
          (Primrec.nat_mul.comp
            (Primrec.nat_mul.comp (Primrec.const 2) hmax)
            hfac)
          (primrec_archM.comp Primrec.snd))
        (Primrec.succ.comp Primrec.fst)))
    (primrec₂_nat_pow.comp (Primrec.const 2)
      (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst)
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst))))

lemma primrec₂_c1ArchInvSq : Primrec₂ c1ArchInvSq := by
  unfold c1ArchInvSq
  have hfac : Primrec (fun p : ℕ × ℕ => p.1.factorial) := primrec_nat_factorial.comp Primrec.fst
  exact Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.const 4) (primrec₂_nat_pow.comp hfac (Primrec.const 2)))
    (primrec₂_nat_pow.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) hfac)
        Primrec.snd)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)))

lemma primrec₂_c2ArchInvSq : Primrec₂ c2ArchInvSq := by
  unfold c2ArchInvSq
  exact Primrec.nat_mul.comp
    (primrec₂_c1ArchInvSq.comp Primrec.fst (primrec_archM.comp Primrec.snd))
    (primrec₂_nat_pow.comp (Primrec.const 4)
      (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst)
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst))))

lemma computable_archTTerm :
    Computable (fun x : (ℕ × ℕ) × ℕ => archTTerm x.1.1 x.1.2 x.2) := by
  let P : ((ℕ × ℕ) × ℕ) → ℕ → Prop := fun x K =>
    (4 * x.1.2 ^ 4 * 4 ^ x.1.2 * c2ArchInvSq x.2 x.1.2) ^ (x.1.2 + 2) ≤ K ^ (max 1 x.1.1)
  have hex : ∀ x, ∃ K, P x K := fun x => archTTerm_exists (le_max_left 1 x.1.1) x.1.2 x.2
  have hP : Computable₂ (fun x K => decide (P x K)) := by
    have hD : Computable (fun a : ((ℕ × ℕ) × ℕ) × ℕ => a.1.1.2) :=
      Computable.snd.comp (Computable.fst.comp Computable.fst)
    have hn : Computable (fun a : ((ℕ × ℕ) × ℕ) × ℕ => a.1.2) :=
      Computable.snd.comp Computable.fst
    have ht2 : Computable (fun a : ((ℕ × ℕ) × ℕ) × ℕ => max 1 a.1.1.1) :=
      primrec₂_nat_max.to_comp.comp (Computable.const 1)
        (Computable.fst.comp (Computable.fst.comp Computable.fst))
    have hc2 : Computable (fun a : ((ℕ × ℕ) × ℕ) × ℕ => c2ArchInvSq a.1.2 a.1.1.2) :=
      primrec₂_c2ArchInvSq.to_comp.comp hn hD
    have hlhs : Computable (fun a : ((ℕ × ℕ) × ℕ) × ℕ =>
        (4 * a.1.1.2 ^ 4 * 4 ^ a.1.1.2 * c2ArchInvSq a.1.2 a.1.1.2) ^ (a.1.1.2 + 2)) :=
      primrec₂_nat_pow.to_comp.comp
        (Primrec.nat_mul.to_comp.comp
          (Primrec.nat_mul.to_comp.comp
            (Primrec.nat_mul.to_comp.comp (Computable.const 4)
              (primrec₂_nat_pow.to_comp.comp hD (Computable.const 4)))
            (primrec₂_nat_pow.to_comp.comp (Computable.const 4) hD))
          hc2)
        (Primrec.nat_add.to_comp.comp hD (Computable.const 2))
    have hrhs : Computable (fun a : ((ℕ × ℕ) × ℕ) × ℕ => a.2 ^ (max 1 a.1.1.1)) :=
      primrec₂_nat_pow.to_comp.comp Computable.snd ht2
    exact computable_nat_le.comp hlhs hrhs
  have hfind : Computable (fun x => Nat.find (hex x)) := computable_nat_find hP hex
  have hcond : Computable (fun x : (ℕ × ℕ) × ℕ => decide (1 ≤ x.1.1)) :=
    computable_nat_le.comp (Computable.const 1) (Computable.fst.comp Computable.fst)
  refine (computable_ite hcond hfind (Computable.const 2)).of_eq fun x => ?_
  unfold archTTerm
  by_cases h : 1 ≤ x.1.1
  · simp only [h, ↓reduceIte, ↓reduceDIte]
    exact Nat.find_congr' fun {K} => by simp [P, Nat.max_eq_right h]
  · simp [h]

lemma computable_archT_uniform : Computable₂ (fun t2 D => max 2 ((Finset.Ico 1 D).sup (archTTerm t2 D))) := by
  have ht : Computable₂ (fun (x : ℕ × ℕ) (n : ℕ) => archTTerm x.1 x.2 n) := computable_archTTerm
  have hsup := computable_finset_Ico1_sup ht Computable.snd
  exact primrec₂_nat_max.to_comp.comp (Computable.const 2) hsup

lemma computable_archT {τ : ℕ → ℕ} (_hτc : Computable τ) :
    Computable (archT τ) :=
  (computable_archT_uniform.comp (Computable.const (τ 2)) Computable.id).of_eq fun _ => rfl

/-- Tuple encoding of `ArchEnvState` for `Computable.nat_rec`. -/
private abbrev ArchEnvTuple := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)

private def archEnvToTuple (s : ArchEnvState) : ArchEnvTuple :=
  (((s.epoch, s.deg), (s.qLow, s.qHigh)), (s.hLow, s.hHigh))

private def archEnvTupleStep (τ : ℕ → ℕ) (t : ArchEnvTuple) : ArchEnvTuple :=
  let ep := t.1.1.1
  let dg := t.1.1.2
  let hL := t.2.1
  let hH := t.2.2
  let nextEpoch :=
    if dg < ep then ep
    else if archT τ (ep + 1) ≤ hL then ep + 1
    else ep
  let nextDeg := if dg < ep then dg + 1 else 2
  let nextQLow := 32 * hL ^ (τ dg)
  let nextQHigh := 64 * hH ^ (τ dg)
  (((nextEpoch, nextDeg), (nextQLow, nextQHigh)),
   (archM nextDeg * nextQLow ^ nextDeg, 2 * archM nextDeg * (4 * nextQHigh) ^ nextDeg))

private lemma archEnvToTuple_step (τ : ℕ → ℕ) (s : ArchEnvState) :
    archEnvToTuple (archEnvStep τ s) = archEnvTupleStep τ (archEnvToTuple s) := by
  rfl

private lemma computable_archEnvToTuple {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable (fun k => archEnvToTuple (archEnv τ k)) := by
  have hT := computable_archT hτc
  have hpow : Computable₂ (fun a b : ℕ => a ^ b) := primrec₂_nat_pow.to_comp
  have hmul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
  have hep : Computable (fun t : ArchEnvTuple => t.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hdg : Computable (fun t : ArchEnvTuple => t.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hhL : Computable (fun t : ArchEnvTuple => t.2.1) :=
    Computable.fst.comp Computable.snd
  have hhH : Computable (fun t : ArchEnvTuple => t.2.2) :=
    Computable.snd.comp Computable.snd
  have hlt : Computable (fun t : ArchEnvTuple => decide (t.1.1.2 < t.1.1.1)) :=
    computable_nat_lt.comp hdg hep
  have hgate : Computable (fun t : ArchEnvTuple => decide (archT τ (t.1.1.1 + 1) ≤ t.2.1)) :=
    computable_nat_le.comp (hT.comp (Primrec.succ.to_comp.comp hep)) hhL
  have hnextEp : Computable (fun t : ArchEnvTuple =>
      if t.1.1.2 < t.1.1.1 then t.1.1.1
      else if archT τ (t.1.1.1 + 1) ≤ t.2.1 then t.1.1.1 + 1
      else t.1.1.1) :=
    computable_ite hlt hep
      (computable_ite hgate (Primrec.succ.to_comp.comp hep) hep)
  have hnextDg : Computable (fun t : ArchEnvTuple =>
      if t.1.1.2 < t.1.1.1 then t.1.1.2 + 1 else 2) :=
    computable_ite hlt (Primrec.succ.to_comp.comp hdg) (Computable.const 2)
  have hτdg : Computable (fun t : ArchEnvTuple => τ t.1.1.2) := hτc.comp hdg
  have hnextQL : Computable (fun t : ArchEnvTuple => 32 * t.2.1 ^ (τ t.1.1.2)) :=
    hmul.comp (Computable.const 32) (hpow.comp hhL hτdg)
  have hnextQH : Computable (fun t : ArchEnvTuple => 64 * t.2.2 ^ (τ t.1.1.2)) :=
    hmul.comp (Computable.const 64) (hpow.comp hhH hτdg)
  have hMnext : Computable (fun t : ArchEnvTuple =>
      archM (if t.1.1.2 < t.1.1.1 then t.1.1.2 + 1 else 2)) :=
    primrec_archM.to_comp.comp hnextDg
  have hnextHL := hmul.comp hMnext (hpow.comp hnextQL hnextDg)
  have hnextHH := hmul.comp (hmul.comp (Computable.const 2) hMnext)
    (hpow.comp (hmul.comp (Computable.const 4) hnextQH) hnextDg)
  have hstep : Computable (archEnvTupleStep τ) :=
    ((hnextEp.pair hnextDg).pair (hnextQL.pair hnextQH)).pair (hnextHL.pair hnextHH)
  have hstep2 : Computable₂ (fun (_ : ℕ) (p : ℕ × ArchEnvTuple) => archEnvTupleStep τ p.2) :=
    hstep.comp (Computable.snd.comp Computable.snd)
  have hrec := Computable.nat_rec Computable.id (Computable.const (archEnvToTuple archEnvInit)) hstep2
  refine hrec.of_eq fun k => ?_
  dsimp only [id]
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [archEnv, archEnvToTuple_step]
    exact congrArg (archEnvTupleStep τ) ih

lemma computable_archEnv_epoch {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable (fun k => (archEnv τ k).epoch) :=
  (Computable.fst.comp (Computable.fst.comp Computable.fst)).comp (computable_archEnvToTuple hτc)

lemma computable_archEnv_deg {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable (fun k => (archEnv τ k).deg) :=
  (Computable.snd.comp (Computable.fst.comp Computable.fst)).comp (computable_archEnvToTuple hτc)

lemma computable_archEnv_qLow {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable (fun k => (archEnv τ k).qLow) :=
  (Computable.fst.comp (Computable.snd.comp Computable.fst)).comp (computable_archEnvToTuple hτc)

lemma computable_archEnv_qHigh {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable (fun k => (archEnv τ k).qHigh) :=
  (Computable.snd.comp (Computable.snd.comp Computable.fst)).comp (computable_archEnvToTuple hτc)

lemma computable_archEnv_hLow {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable (fun k => (archEnv τ k).hLow) :=
  (Computable.fst.comp Computable.snd).comp (computable_archEnvToTuple hτc)

lemma computable_archEnv_hHigh {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable (fun k => (archEnv τ k).hHigh) :=
  (Computable.snd.comp Computable.snd).comp (computable_archEnvToTuple hτc)

lemma computable_archK0 {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (hτc : Computable τ) :
    Computable (archK0 τ hτ) := by
  have hdeg := computable_archEnv_deg hτc
  have hex : ∀ n : ℕ, ∃ k : ℕ, 0 ≤ k ∧ (archEnv τ k).deg = max 1 n + 1 := fun n =>
    lemma_4_2_i hτ (show 2 ≤ max 1 n + 1 by omega) 0
  have hpred : Computable₂ (fun n k : ℕ => decide (0 ≤ k ∧ (archEnv τ k).deg = max 1 n + 1)) := by
    have h1 : Computable₂ (fun n k : ℕ => decide ((archEnv τ k).deg = max 1 n + 1)) :=
      computable_nat_eq.comp (hdeg.comp Computable.snd)
        (Primrec.succ.to_comp.comp (primrec₂_nat_max.to_comp.comp (Computable.const 1) Computable.fst))
    exact h1.of_eq fun p => by simp
  have hfind : Computable (fun n => Nat.find (hex n)) := computable_nat_find hpred hex
  have hite : Computable (fun n => if 1 ≤ n then Nat.find (hex n) else 0) :=
    computable_ite (computable_nat_le.comp (Computable.const 1) Computable.id)
      hfind (Computable.const 0)
  refine hite.of_eq fun n => ?_
  unfold archK0
  by_cases hn : 1 ≤ n
  · simp only [hn, ↓reduceIte, ↓reduceDIte]
    have hmax : max 1 n = n := Nat.max_eq_right hn
    congr 1
    funext k
    simp [hmax]
  · simp [hn]

/-! ### Computability of `approxEta` -/

private def approxEtaStepPair (d : ℕ) (st : (ℤ × ℕ) × (ℤ × ℕ)) : (ℤ × ℕ) × (ℤ × ℕ) :=
  let lo := st.1
  let hi := st.2
  let mid := ratDivPair (ratAddPair lo hi) ((2 : ℤ), (1 : ℕ))
  let md := (((archM d : ℕ) : ℤ), (1 : ℕ))
  let md1 := (((archM d + 1 : ℕ) : ℤ), (1 : ℕ))
  let lhs := ratMulPair md (ratPowPair mid d)
  bif ratLeBool lhs md1 then (mid, hi) else (lo, mid)

private lemma approxEtaStepPair_eq (d : ℕ) (lo hi : ℚ) :
    approxEtaStepPair d (ratPair lo, ratPair hi) =
      let mid := (lo + hi) / 2
      if (archM d : ℚ) * mid ^ d ≤ (archM d : ℚ) + 1 then (ratPair mid, ratPair hi)
      else (ratPair lo, ratPair mid) := by
  unfold approxEtaStepPair
  dsimp only
  have h2 : ((2 : ℤ), (1 : ℕ)) = ratPair (2 : ℚ) := rfl
  have hmd : (((archM d : ℕ) : ℤ), (1 : ℕ)) = ratPair (archM d : ℚ) := by
    unfold ratPair; simp
  have hmd1 : (((archM d + 1 : ℕ) : ℤ), (1 : ℕ)) = ratPair ((archM d : ℚ) + 1) := by
    unfold ratPair
    have hcast : ((archM d : ℚ) + 1) = (((archM d + 1 : ℕ) : ℚ)) := by push_cast; rfl
    rw [hcast, Rat.num_natCast, Rat.den_natCast]
  rw [h2, hmd, hmd1, ratAddPair_eq, ratDivPair_eq, ratPowPair_eq, ratMulPair_eq, ratLeBool_eq]
  by_cases h : (archM d : ℚ) * ((lo + hi) / 2) ^ d ≤ (archM d : ℚ) + 1 <;> simp [h]

private lemma approxEtaAux_eq_iterate (d n : ℕ) (lo hi : ℚ) :
    ratPair (approxEtaAux d n lo hi) =
      ((approxEtaStepPair d)^[n] (ratPair lo, ratPair hi)).1 := by
  induction n generalizing lo hi with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, approxEtaStepPair_eq]
    unfold approxEtaAux
    dsimp only
    split_ifs <;> exact ih _ _

private lemma primrec₂_approxEtaPair : Primrec₂ (fun d prec => ratPair (approxEta d prec)) := by
  have hstep : Primrec₂ (fun (d : ℕ) (p : ℕ × ((ℤ × ℕ) × (ℤ × ℕ))) =>
      approxEtaStepPair d p.2) := by
    unfold approxEtaStepPair
    have hlo : Primrec (fun x : ℕ × (ℕ × ((ℤ × ℕ) × (ℤ × ℕ))) => x.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hhi : Primrec (fun x : ℕ × (ℕ × ((ℤ × ℕ) × (ℤ × ℕ))) => x.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hmid : Primrec (fun x : ℕ × (ℕ × ((ℤ × ℕ) × (ℤ × ℕ))) =>
        ratDivPair (ratAddPair x.2.2.1 x.2.2.2) ((2 : ℤ), (1 : ℕ))) :=
      primrec₂_ratDivPair.comp (primrec₂_ratAddPair.comp hlo hhi) (Primrec.const ((2 : ℤ), (1 : ℕ)))
    have hmd : Primrec (fun x : ℕ × (ℕ × ((ℤ × ℕ) × (ℤ × ℕ))) =>
        (((archM x.1 : ℕ) : ℤ), (1 : ℕ))) :=
      (primrec_int_ofNat.comp (primrec_archM.comp Primrec.fst)).pair (Primrec.const 1)
    have hmd1 : Primrec (fun x : ℕ × (ℕ × ((ℤ × ℕ) × (ℤ × ℕ))) =>
        (((archM x.1 + 1 : ℕ) : ℤ), (1 : ℕ))) :=
      (primrec_int_ofNat.comp (Primrec.succ.comp (primrec_archM.comp Primrec.fst))).pair (Primrec.const 1)
    have hlhs : Primrec (fun x : ℕ × (ℕ × ((ℤ × ℕ) × (ℤ × ℕ))) =>
        ratMulPair (((archM x.1 : ℕ) : ℤ), (1 : ℕ))
          (ratPowPair (ratDivPair (ratAddPair x.2.2.1 x.2.2.2) ((2 : ℤ), (1 : ℕ))) x.1)) :=
      primrec₂_ratMulPair.comp hmd (primrec₂_ratPowPair.comp hmid Primrec.fst)
    exact Primrec.cond (primrec₂_ratLeBool.comp hlhs hmd1) (hmid.pair hhi) (hlo.pair hmid)
  have hrec := Primrec.nat_rec (f := fun _ : ℕ => (((1 : ℤ), (1 : ℕ)), ((2 : ℤ), (1 : ℕ))))
    (Primrec.const (((1 : ℤ), (1 : ℕ)), ((2 : ℤ), (1 : ℕ)))) hstep
  have hres : Primrec₂ (fun d prec =>
      (Nat.rec (motive := fun _ => (ℤ × ℕ) × (ℤ × ℕ)) (((1 : ℤ), (1 : ℕ)), ((2 : ℤ), (1 : ℕ)))
        (fun _ ih => approxEtaStepPair d ih) prec).1) :=
    Primrec.fst.comp hrec
  refine hres.of_eq fun d prec => ?_
  unfold approxEta
  rw [approxEtaAux_eq_iterate]
  have h1 : ratPair (1 : ℚ) = ((1 : ℤ), (1 : ℕ)) := rfl
  have h2 : ratPair (2 : ℚ) = ((2 : ℤ), (1 : ℕ)) := rfl
  rw [h1, h2]
  congr 1
  induction prec with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact congrArg (approxEtaStepPair d) ih

lemma computableRat₂_approxEta : ComputableRat₂ approxEta :=
  (computableRat₂_iff approxEta).mpr primrec₂_approxEtaPair.to_comp

/-! ### Computability of `polyHeight (archTranslatePolyComp ...)` and `archTreeData` -/

private lemma polyHeight_archTranslatePolyComp_eq (d m q : ℕ) (p_int : ℤ) :
    polyHeight (archTranslatePolyComp d m q p_int) =
      (Finset.range (d + 1)).sup (fun j => (archTranslateCoeff d m q p_int j).natAbs) := by
  unfold polyHeight
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    have hcoeff : (archTranslatePolyComp d m q p_int).coeff j = archTranslateCoeff d m q p_int j := rfl
    have hne : archTranslateCoeff d m q p_int j ≠ 0 := by
      rw [← hcoeff]
      exact Polynomial.mem_support_iff.mp hj
    have hj_mem : j ∈ Finset.range (d + 1) := by
      rw [Finset.mem_range]
      by_contra h
      simp [archTranslateCoeff, show ¬ j ≤ d by omega] at hne
    rw [hcoeff]
    exact Finset.le_sup (f := fun j => (archTranslateCoeff d m q p_int j).natAbs) hj_mem
  · apply Finset.sup_le
    intro j _
    by_cases h0 : (archTranslatePolyComp d m q p_int).coeff j = 0
    · have hc : archTranslateCoeff d m q p_int j = 0 := h0
      simp [hc]
    · have hj_supp : j ∈ (archTranslatePolyComp d m q p_int).support :=
        Polynomial.mem_support_iff.mpr h0
      exact Finset.le_sup (f := fun j => ((archTranslatePolyComp d m q p_int).coeff j).natAbs) hj_supp

private lemma primrec_archTranslatePolyHeight :
    Primrec (fun x : ((ℕ × ℕ) × (ℕ × ℤ)) =>
      polyHeight (archTranslatePolyComp x.1.1 x.1.2 x.2.1 x.2.2)) := by
  have hcoeff : Primrec₂ (fun (x : (ℕ × ℕ) × (ℕ × ℤ)) (j : ℕ) =>
      (archTranslateCoeff x.1.1 x.1.2 x.2.1 x.2.2 j).natAbs) := by
    unfold archTranslateCoeff
    have hd : Primrec (fun p : ((ℕ × ℕ) × (ℕ × ℤ)) × ℕ => p.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hm : Primrec (fun p : ((ℕ × ℕ) × (ℕ × ℤ)) × ℕ => p.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hq : Primrec (fun p : ((ℕ × ℕ) × (ℕ × ℤ)) × ℕ => p.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hp : Primrec (fun p : ((ℕ × ℕ) × (ℕ × ℤ)) × ℕ => p.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hj : Primrec (fun p : ((ℕ × ℕ) × (ℕ × ℤ)) × ℕ => p.2) := Primrec.snd
    have hterm : Primrec (fun p : ((ℕ × ℕ) × (ℕ × ℤ)) × ℕ =>
        (p.1.1.2 : ℤ) * (p.1.1.1.choose p.2 : ℤ) * (p.1.2.1 : ℤ) ^ p.2 *
          (-p.1.2.2) ^ (p.1.1.1 - p.2) - if p.2 = 0 then (p.1.1.2 : ℤ) + 1 else 0) :=
      primrec₂_int_sub.comp
        (primrec₂_int_mul.comp
          (primrec₂_int_mul.comp
            (primrec₂_int_mul.comp (primrec_int_ofNat.comp hm)
              (primrec_int_ofNat.comp (primrec₂_nat_choose.comp hd hj)))
            (primrec₂_int_pow.comp (primrec_int_ofNat.comp hq) hj))
          (primrec₂_int_pow.comp (primrec_int_neg.comp hp) (Primrec.nat_sub.comp hd hj)))
        (Primrec.ite (Primrec.eq.comp hj (Primrec.const 0))
          (primrec₂_int_add.comp (primrec_int_ofNat.comp hm) (Primrec.const (1 : ℤ)))
          (Primrec.const (0 : ℤ)))
    exact primrec_int_natAbs.comp (Primrec.ite (Primrec.nat_le.comp hj hd) hterm (Primrec.const (0 : ℤ)))
  have hstep : Primrec₂ (fun (x : (ℕ × ℕ) × (ℕ × ℤ)) (p : ℕ × ℕ) =>
      max p.2 (archTranslateCoeff x.1.1 x.1.2 x.2.1 x.2.2 p.1).natAbs) :=
    primrec₂_nat_max.comp (Primrec.snd.comp Primrec.snd)
      (hcoeff.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
  have hrec := Primrec.nat_rec'
    (Primrec.succ.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const 0) hstep
  refine hrec.of_eq fun x => ?_
  rw [polyHeight_archTranslatePolyComp_eq]
  have haux : ∀ n : ℕ,
      Nat.rec (motive := fun _ => ℕ) 0
        (fun j acc => max acc (archTranslateCoeff x.1.1 x.1.2 x.2.1 x.2.2 j).natAbs) n =
        (Finset.range n).sup (fun j => (archTranslateCoeff x.1.1 x.1.2 x.2.1 x.2.2 j).natAbs) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      dsimp only
      rw [Finset.range_add_one, Finset.sup_insert, max_comm, ih]
  exact haux (x.1.1 + 1)

/-- Compact `(exp, pInt, height)` triple of `ArchTreeData`. -/
private abbrev ArchTreeTriple := (ℕ × ℤ) × ℕ

private def archTreeToTriple (d : ArchTreeData) : ArchTreeTriple :=
  ((d.exp, d.pInt), d.height)

private def archTreeTripleStep (τ : ℕ → ℕ) (bits : List Bool) (k : ℕ)
    (prev : ArchTreeTriple) : ArchTreeTriple :=
  let prevExp := prev.1.1
  let prevPInt := prev.1.2
  let prevHeight := prev.2
  let dPrev := (archEnv τ k).deg
  let dCur := (archEnv τ (k + 1)).deg
  let eCur := Nat.clog 2 (32 * prevHeight ^ (τ dPrev))
  let prec := eCur + 2
  let etaPrevHi := ratAddPair (ratPair (approxEta dPrev prec))
    (ratPowPair ((1 : ℤ), (2 : ℕ)) prec)
  let prevValHi := ratDivPair (ratAddPair (prevPInt, 1) etaPrevHi)
    (((2 ^ prevExp : ℕ) : ℤ), 1)
  let bitQ : ℤ × ℕ := bif bits.getD k false then (1, 1) else (0, 1)
  let numTerm := ratAddPair (1, 1) (ratMulPair (2, 1) bitQ)
  let stepQ := ratMulPair (ratDivPair numTerm (8, 1))
    (ratInvPair (ratPowPair ((prevHeight : ℤ), 1) (τ dPrev)))
  let targetHi := ratAddPair prevValHi stepQ
  let etaCurLo := ratPair (approxEta dCur prec)
  let pCur : ℤ := ratFloorPair (ratSubPair
    (ratMulPair (((2 ^ eCur : ℕ) : ℤ), 1) targetHi) etaCurLo) + 1
  let hCur := polyHeight (archTranslatePolyComp dCur (archM dCur) (2 ^ eCur) pCur)
  ((eCur, pCur), hCur)

private lemma archTreeToTriple_step (τ : ℕ → ℕ) (bits : List Bool) (k : ℕ) :
    archTreeToTriple (archTreeData τ (fun i => bits.getD i false) (k + 1)) =
      archTreeTripleStep τ bits k (archTreeToTriple (archTreeData τ (fun i => bits.getD i false) k)) := by
  set prev := archTreeData τ (fun i => bits.getD i false) k
  conv_lhs => rw [archTreeData]
  unfold archTreeToTriple archTreeTripleStep
  dsimp only [prev]
  have h12 : ((1 : ℤ), (2 : ℕ)) = ratPair ((2 : ℚ)⁻¹) := by
    unfold ratPair; norm_num
  have hprevP : (prev.pInt, (1 : ℕ)) = ratPair (prev.pInt : ℚ) := by
    unfold ratPair; simp
  have hpowPrev : (((2 ^ prev.exp : ℕ) : ℤ), (1 : ℕ)) = ratPair ((2 ^ prev.exp : ℚ)) := by
    unfold ratPair
    have : ((2 ^ prev.exp : ℕ) : ℚ) = (2 ^ prev.exp : ℚ) := by push_cast; rfl
    rw [← this]; simp
  have hbit : (bif bits.getD k false then ((1 : ℤ), (1 : ℕ)) else ((0 : ℤ), (1 : ℕ))) =
      ratPair (if bits.getD k false then (1 : ℚ) else 0) := by
    cases bits.getD k false <;> rfl
  have h1 : ((1 : ℤ), (1 : ℕ)) = ratPair (1 : ℚ) := rfl
  have h2 : ((2 : ℤ), (1 : ℕ)) = ratPair (2 : ℚ) := rfl
  have h8 : ((8 : ℤ), (1 : ℕ)) = ratPair (8 : ℚ) := rfl
  have hH : ((prev.height : ℤ), (1 : ℕ)) = ratPair (prev.height : ℚ) := by
    unfold ratPair; simp
  have hpowCur : (((2 ^ Nat.clog 2 (32 * prev.height ^ τ (archEnv τ k).deg) : ℕ) : ℤ), (1 : ℕ)) =
      ratPair ((2 ^ Nat.clog 2 (32 * prev.height ^ τ (archEnv τ k).deg) : ℚ)) := by
    unfold ratPair
    have : ((2 ^ Nat.clog 2 (32 * prev.height ^ τ (archEnv τ k).deg) : ℕ) : ℚ) =
        (2 ^ Nat.clog 2 (32 * prev.height ^ τ (archEnv τ k).deg) : ℚ) := by push_cast; rfl
    rw [← this]; simp
  rw [h12, hprevP, hpowPrev, hbit, h1, h2, h8, hH, hpowCur]
  rw [ratPowPair_eq, ratAddPair_eq, ratAddPair_eq, ratDivPair_eq,
      ratMulPair_eq, ratAddPair_eq, ratDivPair_eq, ratPowPair_eq, ratInvPair_eq,
      ratMulPair_eq, ratAddPair_eq, ratMulPair_eq, ratSubPair_eq, ratFloorPair_eq]

private abbrev ArchTreeStepIn := List Bool × (ℕ × ArchTreeTriple)

private def archStepECur (τ : ℕ → ℕ) (x : ArchTreeStepIn) : ℕ :=
  Nat.clog 2 (32 * x.2.2.2 ^ τ (archEnv τ x.2.1).deg)

private def archStepEtaPrevHi (τ : ℕ → ℕ) (x : ArchTreeStepIn) : ℤ × ℕ :=
  let prec := archStepECur τ x + 2
  ratAddPair (ratPair (approxEta (archEnv τ x.2.1).deg prec))
    (ratPowPair ((1 : ℤ), (2 : ℕ)) prec)

private def archStepPrevValHi (τ : ℕ → ℕ) (x : ArchTreeStepIn) : ℤ × ℕ :=
  ratDivPair (ratAddPair (x.2.2.1.2, 1) (archStepEtaPrevHi τ x))
    (((2 ^ x.2.2.1.1 : ℕ) : ℤ), 1)

private def archStepQ (τ : ℕ → ℕ) (x : ArchTreeStepIn) : ℤ × ℕ :=
  let bitQ : ℤ × ℕ := bif x.1.getD x.2.1 false then ((1 : ℤ), (1 : ℕ)) else ((0 : ℤ), (1 : ℕ))
  ratMulPair (ratDivPair (ratAddPair (1, 1) (ratMulPair (2, 1) bitQ)) (8, 1))
    (ratInvPair (ratPowPair ((x.2.2.2 : ℤ), 1) (τ (archEnv τ x.2.1).deg)))

private def archStepPCur (τ : ℕ → ℕ) (x : ArchTreeStepIn) : ℤ :=
  let eCur := archStepECur τ x
  let prec := eCur + 2
  let targetHi := ratAddPair (archStepPrevValHi τ x) (archStepQ τ x)
  let etaCurLo := ratPair (approxEta (archEnv τ (x.2.1 + 1)).deg prec)
  ratFloorPair (ratSubPair (ratMulPair (((2 ^ eCur : ℕ) : ℤ), 1) targetHi) etaCurLo) + 1

private def archStepHCur (τ : ℕ → ℕ) (x : ArchTreeStepIn) : ℕ :=
  let dCur := (archEnv τ (x.2.1 + 1)).deg
  polyHeight (archTranslatePolyComp dCur (archM dCur) (2 ^ archStepECur τ x) (archStepPCur τ x))

private lemma computable_archStepECur {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable (archStepECur τ) := by
  have hk : Computable (fun x : ArchTreeStepIn => x.2.1) := Computable.fst.comp Computable.snd
  have hprevH : Computable (fun x : ArchTreeStepIn => x.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hτdPrev : Computable (fun x : ArchTreeStepIn => τ (archEnv τ x.2.1).deg) :=
    hτc.comp ((computable_archEnv_deg hτc).comp hk)
  exact primrec_nat_clog2.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 32)
      (primrec₂_nat_pow.to_comp.comp hprevH hτdPrev))

private lemma computable_archStepEtaPrevHi {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable (archStepEtaPrevHi τ) := by
  have hk : Computable (fun x : ArchTreeStepIn => x.2.1) := Computable.fst.comp Computable.snd
  have hdPrev : Computable (fun x : ArchTreeStepIn => (archEnv τ x.2.1).deg) :=
    (computable_archEnv_deg hτc).comp hk
  have hprec : Computable (fun x : ArchTreeStepIn => archStepECur τ x + 2) :=
    Primrec.nat_add.to_comp.comp (computable_archStepECur hτc) (Computable.const 2)
  exact primrec₂_ratAddPair.to_comp.comp
    (primrec₂_approxEtaPair.to_comp.comp hdPrev hprec)
    (primrec₂_ratPowPair.to_comp.comp (Computable.const ((1 : ℤ), (2 : ℕ))) hprec)

private lemma computable_archStepPrevValHi {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable (archStepPrevValHi τ) := by
  have hprevExp : Computable (fun x : ArchTreeStepIn => x.2.2.1.1) :=
    Computable.fst.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))
  have hprevPInt : Computable (fun x : ArchTreeStepIn => x.2.2.1.2) :=
    Computable.snd.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))
  exact primrec₂_ratDivPair.to_comp.comp
    (primrec₂_ratAddPair.to_comp.comp (hprevPInt.pair (Computable.const 1))
      (computable_archStepEtaPrevHi hτc))
    ((primrec_int_ofNat.to_comp.comp
      (primrec₂_nat_pow.to_comp.comp (Computable.const 2) hprevExp)).pair (Computable.const 1))

private lemma computable_archStepQ {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable (archStepQ τ) := by
  have hbits : Computable (fun x : ArchTreeStepIn => x.1) := Computable.fst
  have hk : Computable (fun x : ArchTreeStepIn => x.2.1) := Computable.fst.comp Computable.snd
  have hprevH : Computable (fun x : ArchTreeStepIn => x.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hτdPrev : Computable (fun x : ArchTreeStepIn => τ (archEnv τ x.2.1).deg) :=
    hτc.comp ((computable_archEnv_deg hτc).comp hk)
  have hbitQ : Computable (fun x : ArchTreeStepIn =>
      bif x.1.getD x.2.1 false then ((1 : ℤ), (1 : ℕ)) else ((0 : ℤ), (1 : ℕ))) :=
    Computable.cond ((Primrec.list_getD false).to_comp.comp hbits hk)
      (Computable.const ((1 : ℤ), (1 : ℕ))) (Computable.const ((0 : ℤ), (1 : ℕ)))
  exact primrec₂_ratMulPair.to_comp.comp
    (primrec₂_ratDivPair.to_comp.comp
      (primrec₂_ratAddPair.to_comp.comp (Computable.const ((1 : ℤ), (1 : ℕ)))
        (primrec₂_ratMulPair.to_comp.comp (Computable.const ((2 : ℤ), (1 : ℕ))) hbitQ))
      (Computable.const ((8 : ℤ), (1 : ℕ))))
    (primrec_ratInvPair.to_comp.comp
      (primrec₂_ratPowPair.to_comp.comp
        ((primrec_int_ofNat.to_comp.comp hprevH).pair (Computable.const 1)) hτdPrev))

private lemma computable_archStepPCur {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable (archStepPCur τ) := by
  have hk : Computable (fun x : ArchTreeStepIn => x.2.1) := Computable.fst.comp Computable.snd
  have hdCur : Computable (fun x : ArchTreeStepIn => (archEnv τ (x.2.1 + 1)).deg) :=
    (computable_archEnv_deg hτc).comp (Primrec.succ.to_comp.comp hk)
  have heCur := computable_archStepECur hτc
  have hprec : Computable (fun x : ArchTreeStepIn => archStepECur τ x + 2) :=
    Primrec.nat_add.to_comp.comp heCur (Computable.const 2)
  have htargetHi := primrec₂_ratAddPair.to_comp.comp
    (computable_archStepPrevValHi hτc) (computable_archStepQ hτc)
  exact primrec₂_int_add.to_comp.comp
    (primrec_ratFloorPair.to_comp.comp
      (primrec₂_ratSubPair.to_comp.comp
        (primrec₂_ratMulPair.to_comp.comp
          ((primrec_int_ofNat.to_comp.comp
            (primrec₂_nat_pow.to_comp.comp (Computable.const 2) heCur)).pair (Computable.const 1))
          htargetHi)
        (primrec₂_approxEtaPair.to_comp.comp hdCur hprec)))
    (Computable.const (1 : ℤ))

private lemma computable_archStepHCur {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable (archStepHCur τ) := by
  have hk : Computable (fun x : ArchTreeStepIn => x.2.1) := Computable.fst.comp Computable.snd
  have hdCur : Computable (fun x : ArchTreeStepIn => (archEnv τ (x.2.1 + 1)).deg) :=
    (computable_archEnv_deg hτc).comp (Primrec.succ.to_comp.comp hk)
  have harg : Computable (fun x : ArchTreeStepIn =>
      (((archEnv τ (x.2.1 + 1)).deg, archM (archEnv τ (x.2.1 + 1)).deg),
        (2 ^ archStepECur τ x, archStepPCur τ x))) :=
    (hdCur.pair (primrec_archM.to_comp.comp hdCur)).pair
      ((primrec₂_nat_pow.to_comp.comp (Computable.const 2) (computable_archStepECur hτc)).pair
        (computable_archStepPCur hτc))
  exact (primrec_archTranslatePolyHeight.to_comp.comp harg).of_eq fun x => rfl

private lemma computable_archTreeTripleStep {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable₂ (fun (bits : List Bool) (p : ℕ × ArchTreeTriple) =>
      archTreeTripleStep τ bits p.1 p.2) := by
  exact (((computable_archStepECur hτc).pair (computable_archStepPCur hτc)).pair
    (computable_archStepHCur hτc)).of_eq fun x => rfl

private lemma computable₂_archTreeToTriple {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable₂ (fun (bits : List Bool) (k : ℕ) =>
      archTreeToTriple (archTreeData τ (fun i => bits.getD i false) k)) := by
  have hstep := computable_archTreeTripleStep hτc
  let init : ArchTreeTriple := archTreeToTriple (archTreeData τ (fun _ => false) 0)
  have hstep2 : Computable₂ (fun (a : List Bool × ℕ) (p : ℕ × ArchTreeTriple) =>
      archTreeTripleStep τ a.1 p.1 p.2) :=
    hstep.comp (Computable.fst.comp Computable.fst) Computable.snd
  have hrec := Computable.nat_rec Computable.snd (Computable.const init) hstep2
  refine hrec.of_eq fun p => ?_
  rcases p with ⟨bits, k⟩
  dsimp only
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [archTreeToTriple_step]
    exact congrArg (archTreeTripleStep τ bits k) ih

lemma computable₂_archTreeData_exp {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable₂ (fun (bits : List Bool) (k : ℕ) =>
      (archTreeData τ (fun i => bits.getD i false) k).exp) :=
  (Computable.fst.comp Computable.fst).comp (computable₂_archTreeToTriple hτc)

lemma computable₂_archTreeData_pInt {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable₂ (fun (bits : List Bool) (k : ℕ) =>
      (archTreeData τ (fun i => bits.getD i false) k).pInt) :=
  (Computable.snd.comp Computable.fst).comp (computable₂_archTreeToTriple hτc)

lemma computable₂_archTreeData_height {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable₂ (fun (bits : List Bool) (k : ℕ) =>
      (archTreeData τ (fun i => bits.getD i false) k).height) :=
  Computable.snd.comp (computable₂_archTreeToTriple hτc)

lemma computable_archE {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable (archE τ) := by
  unfold archE
  have hf : Computable₂ (fun (_ : ℕ) (d : ℕ) => d * τ d) :=
    Primrec.nat_mul.to_comp.comp Computable.snd (hτc.comp Computable.snd)
  exact computable_finset_Icc_prod hf Computable.id

lemma computable_archMStar {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable (archMStar τ) := by
  unfold archMStar
  have hf : Computable₂ (fun (_ : ℕ) (d : ℕ) => 64 * (2 * archM d * 4 ^ d) ^ (τ d)) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 64)
      (primrec₂_nat_pow.to_comp.comp
        (Primrec.nat_mul.to_comp.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const 2) (primrec_archM.to_comp.comp Computable.snd))
          (primrec₂_nat_pow.to_comp.comp (Computable.const 4) Computable.snd))
        (hτc.comp Computable.snd))
  exact primrec₂_nat_max.to_comp.comp (Computable.const 64)
    (computable_finset_Icc_sup hf Computable.id)

lemma computable_archK1 {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable (archK1 τ) := by
  unfold archK1
  have hE := computable_archE hτc
  have hM := computable_archMStar hτc
  exact Primrec.nat_mul.to_comp.comp
    (primrec₂_nat_pow.to_comp.comp (Computable.const 64) hE)
    (primrec₂_nat_pow.to_comp.comp hM (Primrec.nat_mul.to_comp.comp Computable.id hE))

/-! ## Part 5: The Four Main Computability Exports -/

theorem computableRat_archCRat {τ : ℕ → ℕ} (hτc : Computable τ) :
    ComputableRat (archCRat τ) := by
  rw [computableRat_iff]
  have hE := computable_archE hτc
  have hnum : Computable (fun n : ℕ =>
      ((2 * n * (2 * n + 3) ^ 2 * archE τ n + 4 * n + 6 : ℕ) : ℤ)) :=
    primrec_int_ofNat.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_mul.to_comp.comp
            (Primrec.nat_mul.to_comp.comp
              (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id)
              (primrec₂_nat_pow.to_comp.comp
                (Primrec.nat_add.to_comp.comp
                  (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id)
                  (Computable.const 3))
                (Computable.const 2)))
            hE)
          (Primrec.nat_mul.to_comp.comp (Computable.const 4) Computable.id))
        (Computable.const 6))
  have hrat : Computable (fun n : ℕ =>
      ratNorm ((2 * n * (2 * n + 3) ^ 2 * archE τ n + 4 * n + 6 : ℕ) : ℤ) 4) :=
    primrec₂_ratNorm.to_comp.comp hnum (Computable.const 4)
  refine hrat.of_eq fun n => ?_
  rw [ratNorm_eq]
  congr 1
  unfold archCRat
  push_cast
  ring

theorem computableRat_archcRat {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (hτc : Computable τ) :
    ComputableRat (archcRat τ hτ) := by
  rw [computableRat_iff]
  have hK0 := computable_archK0 hτ hτc
  have hqH : Computable (fun n => (archEnv τ (archK0 τ hτ n)).qHigh) :=
    (computable_archEnv_qHigh hτc).comp hK0
  have hK1 := computable_archK1 hτc
  have hc2 : Computable (fun n => c2ArchInvNat n (n + 1)) :=
    primrec₂_c2ArchInvNat.to_comp.comp Computable.id Primrec.succ.to_comp
  have hden : Computable (fun n : ℕ =>
      2 * c2ArchInvNat n (n + 1) *
        (max (archEnv τ (archK0 τ hτ n)).qHigh (archK1 τ n)) ^ (n * (n + 2))) :=
    Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) hc2)
      (primrec₂_nat_pow.to_comp.comp
        (primrec₂_nat_max.to_comp.comp hqH hK1)
        (Primrec.nat_mul.to_comp.comp Computable.id
          (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))))
  have hrat : Computable (fun n : ℕ =>
      if 1 ≤ n then ratNorm 1 (2 * c2ArchInvNat n (n + 1) *
        (max (archEnv τ (archK0 τ hτ n)).qHigh (archK1 τ n)) ^ (n * (n + 2)))
      else ((1 : ℤ), (1 : ℕ))) :=
    computable_ite (computable_nat_le.comp (Computable.const 1) Computable.id)
      (primrec₂_ratNorm.to_comp.comp (Computable.const (1 : ℤ)) hden)
      (Computable.const ((1 : ℤ), (1 : ℕ)))
  refine hrat.of_eq fun n => ?_
  unfold archcRat
  by_cases hn : 1 ≤ n
  · simp only [hn, ↓reduceIte]
    rw [ratNorm_eq]
    congr 1
    simp
  · simp [hn, ratPair]

theorem computable_archModulus : Computable archModulus :=
  Computable.id

theorem computableRat_archRatApproxPrefix {τ : ℕ → ℕ} (hτc : Computable τ) :
    ComputableRat₂ (archRatApproxPrefix τ) := by
  rw [computableRat₂_iff]
  have hexp := computable₂_archTreeData_exp hτc
  have hpInt := computable₂_archTreeData_pInt hτc
  have hrat : Computable₂ (fun (bits : List Bool) (M : ℕ) =>
      ratNorm ((archTreeData τ (fun i => bits.getD i false) M).pInt + 1)
        (2 ^ (archTreeData τ (fun i => bits.getD i false) M).exp)) :=
    primrec₂_ratNorm.to_comp.comp
      (primrec₂_int_add.to_comp.comp hpInt (Computable.const (1 : ℤ)))
      (primrec₂_nat_pow.to_comp.comp (Computable.const 2) hexp)
  refine hrat.of_eq fun p => ?_
  rcases p with ⟨bits, M⟩
  dsimp only
  rw [ratNorm_eq]
  congr 1
  unfold archRatApproxPrefix archRatApprox
  push_cast
  rfl

/-! ## Part 6: Strengthened Theorem 1.1 & Corollary 1.2 with Formal Turing Computability -/

/-- Strengthened **Theorem 1.1 and Corollary 1.2(i)–(ii)** with explicit rational
transcendence-measure bounds, finite-prefix rational approximants, and formal Mathlib
`Computable` / `ComputableRat` witnesses, matching the first conjunct of `Challenge.lean`. -/
theorem theorem_1_1_and_cor_1_2_computable (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) :
    ∃ (Φ : (ℕ → Bool) → ℝ) (c C : ℕ → ℚ) (L : ℕ → ℕ) (r : List Bool → ℕ → ℚ),
      Continuous Φ ∧ Function.Injective Φ ∧
      (∀ ε, (5 : ℝ) / 4 < Φ ε ∧ Φ ε < (7 : ℝ) / 4) ∧
      (∀ n ≥ 1, (0 : ℚ) < c n ∧ (0 : ℚ) < C n) ∧
      (Computable τ → ComputableRat c ∧ ComputableRat C ∧ Computable L ∧ ComputableRat₂ r) ∧
      (∀ ε M, 1 ≤ M →
        |Φ ε - (r (List.ofFn (fun i : Fin (L M) => ε i)) M : ℝ)| < (2 : ℝ)⁻¹ ^ M) ∧
      (∀ ε,
        IsRealTNumber (Φ ε) ∧
        (∀ d ≥ 2, ((τ d - 1 : ℕ) : EReal) ≤ koksmaWStar (Φ ε : ℂ) d ∧
                  koksmaWStar (Φ ε : ℂ) d ≤ mahlerW (Φ ε : ℂ) d) ∧
        (∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
          (c n : ℝ) * (polyHeight P : ℝ) ^ (-(C n : ℝ)) ≤ |Polynomial.aeval (Φ ε) P|)) ∧
      (∀ ε,
        let ζ : ℂ := (Φ ε : ℂ) + Complex.I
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
  refine ⟨archPhi τ', archcRat τ' hτ', archCRat τ', archModulus, archRatApproxPrefix τ',
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (lemma_4_1_iv hτ').2.2
  · exact (lemma_4_1_iv hτ').2.1
  · intro ε; exact (lemma_4_1_iii hτ' ε).1
  · intro n hn; exact ⟨archcRat_pos hτ' hn, archCRat_pos hτ' hn⟩
  · intro hτc
    have hτ'c : Computable τ' := computable_archTauMono hτc
    exact ⟨computableRat_archcRat hτ' hτ'c, computableRat_archCRat hτ'c,
      computable_archModulus, computableRat_archRatApproxPrefix hτ'c⟩
  · intro ε M hM
    rw [archRatApproxPrefix_eq]
    exact lemma_4_3_ii hτ' ε hM
  · -- Real T-number properties
    intro ε
    have hmeas_real : ∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
        archc τ' hτ' n * (polyHeight P : ℝ) ^ (-archC τ' n) ≤ |Polynomial.aeval (archPhi τ' ε) P| :=
      fun n hn P hP0 hPdeg => proposition_5_3 hτ' hτ'_mono ε hn P hP0 hPdeg
    have hmeas : ∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
        (archcRat τ' hτ' n : ℝ) * (polyHeight P : ℝ) ^ (-(archCRat τ' n : ℝ)) ≤
          |Polynomial.aeval (archPhi τ' ε) P| := by
      intro n hn P hP0 hPdeg
      rw [archCRat_eq_archC]
      have hH_pos : (0 : ℝ) < (polyHeight P : ℝ) := by
        exact_mod_cast lt_of_lt_of_le zero_lt_one (polyHeight_pos_of_ne_zero hP0)
      exact le_trans
        (mul_le_mul_of_nonneg_right (archcRat_le_archc hτ' hn) (Real.rpow_pos_of_pos hH_pos _).le)
        (hmeas_real n hn P hP0 hPdeg)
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
    have hkoksma : ∀ d ≥ 2, ((τ d - 1 : ℕ) : EReal) ≤ koksmaWStar (archPhi τ' ε : ℂ) d ∧
        koksmaWStar (archPhi τ' ε : ℂ) d ≤ mahlerW (archPhi τ' ε : ℂ) d := by
      intro d hd
      refine ⟨?_, koksmaWStar_le_mahlerW (archPhi τ' ε) d (htrans d (by omega))⟩
      apply le_sSup
      refine ⟨((τ d - 1 : ℕ) : ℝ), by simp, ?_⟩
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
        exact le_trans hcoe (le_trans hkw.1 hkw.2)
    exact ⟨hisT, hkoksma, hmeas⟩
  · -- Complex non-real extension ζ = Φ(ε) + i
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
        ((archcRat τ' hτ' (2 * n) : ℝ) /
            ((3 : ℝ) ^ (n + 1) * (4 : ℝ) ^ ((2 * n + 2 : ℝ) * (archCRat τ' (2 * n) : ℝ)))) *
          (polyHeight P : ℝ) ^ (-(2 * (archCRat τ' (2 * n) : ℝ) + 1)) ≤ ‖Polynomial.aeval ζ P‖ := by
      intro n hn P hP0 hPdeg
      rw [archCRat_eq_archC]
      have hH_pos : (0 : ℝ) < (polyHeight P : ℝ) := by
        exact_mod_cast lt_of_lt_of_le zero_lt_one (polyHeight_pos_of_ne_zero hP0)
      have hden_pos : (0 : ℝ) < (3 : ℝ) ^ (n + 1) * (4 : ℝ) ^ ((2 * n + 2 : ℝ) * archC τ' (2 * n)) := by
        positivity
      have hdiv_le : (archcRat τ' hτ' (2 * n) : ℝ) /
            ((3 : ℝ) ^ (n + 1) * (4 : ℝ) ^ ((2 * n + 2 : ℝ) * archC τ' (2 * n))) ≤
          archc τ' hτ' (2 * n) /
            ((3 : ℝ) ^ (n + 1) * (4 : ℝ) ^ ((2 * n + 2 : ℝ) * archC τ' (2 * n))) :=
        div_le_div_of_nonneg_right (archcRat_le_archc hτ' (show 1 ≤ 2 * n by omega)) hden_pos.le
      exact le_trans
        (mul_le_mul_of_nonneg_right hdiv_le (Real.rpow_pos_of_pos hH_pos _).le)
        (hζ_meas_real n hn P hP0 hPdeg)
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


/-! ### Reusable Computability Aliases for Uniform-in-`τ` Export -/

abbrev archU_ratPair (q : ℚ) : ℤ × ℕ := ratPair q
def archU_ratNorm (a : ℤ) (b : ℕ) : ℤ × ℕ := ratNorm a b
def archU_ratAddPair := ratAddPair
def archU_ratSubPair := ratSubPair
def archU_ratMulPair := ratMulPair
def archU_ratInvPair := ratInvPair
def archU_ratDivPair := ratDivPair
def archU_ratPowPair := ratPowPair
def archU_ratFloorPair := ratFloorPair

lemma archU_computableRat_iff {α : Type*} [Primcodable α] (f : α → ℚ) :
    ComputableRat f ↔ Computable (fun a => archU_ratPair (f a)) := computableRat_iff f
lemma archU_ratNorm_eq (a : ℤ) (b : ℕ) :
    archU_ratNorm a b = archU_ratPair ((a : ℚ) / (b : ℚ)) := ratNorm_eq a b
lemma archU_ratAddPair_eq (x y : ℚ) :
    archU_ratAddPair (archU_ratPair x) (archU_ratPair y) = archU_ratPair (x + y) := ratAddPair_eq x y
lemma archU_ratSubPair_eq (x y : ℚ) :
    archU_ratSubPair (archU_ratPair x) (archU_ratPair y) = archU_ratPair (x - y) := ratSubPair_eq x y
lemma archU_ratMulPair_eq (x y : ℚ) :
    archU_ratMulPair (archU_ratPair x) (archU_ratPair y) = archU_ratPair (x * y) := ratMulPair_eq x y
lemma archU_ratInvPair_eq (x : ℚ) :
    archU_ratInvPair (archU_ratPair x) = archU_ratPair (x⁻¹) := ratInvPair_eq x
lemma archU_ratDivPair_eq (x y : ℚ) :
    archU_ratDivPair (archU_ratPair x) (archU_ratPair y) = archU_ratPair (x / y) := ratDivPair_eq x y
lemma archU_ratPowPair_eq (x : ℚ) (k : ℕ) :
    archU_ratPowPair (archU_ratPair x) k = archU_ratPair (x ^ k) := ratPowPair_eq x k
lemma archU_ratFloorPair_eq (x : ℚ) :
    archU_ratFloorPair (archU_ratPair x) = ⌊x⌋ := ratFloorPair_eq x
lemma archU_primrec₂_nat_pow : Primrec₂ (fun a b : ℕ => a ^ b) := primrec₂_nat_pow
lemma archU_primrec₂_nat_max : Primrec₂ (fun a b : ℕ => max a b) := primrec₂_nat_max
lemma archU_primrec_nat_clog2 : Primrec (Nat.clog 2) := primrec_nat_clog2
lemma archU_primrec_int_ofNat : Primrec (fun n : ℕ => (n : ℤ)) := primrec_int_ofNat
lemma archU_primrec₂_int_add : Primrec₂ (fun a b : ℤ => a + b) := primrec₂_int_add
lemma archU_primrec₂_ratNorm : Primrec₂ archU_ratNorm := primrec₂_ratNorm
lemma archU_primrec₂_ratAddPair : Primrec₂ archU_ratAddPair := primrec₂_ratAddPair
lemma archU_primrec₂_ratSubPair : Primrec₂ archU_ratSubPair := primrec₂_ratSubPair
lemma archU_primrec₂_ratMulPair : Primrec₂ archU_ratMulPair := primrec₂_ratMulPair
lemma archU_primrec_ratInvPair : Primrec archU_ratInvPair := primrec_ratInvPair
lemma archU_primrec₂_ratDivPair : Primrec₂ archU_ratDivPair := primrec₂_ratDivPair
lemma archU_primrec₂_ratPowPair : Primrec₂ archU_ratPowPair := primrec₂_ratPowPair
lemma archU_primrec_ratFloorPair : Primrec archU_ratFloorPair := primrec_ratFloorPair
lemma archU_primrec₂_approxEtaPair : Primrec₂ (fun d prec => archU_ratPair (approxEta d prec)) :=
  primrec₂_approxEtaPair
lemma archU_primrec_archTranslatePolyHeight :
    Primrec (fun x : ((ℕ × ℕ) × (ℕ × ℤ)) =>
      polyHeight (archTranslatePolyComp x.1.1 x.1.2 x.2.1 x.2.2)) := primrec_archTranslatePolyHeight
lemma archU_computable_ite {α σ : Type*} [Primcodable α] [Primcodable σ]
    {p : α → Prop} [DecidablePred p] {f g : α → σ}
    (hp : Computable (fun a => decide (p a))) (hf : Computable f) (hg : Computable g) :
    Computable (fun a => if p a then f a else g a) := computable_ite hp hf hg
lemma archU_computable_nat_find {α : Type*} [Primcodable α]
    {p : α → ℕ → Prop} [DecidableRel p]
    (hp : Computable₂ (fun a n => decide (p a n)))
    (hex : ∀ a, ∃ n, p a n) :
    Computable (fun a => Nat.find (hex a)) := computable_nat_find hp hex
lemma archU_computable_finset_Icc_sup {α : Type*} [Primcodable α]
    {f : α → ℕ → ℕ} (hf : Computable₂ f) {g : α → ℕ} (hg : Computable g) :
    Computable (fun a => (Finset.Icc 2 (g a)).sup (f a)) := computable_finset_Icc_sup hf hg
lemma archU_computable_finset_Icc_prod {α : Type*} [Primcodable α]
    {f : α → ℕ → ℕ} (hf : Computable₂ f) {g : α → ℕ} (hg : Computable g) :
    Computable (fun a => ∏ d ∈ Finset.Icc 2 (g a), f a d) := computable_finset_Icc_prod hf hg

end EffectiveMahlerTNumbers
