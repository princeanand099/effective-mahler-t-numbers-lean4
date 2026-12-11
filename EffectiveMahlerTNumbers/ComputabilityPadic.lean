import ChallengeDefs
import EffectiveMahlerTNumbers.Section6Padic
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Partrec

/-!
# Computability of the p-Adic Construction and Strengthened Theorem 1.3

This file defines rational transcendence-measure witnesses (`padicCExpRat`, `padicCConstRat`),
the finite-prefix modulus (`padicModulus`), and the finite-prefix integer approximant
(`padicAPrefix`) for the p-adic Mahler T-number construction in `Section6Padic.lean`,
establishes their mathematical correctness, proves formal Mathlib `Computable` / `Primrec` /
`ComputableRat` theorems for all components, and proves the strengthened `theorem_1_3_computable`
matching the second conjunct of `comparator/Challenge.lean`.
-/

namespace EffectiveMahlerTNumbers

open scoped BigOperators

/-! ## Part 1: Rational Witnesses, Finite-Prefix Approximant, and Correctness Lemmas -/

/-- Rational transcendence-measure exponent `C_n^{(p)} ∈ ℚ`. -/
def padicCExpRat (τ : ℕ → ℕ) (n : ℕ) : ℚ :=
  2 * (n : ℚ) * ((n : ℚ) + 3 / 2) ^ 2 * (padicExpE τ n : ℚ) + (n : ℚ) + 5 / 2

/-- Rational transcendence-measure constant `c_n^{(p)} ∈ ℚ`. -/
def padicCConstRat (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] (n : ℕ) : ℚ :=
  if hn : 1 ≤ n then
    ((c2PadicInvNat p n (n + 1) *
      (max (padicQHigh τ p (padicK0 τ hτ p n hn)) (padicK1 τ p n)) ^ (n * (n + 2)) : ℕ) : ℚ)⁻¹
  else 1

/-- Finite-prefix modulus `L_p(M) = M` for the p-adic integer approximant. -/
def padicModulus (M : ℕ) : ℕ := M

/-- Finite-prefix integer approximant reading only a finite prefix `bits : List Bool`. -/
def padicAPrefix (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (bits : List Bool) (M : ℕ) : ℤ :=
  padicA τ p (fun i => bits.getD i false) M

lemma padicCExpRat_eq (τ : ℕ → ℕ) (n : ℕ) :
    (padicCExpRat τ n : ℝ) = padicCExp τ n := by
  unfold padicCExpRat padicCExp
  push_cast
  ring

lemma padicCExpRat_pos (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℚ) < padicCExpRat τ n := by
  unfold padicCExpRat
  have hE : (0 : ℚ) < (padicExpE τ n : ℚ) := by exact_mod_cast padicExpE_pos τ hτ n
  positivity

private lemma padicQHigh_pos (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] (k : ℕ) : 1 ≤ padicQHigh τ p k := by
  have hp : p.Prime := Fact.out
  have h61 := lemma_6_1_i τ hτ p (fun _ => false) k
  exact le_trans (Nat.one_le_pow _ _ hp.pos) h61.2.2.2.2.2.2.1

private lemma padicCConstRat_den_pos (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ c2PadicInvNat p n (n + 1) *
      (max (padicQHigh τ p (padicK0 τ hτ p n hn)) (padicK1 τ p n)) ^ (n * (n + 2)) := by
  have h1 : 1 ≤ c2PadicInvNat p n (n + 1) := c2PadicInvNat_pos p n (n + 1)
  have h2 : 1 ≤ max (padicQHigh τ p (padicK0 τ hτ p n hn)) (padicK1 τ p n) :=
    le_trans (padicK1_pos τ hτ p n) (le_max_right _ _)
  exact Nat.mul_le_mul h1 (Nat.one_le_pow _ _ h2)

lemma padicCConstRat_pos (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℚ) < padicCConstRat τ hτ p n := by
  unfold padicCConstRat
  rw [dif_pos hn]
  have hden : (0 : ℚ) < ((c2PadicInvNat p n (n + 1) *
      (max (padicQHigh τ p (padicK0 τ hτ p n hn)) (padicK1 τ p n)) ^ (n * (n + 2)) : ℕ) : ℚ) := by
    exact_mod_cast padicCConstRat_den_pos τ hτ p hn
  exact inv_pos.mpr hden

lemma padicCConstRat_le (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    (padicCConstRat τ hτ p n : ℝ) ≤ padicCConst τ hτ p n := by
  unfold padicCConstRat padicCConst
  rw [dif_pos hn, dif_pos hn]
  set Mnat := max (padicQHigh τ p (padicK0 τ hτ p n hn)) (padicK1 τ p n)
  have hM1 : (1 : ℝ) ≤ (Mnat : ℝ) := by
    exact_mod_cast le_trans (padicK1_pos τ hτ p n) (le_max_right _ _)
  have hc2_pos : 0 < c2Padic p n (n + 1) := c2Padic_pos p n (n + 1)
  have hc2inv_pos : (0 : ℝ) < (c2PadicInvNat p n (n + 1) : ℝ) := by
    exact_mod_cast c2PadicInvNat_pos p n (n + 1)
  have hinv_c2 : ((c2PadicInvNat p n (n + 1) : ℝ))⁻¹ ≤ c2Padic p n (n + 1) := by
    rw [← inv_inv (c2Padic p n (n + 1))]
    exact inv_anti₀ (inv_pos.mpr hc2_pos) (c2Padic_inv_le_nat p n (n + 1))
  have hexp_le : (n : ℝ) * ((n : ℝ) + 3 / 2) ≤ ((n * (n + 2) : ℕ) : ℝ) := by
    push_cast; nlinarith
  have hbound : ∀ x : ℕ, 1 ≤ x → x ≤ Mnat →
      ((Mnat : ℝ) ^ (n * (n + 2)))⁻¹ ≤ (x : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))) := by
    intro x hx1 hxM
    have hx1R : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
    have hxMR : (x : ℝ) ≤ (Mnat : ℝ) := by exact_mod_cast hxM
    have hpow_pos : (0 : ℝ) < (x : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 3 / 2)) :=
      Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hx1R) _
    have hpow_le : (x : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 3 / 2)) ≤ (Mnat : ℝ) ^ (n * (n + 2)) := by
      calc (x : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 3 / 2))
          ≤ (Mnat : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 3 / 2)) :=
            Real.rpow_le_rpow (by positivity) hxMR (by positivity)
        _ ≤ (Mnat : ℝ) ^ (((n * (n + 2) : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hM1 hexp_le
        _ = (Mnat : ℝ) ^ (n * (n + 2)) := Real.rpow_natCast _ _
    rw [Real.rpow_neg (by positivity)]
    exact inv_anti₀ hpow_pos hpow_le
  have hmin : ((Mnat : ℝ) ^ (n * (n + 2)))⁻¹ ≤
      min ((padicQHigh τ p (padicK0 τ hτ p n hn) : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2))))
          ((padicK1 τ p n : ℝ) ^ (-((n : ℝ) * ((n : ℝ) + 3 / 2)))) :=
    le_min
      (hbound _ (padicQHigh_pos τ hτ p _) (le_max_left _ _))
      (hbound _ (padicK1_pos τ hτ p n) (le_max_right _ _))
  push_cast
  rw [mul_inv]
  exact mul_le_mul hinv_c2 hmin (by positivity) (le_of_lt hc2_pos)

lemma padicAPrefix_eq (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ε : ℕ → Bool) (M : ℕ) :
    padicAPrefix τ p (List.ofFn (fun i : Fin (padicModulus M) => ε i)) M = padicA τ p ε M := by
  unfold padicAPrefix padicA padicModulus
  have htree := padicTree_congr τ p (k := M)
    (ε := fun i => (List.ofFn (fun j : Fin M => ε j)).getD i false) (ε' := ε)
  have hagree : ∀ j < M, (List.ofFn (fun i : Fin M => ε i)).getD j false = ε j := by
    intro j hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj]
  rw [htree hagree]

/-! ## Part 2: General `Primrec` and `Computable` Toolkit -/

private lemma primrec_nat_pow : Primrec₂ (fun a b : ℕ => a ^ b) := by
  have h := Primrec.nat_rec (α := ℕ) (β := ℕ)
    (f := fun _ => 1) (g := fun a p => p.2 * a)
    (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
  refine h.of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp [pow_succ, ih]

private lemma primrec_nat_max : Primrec₂ (max : ℕ → ℕ → ℕ) := by
  refine Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst |>.of_eq ?_
  intro p
  simp [max_def]

private lemma primrec_nat_factorial : Primrec Nat.factorial := by
  have h := Primrec.nat_rec' (α := ℕ) (β := ℕ)
    (f := id) (g := fun _ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Nat.factorial_succ]
    change (n + 1) * Nat.rec 1 (fun k IH => (k + 1) * IH) n = (n + 1) * n.factorial
    exact congrArg ((n + 1) * ·) ih

private lemma primrec_nat_descFactorial : Primrec₂ Nat.descFactorial := by
  have h := Primrec.nat_rec (α := ℕ) (β := ℕ)
    (f := fun _ => 1) (g := fun n p => (n - p.1) * p.2)
    (Primrec.const 1)
    (Primrec.nat_mul.comp
      (Primrec.nat_sub.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))
  refine h.of_eq fun n k => ?_
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Nat.descFactorial_succ]
    rw [ih]

private lemma primrec_nat_choose : Primrec₂ Nat.choose := by
  have h := Primrec.nat_div.comp primrec_nat_descFactorial
    (primrec_nat_factorial.comp Primrec.snd)
  exact h.of_eq fun p => (Nat.choose_eq_descFactorial_div_factorial p.1 p.2).symm

private lemma primrec_nat_gcd : Primrec₂ Nat.gcd := by
  let step : ℕ × ℕ → ℕ × ℕ := fun p => if p.1 = 0 then (0, p.2) else (p.2 % p.1, p.1)
  have hstep : Primrec step :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
      (Primrec.pair (Primrec.const 0) Primrec.snd)
      (Primrec.pair (Primrec.nat_mod.comp Primrec.snd Primrec.fst) Primrec.fst)
  have hiter : Primrec fun p : ℕ × ℕ => (step^[p.1] p).2 :=
    Primrec.snd.comp (Primrec.nat_iterate Primrec.fst Primrec.id (hstep.comp Primrec.snd))
  have hspec : ∀ a b fuel : ℕ, a ≤ fuel → (step^[fuel] (a, b)).2 = Nat.gcd a b := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro b fuel hle
      cases a with
      | zero =>
        have hfix : ∀ n, step^[n] (0, b) = (0, b) := by
          intro n
          induction n with
          | zero => rfl
          | succ n ihn => simp [Function.iterate_succ_apply', ihn, step]
        rw [hfix fuel]
        simp
      | succ k =>
        have hfuel : fuel = (fuel - 1) + 1 := by omega
        rw [hfuel, Function.iterate_succ_apply]
        have hstep_val : step (k + 1, b) = (b % (k + 1), k + 1) := by simp [step]
        rw [hstep_val]
        have hlt : b % (k + 1) < k + 1 := Nat.mod_lt b (Nat.succ_pos k)
        rw [ih (b % (k + 1)) hlt (k + 1) (fuel - 1) (by omega)]
        exact (Nat.gcd_rec (k + 1) b).symm
  exact hiter.of_eq fun p => hspec p.1 p.2 p.1 le_rfl

private lemma primrec_nat_clog : Primrec₂ Nat.clog := by
  let aux : ℕ × ℕ → ℕ → ℕ := fun p k =>
    Nat.rec 0 (fun j ih => if p.2 ≤ p.1 ^ j then ih else j + 1) k
  have hstep : Primrec₂ (fun (p : ℕ × ℕ) (j : ℕ × ℕ) =>
      if p.2 ≤ p.1 ^ j.1 then j.2 else j.1 + 1) :=
    Primrec.ite
      (Primrec.nat_le.comp (Primrec.snd.comp Primrec.fst)
        (primrec_nat_pow.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
  have haux : Primrec fun p : ℕ × ℕ => if p.1 ≤ 1 then 0 else aux p p.2 := by
    refine Primrec.ite (Primrec.nat_le.comp Primrec.fst (Primrec.const 1)) (Primrec.const 0) ?_
    exact Primrec.nat_rec' Primrec.snd (Primrec.const 0) hstep
  have haux_spec : ∀ b n : ℕ, 2 ≤ b → ∀ k : ℕ,
      aux (b, n) k = min k (Nat.clog b n) := by
    intro b n hb k
    have hb1 : 1 < b := by omega
    induction k with
    | zero => simp [aux]
    | succ k ih =>
      change (if n ≤ b ^ k then aux (b, n) k else k + 1) = min (k + 1) (Nat.clog b n)
      by_cases hle : n ≤ b ^ k
      · rw [if_pos hle, ih]
        have hclog : Nat.clog b n ≤ k := (Nat.clog_le_iff_le_pow hb1).mpr hle
        omega
      · rw [if_neg hle]
        have hclog : k < Nat.clog b n := by
          by_contra h
          push Not at h
          exact hle ((Nat.clog_le_iff_le_pow hb1).mp h)
        omega
  refine haux.of_eq fun p => ?_
  rcases p with ⟨b, n⟩
  dsimp only
  by_cases hb : b ≤ 1
  · rw [if_pos hb]
    exact (Nat.clog_of_left_le_one hb n).symm
  · rw [if_neg hb, haux_spec b n (by omega) n]
    have hclog_le : Nat.clog b n ≤ n := by
      have hb1 : 1 < b := by omega
      refine (Nat.clog_le_iff_le_pow hb1).mpr ?_
      exact le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by omega) n)
    omega

/-! ### Primrec for `padicValNat p` (fixed prime `p`) -/

private lemma primrec_padicValNat_prime (p : ℕ) [Fact p.Prime] : Primrec (padicValNat p) := by
  have hp : p.Prime := Fact.out
  let aux : ℕ → ℕ → ℕ := fun d k =>
    Nat.rec 0 (fun j ih => if d % p ^ (j + 1) = 0 then j + 1 else ih) k
  have hstep : Primrec₂ (fun (d : ℕ) (j : ℕ × ℕ) =>
      if d % p ^ (j.1 + 1) = 0 then j.1 + 1 else j.2) :=
    Primrec.ite
      (Primrec.eq.comp
        (Primrec.nat_mod.comp Primrec.fst
          (primrec_nat_pow.comp (Primrec.const p)
            (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))))
        (Primrec.const 0))
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd)
  have haux : Primrec fun d : ℕ => if d = 0 then 0 else aux d d := by
    refine Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 0) ?_
    exact Primrec.nat_rec' Primrec.id (Primrec.const 0) hstep
  have hspec : ∀ d : ℕ, d ≠ 0 → ∀ k : ℕ, aux d k = min k (padicValNat p d) := by
    intro d hd k
    induction k with
    | zero => simp [aux]
    | succ k ih =>
      change (if d % p ^ (k + 1) = 0 then k + 1 else aux d k) = min (k + 1) (padicValNat p d)
      by_cases hdvd : d % p ^ (k + 1) = 0
      · rw [if_pos hdvd]
        have hle : k + 1 ≤ padicValNat p d :=
          (padicValNat_dvd_iff_le hd).mp (Nat.dvd_of_mod_eq_zero hdvd)
        omega
      · rw [if_neg hdvd, ih]
        have hlt : padicValNat p d < k + 1 := by
          by_contra h
          push Not at h
          exact hdvd (Nat.mod_eq_zero_of_dvd ((padicValNat_dvd_iff_le hd).mpr h))
        omega
  refine haux.of_eq fun d => ?_
  by_cases hd : d = 0
  · subst hd; simp
  · rw [if_neg hd, hspec d hd d]
    have hle : padicValNat p d ≤ d := by
      have hdvd : p ^ padicValNat p d ∣ d := pow_padicValNat_dvd
      have hpow_le : p ^ padicValNat p d ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hdvd
      have hlt : padicValNat p d < p ^ padicValNat p d :=
        lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le _)
      omega
    omega

/-! ### `Int` Primitive Recursion -/

private lemma encode_int_natCast (n : ℕ) : Encodable.encode (n : ℤ) = 2 * n := by
  change Equiv.intEquivNat (Int.ofNat n) = 2 * n
  rfl

private lemma encode_int_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = 2 * n + 1
  rfl

private lemma ofNat_int_two_mul (n : ℕ) : Denumerable.ofNat ℤ (2 * n) = (n : ℤ) := by
  rw [← encode_int_natCast n, Denumerable.ofNat_encode]

private lemma ofNat_int_two_mul_add_one (n : ℕ) : Denumerable.ofNat ℤ (2 * n + 1) = Int.negSucc n := by
  rw [← encode_int_negSucc n, Denumerable.ofNat_encode]

private lemma primrec_int_ofNat : Primrec (fun n : ℕ => (n : ℤ)) := by
  have h : Primrec (fun n : ℕ => Denumerable.ofNat ℤ (2 * n)) :=
    (Primrec.ofNat ℤ).comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
  exact h.of_eq ofNat_int_two_mul

private lemma primrec_int_natAbs : Primrec Int.natAbs := by
  have hc : Primrec (Encodable.encode : ℤ → ℕ) := Primrec.encode
  have h : Primrec fun z : ℤ =>
      let c := Encodable.encode z
      if c % 2 = 0 then c / 2 else c / 2 + 1 :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.nat_mod.comp hc (Primrec.const 2)) (Primrec.const 0))
      (Primrec.nat_div.comp hc (Primrec.const 2))
      (Primrec.nat_add.comp (Primrec.nat_div.comp hc (Primrec.const 2)) (Primrec.const 1))
  refine h.of_eq fun z => ?_
  cases z with
  | ofNat n =>
    change (if Encodable.encode (n : ℤ) % 2 = 0 then Encodable.encode (n : ℤ) / 2
      else Encodable.encode (n : ℤ) / 2 + 1) = n
    rw [encode_int_natCast]
    split_ifs <;> omega
  | negSucc n =>
    change (if Encodable.encode (Int.negSucc n) % 2 = 0 then Encodable.encode (Int.negSucc n) / 2
      else Encodable.encode (Int.negSucc n) / 2 + 1) = n + 1
    rw [encode_int_negSucc]
    split_ifs <;> omega

private lemma primrec_int_neg : Primrec (Neg.neg : ℤ → ℤ) := by
  have hc : Primrec (Encodable.encode : ℤ → ℕ) := Primrec.encode
  have h : Primrec fun z : ℤ =>
      let c := Encodable.encode z
      if c = 0 then (0 : ℤ)
      else if c % 2 = 0 then Denumerable.ofNat ℤ (c - 1)
      else Denumerable.ofNat ℤ (c + 1) :=
    Primrec.ite (Primrec.eq.comp hc (Primrec.const 0)) (Primrec.const 0)
      (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hc (Primrec.const 2)) (Primrec.const 0))
        ((Primrec.ofNat ℤ).comp (Primrec.nat_sub.comp hc (Primrec.const 1)))
        ((Primrec.ofNat ℤ).comp (Primrec.nat_add.comp hc (Primrec.const 1))))
  refine h.of_eq fun z => ?_
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      have h0 : Encodable.encode (0 : ℤ) = 0 := encode_int_natCast 0
      simp [h0]
    | succ m =>
      change (if Encodable.encode ((m + 1 : ℕ) : ℤ) = 0 then (0 : ℤ)
        else if Encodable.encode ((m + 1 : ℕ) : ℤ) % 2 = 0 then
          Denumerable.ofNat ℤ (Encodable.encode ((m + 1 : ℕ) : ℤ) - 1)
        else Denumerable.ofNat ℤ (Encodable.encode ((m + 1 : ℕ) : ℤ) + 1)) = -((m + 1 : ℕ) : ℤ)
      rw [encode_int_natCast]
      have h1 : 2 * (m + 1) ≠ 0 := by omega
      have h2 : 2 * (m + 1) % 2 = 0 := by omega
      have h3 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      simp only [h1, ↓reduceIte, h2, h3, ofNat_int_two_mul_add_one]
      rfl
  | negSucc n =>
    change (if Encodable.encode (Int.negSucc n) = 0 then (0 : ℤ)
      else if Encodable.encode (Int.negSucc n) % 2 = 0 then
        Denumerable.ofNat ℤ (Encodable.encode (Int.negSucc n) - 1)
      else Denumerable.ofNat ℤ (Encodable.encode (Int.negSucc n) + 1)) = -(Int.negSucc n)
    rw [encode_int_negSucc]
    have h1 : 2 * n + 1 ≠ 0 := by omega
    have h2 : (2 * n + 1) % 2 ≠ 0 := by omega
    have h3 : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
    simp only [h1, ↓reduceIte, h2, h3, ofNat_int_two_mul]
    rfl

private lemma primrec_int_nonneg : PrimrecPred (fun z : ℤ => 0 ≤ z) := by
  have hc : Primrec (Encodable.encode : ℤ → ℕ) := Primrec.encode
  have h : PrimrecPred (fun z : ℤ => Encodable.encode z % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp hc (Primrec.const 2)) (Primrec.const 0)
  refine PrimrecPred.of_eq h fun z => ?_
  cases z with
  | ofNat n =>
    change Encodable.encode (n : ℤ) % 2 = 0 ↔ 0 ≤ (n : ℤ)
    rw [encode_int_natCast]
    omega
  | negSucc n =>
    have h1 : ¬ (2 * n + 1) % 2 = 0 := by omega
    have h2 : ¬ (0 : ℤ) ≤ Int.negSucc n := by omega
    simp [encode_int_negSucc, h1, h2]

private lemma primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  let f : ℤ × ℤ → ℤ := fun p =>
    let a := p.1.natAbs
    let b := p.2.natAbs
    if 0 ≤ p.1 then
      if 0 ≤ p.2 then ((a + b : ℕ) : ℤ)
      else if b ≤ a then ((a - b : ℕ) : ℤ)
      else -((b - a : ℕ) : ℤ)
    else
      if 0 ≤ p.2 then
        if a ≤ b then ((b - a : ℕ) : ℤ)
        else -((a - b : ℕ) : ℤ)
      else -((a + b : ℕ) : ℤ)
  have ha : Primrec (fun p : ℤ × ℤ => p.1.natAbs) := primrec_int_natAbs.comp Primrec.fst
  have hb : Primrec (fun p : ℤ × ℤ => p.2.natAbs) := primrec_int_natAbs.comp Primrec.snd
  have hf : Primrec f := by
    refine Primrec.ite (primrec_int_nonneg.comp Primrec.fst) ?_ ?_
    · refine Primrec.ite (primrec_int_nonneg.comp Primrec.snd)
        (primrec_int_ofNat.comp (Primrec.nat_add.comp ha hb)) ?_
      exact Primrec.ite (Primrec.nat_le.comp hb ha)
        (primrec_int_ofNat.comp (Primrec.nat_sub.comp ha hb))
        (primrec_int_neg.comp (primrec_int_ofNat.comp (Primrec.nat_sub.comp hb ha)))
    · refine Primrec.ite (primrec_int_nonneg.comp Primrec.snd) ?_
        (primrec_int_neg.comp (primrec_int_ofNat.comp (Primrec.nat_add.comp ha hb)))
      exact Primrec.ite (Primrec.nat_le.comp ha hb)
        (primrec_int_ofNat.comp (Primrec.nat_sub.comp hb ha))
        (primrec_int_neg.comp (primrec_int_ofNat.comp (Primrec.nat_sub.comp ha hb)))
  refine hf.of_eq fun p => ?_
  rcases p with ⟨x, y⟩
  dsimp only [f]
  split_ifs <;> omega

private lemma primrec_int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) := by
  have h := primrec_int_add.comp Primrec.fst (primrec_int_neg.comp Primrec.snd)
  exact h.of_eq fun p => (sub_eq_add_neg p.1 p.2).symm

private lemma primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  let f : ℤ × ℤ → ℤ := fun p =>
    let mag : ℤ := ((p.1.natAbs * p.2.natAbs : ℕ) : ℤ)
    if 0 ≤ p.1 then
      if 0 ≤ p.2 then mag else -mag
    else
      if 0 ≤ p.2 then -mag else mag
  have hmag : Primrec (fun p : ℤ × ℤ => ((p.1.natAbs * p.2.natAbs : ℕ) : ℤ)) :=
    primrec_int_ofNat.comp
      (Primrec.nat_mul.comp (primrec_int_natAbs.comp Primrec.fst)
        (primrec_int_natAbs.comp Primrec.snd))
  have hf : Primrec f :=
    Primrec.ite (primrec_int_nonneg.comp Primrec.fst)
      (Primrec.ite (primrec_int_nonneg.comp Primrec.snd) hmag (primrec_int_neg.comp hmag))
      (Primrec.ite (primrec_int_nonneg.comp Primrec.snd) (primrec_int_neg.comp hmag) hmag)
  refine hf.of_eq fun p => ?_
  rcases p with ⟨x, y⟩
  dsimp only [f]
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => simp
    | negSucc b =>
      have h1 : ¬ (0 : ℤ) ≤ Int.negSucc b := by omega
      simp [h1, Int.ofNat_mul_negSucc]
  | negSucc a =>
    have h1 : ¬ (0 : ℤ) ≤ Int.negSucc a := by omega
    cases y with
    | ofNat b =>
      simp [h1, Int.negSucc_mul_ofNat]
    | negSucc b =>
      have h2 : ¬ (0 : ℤ) ≤ Int.negSucc b := by omega
      simp [h1, h2, Int.negSucc_mul_negSucc]

private lemma primrec_int_pow : Primrec₂ (fun (z : ℤ) (n : ℕ) => z ^ n) := by
  have h := Primrec.nat_rec (α := ℤ) (β := ℤ)
    (f := fun _ => (1 : ℤ)) (g := fun z p => p.2 * z)
    (Primrec.const 1)
    (primrec_int_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
  refine h.of_eq fun z n => ?_
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

private lemma primrec_int_emod_nat : Primrec₂ (fun (z : ℤ) (m : ℕ) => z % (m : ℤ)) := by
  let f : ℤ × ℕ → ℤ := fun p =>
    if p.2 = 0 then p.1
    else if 0 ≤ p.1 then ((p.1.natAbs % p.2 : ℕ) : ℤ)
    else (((p.2 - 1) - ((p.1.natAbs - 1) % p.2) : ℕ) : ℤ)
  have hf : Primrec f :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) Primrec.fst
      (Primrec.ite (primrec_int_nonneg.comp Primrec.fst)
        (primrec_int_ofNat.comp (Primrec.nat_mod.comp (primrec_int_natAbs.comp Primrec.fst) Primrec.snd))
        (primrec_int_ofNat.comp
          (Primrec.nat_sub.comp
            (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))
            (Primrec.nat_mod.comp
              (Primrec.nat_sub.comp (primrec_int_natAbs.comp Primrec.fst) (Primrec.const 1))
              Primrec.snd))))
  refine hf.of_eq fun p => ?_
  rcases p with ⟨z, m⟩
  dsimp only [f]
  by_cases hm : m = 0
  · subst hm; simp
  · rw [if_neg hm]
    cases z with
    | ofNat a => simp
    | negSucc a =>
      have h1 : ¬ (0 : ℤ) ≤ Int.negSucc a := by omega
      rw [if_neg h1]
      have hmpos : (0 : ℤ) < (m : ℤ) := by omega
      rw [Int.negSucc_emod a hmpos]
      have hlt : a % m < m := Nat.mod_lt a (Nat.pos_of_ne_zero hm)
      have hnat : (Int.negSucc a).natAbs - 1 = a := by simp
      rw [hnat]
      omega

private lemma primrec_int_tdiv_nat : Primrec₂ (fun (z : ℤ) (m : ℕ) => z.tdiv (m : ℤ)) := by
  let f : ℤ × ℕ → ℤ := fun p =>
    if 0 ≤ p.1 then ((p.1.natAbs / p.2 : ℕ) : ℤ)
    else -((p.1.natAbs / p.2 : ℕ) : ℤ)
  have hdiv : Primrec (fun p : ℤ × ℕ => ((p.1.natAbs / p.2 : ℕ) : ℤ)) :=
    primrec_int_ofNat.comp (Primrec.nat_div.comp (primrec_int_natAbs.comp Primrec.fst) Primrec.snd)
  have hf : Primrec f :=
    Primrec.ite (primrec_int_nonneg.comp Primrec.fst) hdiv (primrec_int_neg.comp hdiv)
  refine hf.of_eq fun p => ?_
  rcases p with ⟨z, m⟩
  dsimp only [f]
  cases z with
  | ofNat a => simp [Int.tdiv]
  | negSucc a =>
    have h1 : ¬ (0 : ℤ) ≤ Int.negSucc a := by omega
    rw [if_neg h1]
    simp [Int.tdiv, Int.negOfNat_eq]

private lemma primrec_nat_gcdA : Primrec₂ Nat.gcdA := by
  let State := (ℕ × (ℤ × ℤ)) × (ℕ × (ℤ × ℤ))
  let step : State → State := fun st =>
    let r := st.1.1
    let s := st.1.2.1
    let t := st.1.2.2
    let r' := st.2.1
    let s' := st.2.2.1
    let t' := st.2.2.2
    if r = 0 then st
    else
      let q : ℤ := ((r' / r : ℕ) : ℤ)
      ((r' % r, (s' - q * s, t' - q * t)), (r, (s, t)))
  have hr : Primrec (fun st : State => st.1.1) := Primrec.fst.comp Primrec.fst
  have hs : Primrec (fun st : State => st.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have ht : Primrec (fun st : State => st.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hr' : Primrec (fun st : State => st.2.1) := Primrec.fst.comp Primrec.snd
  have hs' : Primrec (fun st : State => st.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ht' : Primrec (fun st : State => st.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hq : Primrec (fun st : State => ((st.2.1 / st.1.1 : ℕ) : ℤ)) :=
    primrec_int_ofNat.comp (Primrec.nat_div.comp hr' hr)
  have hstep : Primrec step :=
    Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) Primrec.id
      (Primrec.pair
        (Primrec.pair (Primrec.nat_mod.comp hr' hr)
          (Primrec.pair
            (primrec_int_sub.comp hs' (primrec_int_mul.comp hq hs))
            (primrec_int_sub.comp ht' (primrec_int_mul.comp hq ht))))
        (Primrec.pair hr (Primrec.pair hs ht)))
  have hinit : Primrec (fun p : ℕ × ℕ => ((p.1, ((1 : ℤ), (0 : ℤ))), (p.2, ((0 : ℤ), (1 : ℤ))))) :=
    Primrec.pair
      (Primrec.pair Primrec.fst (Primrec.const ((1 : ℤ), (0 : ℤ))))
      (Primrec.pair Primrec.snd (Primrec.const ((0 : ℤ), (1 : ℤ))))
  have hiter : Primrec fun p : ℕ × ℕ =>
      (step^[p.1] ((p.1, ((1 : ℤ), (0 : ℤ))), (p.2, ((0 : ℤ), (1 : ℤ))))).2.2.1 :=
    hs'.comp (Primrec.nat_iterate Primrec.fst hinit (hstep.comp Primrec.snd))
  have hspec : ∀ r : ℕ, ∀ s t : ℤ, ∀ r' : ℕ, ∀ s' t' : ℤ, ∀ fuel : ℕ, r ≤ fuel →
      (step^[fuel] ((r, (s, t)), (r', (s', t')))).2 =
        let res := Nat.xgcdAux r s t r' s' t'
        (res.1, (res.2.1, res.2.2)) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro s t r' s' t' fuel hle
      cases r with
      | zero =>
        have hfix : ∀ n, step^[n] ((0, (s, t)), (r', (s', t'))) = ((0, (s, t)), (r', (s', t'))) := by
          intro n
          induction n with
          | zero => rfl
          | succ n ihn =>
            rw [Function.iterate_succ_apply', ihn]
            simp [step]
        rw [hfix fuel]
        have hz : Nat.xgcdAux 0 s t r' s' t' = (r', s', t') := by
          unfold Nat.xgcdAux Nat.strongRec
          rfl
        simp [hz]
      | succ k =>
        have hfuel : fuel = (fuel - 1) + 1 := by omega
        rw [hfuel, Function.iterate_succ_apply]
        have hstep_val : step ((k + 1, (s, t)), (r', (s', t'))) =
            ((r' % (k + 1), (s' - ((r' / (k + 1) : ℕ) : ℤ) * s, t' - ((r' / (k + 1) : ℕ) : ℤ) * t)),
             (k + 1, (s, t))) := by
          simp [step]
        rw [hstep_val]
        have hlt : r' % (k + 1) < k + 1 := Nat.mod_lt r' (Nat.succ_pos k)
        rw [ih (r' % (k + 1)) hlt _ _ (k + 1) s t (fuel - 1) (by omega)]
        have hrec : Nat.xgcdAux (k + 1) s t r' s' t' =
            Nat.xgcdAux (r' % (k + 1)) (s' - ((r' / (k + 1) : ℕ) : ℤ) * s)
              (t' - ((r' / (k + 1) : ℕ) : ℤ) * t) (k + 1) s t := by
          rw [Nat.xgcdAux_rec (Nat.succ_pos k), Int.natCast_ediv]
        simp [hrec]
  refine hiter.of_eq fun p => ?_
  have h := hspec p.1 1 0 p.2 0 1 p.1 le_rfl
  have h2 := congrArg (fun x => x.2.1) h
  simpa [Nat.gcdA, Nat.xgcd] using h2

/-! ### `Computable` Combinators (Bounded Sup, Prod, Sum, `ite`, `Nat.find`) -/

private lemma computable_ite {α σ : Type*} [Primcodable α] [Primcodable σ]
    {c : α → Prop} [DecidablePred c] {f g : α → σ}
    (hc : Computable (fun a => decide (c a))) (hf : Computable f) (hg : Computable g) :
    Computable (fun a => if c a then f a else g a) := by
  refine (Computable.cond hc hf hg).of_eq fun a => ?_
  by_cases h : c a <;> simp [h]

private lemma computable_nat_le {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a => decide (f a ≤ g a)) :=
  (Primrec.nat_le.decide.to_comp).comp hf hg

private lemma computable_nat_lt {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a => decide (f a < g a)) :=
  (Primrec.nat_lt.decide.to_comp).comp hf hg

private lemma computable_eq {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => decide (f a = g a)) :=
  (Primrec.eq.decide.to_comp).comp hf hg

private lemma computable_sup_range {α : Type*} [Primcodable α]
    {f : α → ℕ → ℕ} {n : α → ℕ}
    (hf : Computable₂ f) (hn : Computable n) :
    Computable (fun a => (Finset.range (n a)).sup (f a)) := by
  have hstep : Computable₂ (fun (a : α) (p : ℕ × ℕ) => max p.2 (f a p.1)) :=
    (primrec_nat_max.to_comp).comp
      (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))
  have hrec := Computable.nat_rec hn (Computable.const 0) hstep
  refine hrec.of_eq fun a => ?_
  generalize n a = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.sup_insert, max_comm, ← ih]

private lemma computable_sup_Icc {α : Type*} [Primcodable α]
    {f : α → ℕ → ℕ} {lo hi : α → ℕ}
    (hf : Computable₂ f) (hlo : Computable lo) (hhi : Computable hi) :
    Computable (fun a => (Finset.Icc (lo a) (hi a)).sup (f a)) := by
  let g : α → ℕ → ℕ := fun a i => if lo a ≤ i then f a i else 0
  have hg : Computable₂ g :=
    computable_ite (computable_nat_le (hlo.comp Computable.fst) Computable.snd)
      hf (Computable.const 0)
  have hsup := computable_sup_range hg
    ((Primrec.nat_add.to_comp).comp hhi (Computable.const 1))
  refine hsup.of_eq fun a => ?_
  apply le_antisymm
  · refine Finset.sup_le fun i hi_mem => ?_
    rw [Finset.mem_range] at hi_mem
    dsimp only [g]
    split_ifs with hli
    · exact Finset.le_sup (f := f a) (Finset.mem_Icc.mpr ⟨hli, by omega⟩)
    · exact Nat.zero_le _
  · refine Finset.sup_le fun i hi_mem => ?_
    rw [Finset.mem_Icc] at hi_mem
    have hmem : i ∈ Finset.range (hi a + 1) := Finset.mem_range.mpr (by omega)
    have := Finset.le_sup (f := g a) hmem
    simpa [g, hi_mem.1] using this

private lemma computable_sup_Ico {α : Type*} [Primcodable α]
    {f : α → ℕ → ℕ} {lo hi : α → ℕ}
    (hf : Computable₂ f) (hlo : Computable lo) (hhi : Computable hi) :
    Computable (fun a => (Finset.Ico (lo a) (hi a)).sup (f a)) := by
  let g : α → ℕ → ℕ := fun a i => if lo a ≤ i then f a i else 0
  have hg : Computable₂ g :=
    computable_ite (computable_nat_le (hlo.comp Computable.fst) Computable.snd)
      hf (Computable.const 0)
  have hsup := computable_sup_range hg hhi
  refine hsup.of_eq fun a => ?_
  apply le_antisymm
  · refine Finset.sup_le fun i hi_mem => ?_
    rw [Finset.mem_range] at hi_mem
    dsimp only [g]
    split_ifs with hli
    · exact Finset.le_sup (f := f a) (Finset.mem_Ico.mpr ⟨hli, hi_mem⟩)
    · exact Nat.zero_le _
  · refine Finset.sup_le fun i hi_mem => ?_
    rw [Finset.mem_Ico] at hi_mem
    have hmem : i ∈ Finset.range (hi a) := Finset.mem_range.mpr hi_mem.2
    have := Finset.le_sup (f := g a) hmem
    simpa [g, hi_mem.1] using this

private lemma computable_prod_range {α : Type*} [Primcodable α]
    {f : α → ℕ → ℕ} {n : α → ℕ}
    (hf : Computable₂ f) (hn : Computable n) :
    Computable (fun a => ∏ i ∈ Finset.range (n a), f a i) := by
  have hstep : Computable₂ (fun (a : α) (p : ℕ × ℕ) => p.2 * f a p.1) :=
    (Primrec.nat_mul.to_comp).comp
      (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))
  have hrec := Computable.nat_rec hn (Computable.const 1) hstep
  refine hrec.of_eq fun a => ?_
  generalize n a = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih]

private lemma computable_prod_Icc {α : Type*} [Primcodable α]
    {f : α → ℕ → ℕ} {lo hi : α → ℕ}
    (hf : Computable₂ f) (hlo : Computable lo) (hhi : Computable hi) :
    Computable (fun a => ∏ i ∈ Finset.Icc (lo a) (hi a), f a i) := by
  let g : α → ℕ → ℕ := fun a i => if lo a ≤ i then f a i else 1
  have hg : Computable₂ g :=
    computable_ite (computable_nat_le (hlo.comp Computable.fst) Computable.snd)
      hf (Computable.const 1)
  have hprod := computable_prod_range hg
    ((Primrec.nat_add.to_comp).comp hhi (Computable.const 1))
  refine hprod.of_eq fun a => ?_
  have hsub : Finset.Icc (lo a) (hi a) ⊆ Finset.range (hi a + 1) := by
    intro i hi_mem
    rw [Finset.mem_Icc] at hi_mem
    rw [Finset.mem_range]; omega
  rw [← Finset.prod_subset hsub]
  · refine Finset.prod_congr rfl fun i hi_mem => ?_
    rw [Finset.mem_Icc] at hi_mem
    simp [g, hi_mem.1]
  · intro i hi_mem hnot
    rw [Finset.mem_range] at hi_mem
    rw [Finset.mem_Icc] at hnot
    have hlt : ¬ lo a ≤ i := by omega
    simp [g, hlt]

private lemma computable_sum_range_int {α : Type*} [Primcodable α]
    {f : α → ℕ → ℤ} {n : α → ℕ}
    (hf : Computable₂ f) (hn : Computable n) :
    Computable (fun a => ∑ i ∈ Finset.range (n a), f a i) := by
  have hstep : Computable₂ (fun (a : α) (p : ℕ × ℤ) => p.2 + f a p.1) :=
    (primrec_int_add.to_comp).comp
      (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))
  have hrec := Computable.nat_rec hn (Computable.const (0 : ℤ)) hstep
  refine hrec.of_eq fun a => ?_
  generalize n a = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]

private lemma computable_prod_range_int {α : Type*} [Primcodable α]
    {f : α → ℕ → ℤ} {n : α → ℕ}
    (hf : Computable₂ f) (hn : Computable n) :
    Computable (fun a => ∏ i ∈ Finset.range (n a), f a i) := by
  have hstep : Computable₂ (fun (a : α) (p : ℕ × ℤ) => p.2 * f a p.1) :=
    (primrec_int_mul.to_comp).comp
      (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))
  have hrec := Computable.nat_rec hn (Computable.const (1 : ℤ)) hstep
  refine hrec.of_eq fun a => ?_
  generalize n a = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih]

private lemma computable_nat_find {α : Type*} [Primcodable α]
    {p : α → ℕ → Prop} [∀ a, DecidablePred (p a)]
    (hp : Computable₂ (fun a n => decide (p a n)))
    (hex : ∀ a, ∃ n, p a n) :
    Computable (fun a => Nat.find (hex a)) := by
  let q : α → ℕ →. Bool := fun a n => Part.some (decide (p a n))
  have hr : Partrec (fun a => Nat.rfind (q a)) := Partrec.rfind hp.partrec
  refine hr.of_eq fun a => ?_
  change Nat.rfind (q a) = Part.some (Nat.find (hex a))
  rw [Part.eq_some_iff, Nat.mem_rfind]
  refine ⟨?_, ?_⟩
  · simp [q, Nat.find_spec (hex a)]
  · intro m hm
    simp [q, Nat.find_min (hex a) hm]

private lemma rat_num_div_nat (z : ℤ) (m : ℕ) :
    ((z : ℚ) / (m : ℚ)).num = if m = 0 then 0 else z.tdiv (Nat.gcd m z.natAbs : ℤ) := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [if_neg hm]
    have hdiv : (z : ℚ) / (m : ℚ) = Rat.divInt z m := by
      rw [Rat.divInt_eq_div]; simp
    rw [hdiv, Rat.num_divInt]
    have hsign : (m : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by omega)
    have hgcd : (m : ℤ).gcd z = Nat.gcd m z.natAbs := rfl
    rw [hsign, one_mul, hgcd]
    have hdvd : (Nat.gcd m z.natAbs : ℤ) ∣ z := by
      have h1 : Nat.gcd m z.natAbs ∣ z.natAbs := Nat.gcd_dvd_right m z.natAbs
      exact Int.natCast_dvd.mpr h1
    exact (Int.tdiv_eq_ediv_of_dvd hdvd).symm

private lemma rat_den_div_nat (z : ℤ) (m : ℕ) :
    ((z : ℚ) / (m : ℚ)).den = if m = 0 then 1 else m / Nat.gcd m z.natAbs := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [if_neg hm]
    have hdiv : (z : ℚ) / (m : ℚ) = Rat.divInt z m := by
      rw [Rat.divInt_eq_div]; simp
    rw [hdiv, Rat.den_divInt]
    have hmZ : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    simp [hm, hmZ, Int.gcd]

private lemma computableRat_int_div_nat {α : Type*} [Primcodable α]
    {num : α → ℤ} {den : α → ℕ}
    (hnum : Computable num) (hden : Computable den) :
    ComputableRat (fun a => (num a : ℚ) / (den a : ℚ)) := by
  constructor
  · have hg : Computable (fun a => Nat.gcd (den a) (num a).natAbs) :=
      (primrec_nat_gcd.to_comp).comp hden ((primrec_int_natAbs.to_comp).comp hnum)
    have h := computable_ite (computable_eq hden (Computable.const 0)) (Computable.const (0 : ℤ))
      ((primrec_int_tdiv_nat.to_comp).comp hnum hg)
    exact h.of_eq fun a => (rat_num_div_nat (num a) (den a)).symm
  · have hg : Computable (fun a => Nat.gcd (den a) (num a).natAbs) :=
      (primrec_nat_gcd.to_comp).comp hden ((primrec_int_natAbs.to_comp).comp hnum)
    have h := computable_ite (computable_eq hden (Computable.const 0)) (Computable.const 1)
      ((Primrec.nat_div.to_comp).comp hden hg)
    exact h.of_eq fun a => (rat_den_div_nat (num a) (den a)).symm

/-! ## Part 3: Formal Computability of All Section 6 Construction Components -/

theorem computable_padicTauTilde {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable (padicTauTilde τ) := by
  unfold padicTauTilde
  exact computable_sup_Icc (hτc.comp Computable.snd) (Computable.const 2) Computable.id

theorem computable_padeBpNat (p : ℕ) [Fact p.Prime] :
    Computable₂ (padeBpNat p) := by
  unfold padeBpNat
  have hd3 : Computable (fun x : ℕ × ℕ => x.2 ^ 3) :=
    (primrec_nat_pow.to_comp).comp Computable.snd (Computable.const 3)
  have h256 : Computable (fun x : ℕ × ℕ => 256 ^ x.2) :=
    (primrec_nat_pow.to_comp).comp (Computable.const 256) Computable.snd
  have hbase : Computable (fun x : ℕ × ℕ => 64 * x.2 ^ 3 * 256 ^ x.2) :=
    (Primrec.nat_mul.to_comp).comp
      ((Primrec.nat_mul.to_comp).comp (Computable.const 64) hd3) h256
  have hpow1 : Computable (fun x : ℕ × ℕ => (64 * x.2 ^ 3 * 256 ^ x.2) ^ x.1) :=
    (primrec_nat_pow.to_comp).comp hbase Computable.fst
  have hval : Computable (fun x : ℕ × ℕ => padicValNat p x.2) :=
    (primrec_padicValNat_prime p).to_comp.comp Computable.snd
  have hpow2 : Computable (fun x : ℕ × ℕ => p ^ (2 * (1 + padicValNat p x.2))) :=
    (primrec_nat_pow.to_comp).comp (Computable.const p)
      ((Primrec.nat_mul.to_comp).comp (Computable.const 2)
        ((Primrec.nat_add.to_comp).comp (Computable.const 1) hval))
  exact (Primrec.nat_mul.to_comp).comp
    ((Primrec.nat_mul.to_comp).comp (Computable.const 72) hpow1) hpow2

theorem computable_padicV (p : ℕ) [Fact p.Prime] : Computable (padicV p) := by
  unfold padicV
  have hBp : Computable (fun d : ℕ => padeBpNat p (d - 1) d) :=
    (computable_padeBpNat p).comp
      ((Primrec.nat_sub.to_comp).comp Computable.id (Computable.const 1)) Computable.id
  have hexp : Computable (fun d : ℕ => 2 * d ^ 2) :=
    (Primrec.nat_mul.to_comp).comp (Computable.const 2)
      ((primrec_nat_pow.to_comp).comp Computable.id (Computable.const 2))
  have hpow : Computable (fun d : ℕ => padeBpNat p (d - 1) d ^ (2 * d ^ 2)) :=
    (primrec_nat_pow.to_comp).comp hBp hexp
  have hclog : Computable (fun d : ℕ => Nat.clog p (padeBpNat p (d - 1) d ^ (2 * d ^ 2))) :=
    (primrec_nat_clog.to_comp).comp (Computable.const p) hpow
  exact (primrec_nat_max.to_comp).comp (Computable.const 1) hclog

theorem computable_padicK (p : ℕ) [Fact p.Prime] : Computable (padicK p) := by
  unfold padicK
  set L : List ℕ := (List.range ((auxPrime p) ^ 2)).tail
  have hpred : Computable₂ (fun d k : ℕ =>
      (1 + k * p ^ padicV p d) % (auxPrime p) ^ 2 == auxPrime p) := by
    have hpow : Computable (fun x : ℕ × ℕ => p ^ padicV p x.1) :=
      (primrec_nat_pow.to_comp).comp (Computable.const p)
        ((computable_padicV p).comp Computable.fst)
    have hval : Computable (fun x : ℕ × ℕ => (1 + x.2 * p ^ padicV p x.1) % (auxPrime p) ^ 2) :=
      (Primrec.nat_mod.to_comp).comp
        ((Primrec.nat_add.to_comp).comp (Computable.const 1)
          ((Primrec.nat_mul.to_comp).comp Computable.snd hpow))
        (Computable.const ((auxPrime p) ^ 2))
    refine (computable_eq hval (Computable.const (auxPrime p))).of_eq fun x => ?_
    by_cases h : (1 + x.2 * p ^ padicV p x.1) % (auxPrime p) ^ 2 = auxPrime p <;> simp [h]
  have hfind : ∀ (l : List ℕ), Computable (fun d : ℕ => l.find? (fun k =>
      (1 + k * p ^ padicV p d) % (auxPrime p) ^ 2 == auxPrime p)) := by
    intro l
    induction l with
    | nil => exact Computable.const none
    | cons a t ih =>
      have ha : Computable (fun d : ℕ =>
          (1 + a * p ^ padicV p d) % (auxPrime p) ^ 2 == auxPrime p) :=
        hpred.comp Computable.id (Computable.const a)
      refine (Computable.cond ha (Computable.const (some a)) ih).of_eq fun d => ?_
      simp only [List.find?_cons]
      cases ((1 + a * p ^ padicV p d) % (auxPrime p) ^ 2 == auxPrime p) <;> rfl
  exact (Primrec.option_getD.to_comp).comp (hfind L) (Computable.const 1)

theorem computable_padicU (p : ℕ) [Fact p.Prime] : Computable (padicU p) := by
  unfold padicU
  exact (Primrec.nat_add.to_comp).comp (Computable.const 1)
    ((Primrec.nat_mul.to_comp).comp (computable_padicK p)
      ((primrec_nat_pow.to_comp).comp (Computable.const p) (computable_padicV p)))

theorem computable_c2PadicInvNat (p : ℕ) [Fact p.Prime] :
    Computable₂ (c2PadicInvNat p) := by
  unfold c2PadicInvNat
  have hn1 : Computable (fun x : ℕ × ℕ => x.1 + 1) :=
    (Primrec.nat_add.to_comp).comp Computable.fst (Computable.const 1)
  have hfac : Computable (fun x : ℕ × ℕ => (x.1 + 1).factorial) :=
    (primrec_nat_factorial.to_comp).comp hn1
  have hpv : Computable (fun x : ℕ × ℕ => p ^ padicV p x.2) :=
    (primrec_nat_pow.to_comp).comp (Computable.const p)
      ((computable_padicV p).comp Computable.snd)
  have hbase : Computable (fun x : ℕ × ℕ => 2 * (x.1 + 1).factorial * p ^ padicV p x.2) :=
    (Primrec.nat_mul.to_comp).comp
      ((Primrec.nat_mul.to_comp).comp (Computable.const 2) hfac) hpv
  have hpow1 : Computable (fun x : ℕ × ℕ => (2 * (x.1 + 1).factorial * p ^ padicV p x.2) ^ (x.1 + 1)) :=
    (primrec_nat_pow.to_comp).comp hbase hn1
  have hpow2 : Computable (fun x : ℕ × ℕ => 2 ^ ((x.1 + 1) * (x.1 + 2))) :=
    (primrec_nat_pow.to_comp).comp (Computable.const 2)
      ((Primrec.nat_mul.to_comp).comp hn1
        ((Primrec.nat_add.to_comp).comp Computable.fst (Computable.const 2)))
  exact (Primrec.nat_mul.to_comp).comp
    ((Primrec.nat_mul.to_comp).comp hfac hpow1) hpow2

theorem computable_c1PadicInvSq (p : ℕ) [Fact p.Prime] :
    Computable₂ (c1PadicInvSq p) := by
  unfold c1PadicInvSq
  have hn1 : Computable (fun x : ℕ × ℕ => x.1 + 1) :=
    (Primrec.nat_add.to_comp).comp Computable.fst (Computable.const 1)
  have hfac : Computable (fun x : ℕ × ℕ => (x.1 + 1).factorial) :=
    (primrec_nat_factorial.to_comp).comp hn1
  have hpv : Computable (fun x : ℕ × ℕ => p ^ x.2) :=
    (primrec_nat_pow.to_comp).comp (Computable.const p) Computable.snd
  exact (Primrec.nat_mul.to_comp).comp
    ((primrec_nat_pow.to_comp).comp hfac (Computable.const 2))
    ((primrec_nat_pow.to_comp).comp
      ((Primrec.nat_mul.to_comp).comp
        ((Primrec.nat_mul.to_comp).comp (Computable.const 2) hfac) hpv)
      ((Primrec.succ.to_comp).comp ((Primrec.nat_mul.to_comp).comp (Computable.const 2) Computable.fst)))

theorem computable_c2PadicInvSq (p : ℕ) [Fact p.Prime] :
    Computable₂ (c2PadicInvSq p) := by
  unfold c2PadicInvSq
  have hc1 := (computable_c1PadicInvSq p).comp Computable.fst
    ((computable_padicV p).comp Computable.snd)
  have h2 : Computable (fun x : ℕ × ℕ => 2 ^ ((x.1 + 1) * (2 * x.1 + 3))) :=
    (primrec_nat_pow.to_comp).comp (Computable.const 2)
    ((Primrec.nat_mul.to_comp).comp
      ((Primrec.succ.to_comp).comp Computable.fst)
      ((Primrec.nat_add.to_comp).comp
        ((Primrec.nat_mul.to_comp).comp (Computable.const 2) Computable.fst)
        (Computable.const 3)))
  exact (Primrec.nat_mul.to_comp).comp hc1 h2

theorem computable_padicT {τ : ℕ → ℕ} (p : ℕ) [Fact p.Prime] :
    Computable (padicT τ p) := by
  unfold padicT
  let t2 : ℕ := τ 2
  let P : (ℕ × ℕ) → ℕ → Prop := fun x K =>
    (4 * c2PadicInvSq p x.2 x.1) ^ (x.1 + 2) ≤ K ^ (max 1 t2)
  have hex : ∀ x, ∃ K, P x K := fun x => padicTTerm_exists (le_max_left 1 t2) p x.1 x.2
  have hP : Computable₂ (fun x K => decide (P x K)) := by
    have hD : Computable (fun a : (ℕ × ℕ) × ℕ => a.1.1) := Computable.fst.comp Computable.fst
    have hn : Computable (fun a : (ℕ × ℕ) × ℕ => a.1.2) := Computable.snd.comp Computable.fst
    have hc2 : Computable (fun a : (ℕ × ℕ) × ℕ => c2PadicInvSq p a.1.2 a.1.1) :=
      ((computable_c2PadicInvSq p).comp hn hD).of_eq fun _ => rfl
    have hlhs := (primrec_nat_pow.to_comp).comp
      ((Primrec.nat_mul.to_comp).comp (Computable.const 4) hc2)
      ((Primrec.nat_add.to_comp).comp hD (Computable.const 2))
    have hrhs : Computable (fun a : (ℕ × ℕ) × ℕ => a.2 ^ (max 1 t2)) :=
      (primrec_nat_pow.to_comp).comp Computable.snd (Computable.const (max 1 t2))
    exact computable_nat_le hlhs hrhs
  have hinner : Computable₂ (fun D n => padicTTerm t2 p D n) := by
    by_cases h : 1 ≤ t2
    · refine (computable_nat_find hP hex).of_eq fun x => ?_
      dsimp only
      unfold padicTTerm
      rw [dif_pos h]
      exact Nat.find_congr' fun {K} => by simp [P, Nat.max_eq_right h]
    · exact (Computable.const 2).of_eq fun x => by dsimp only; unfold padicTTerm; rw [dif_neg h]
  exact (primrec_nat_max.to_comp).comp (Computable.const 2)
    (computable_sup_Ico hinner (Computable.const 1) Computable.id)

/-! ### Computability of `padicEpoch` (6-Tuple State) -/

private abbrev EpochTuple := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def padicEpochTuple (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (k : ℕ) : EpochTuple :=
  let s := padicEpoch τ p k
  (s.D, s.d, s.qLow, s.HLow, s.qHigh, s.HHigh)

private def padicEpochTupleStep (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (t : EpochTuple) : EpochTuple :=
  let D := t.1
  let d := t.2.1
  let HLow := t.2.2.2.1
  let HHigh := t.2.2.2.2.2
  let nextPair : ℕ × ℕ :=
    if d < D then (D, d + 1)
    else if HLow < padicT τ p (D + 1) then (D, 2)
    else (D + 1, 2)
  let D' := nextPair.1
  let d' := nextPair.2
  let qL' := p ^ 3 * HLow ^ (τ d)
  let qH' := p ^ 4 * HHigh ^ (τ d)
  (D', d', qL', qL' ^ d', qH', 2 * padicU p d' * (2 * qH') ^ d')

private lemma computable_padicEpochTupleStep {τ : ℕ → ℕ} (hτc : Computable τ)
    (p : ℕ) [Fact p.Prime] : Computable (padicEpochTupleStep τ p) := by
  have hD : Computable (fun t : EpochTuple => t.1) := Computable.fst
  have hd : Computable (fun t : EpochTuple => t.2.1) := Computable.fst.comp Computable.snd
  have hHL : Computable (fun t : EpochTuple => t.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hHH : Computable (fun t : EpochTuple => t.2.2.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  let nextPair : EpochTuple → ℕ × ℕ := fun t =>
    if t.2.1 < t.1 then (t.1, t.2.1 + 1)
    else if t.2.2.2.1 < padicT τ p (t.1 + 1) then (t.1, 2)
    else (t.1 + 1, 2)
  have hnext : Computable nextPair :=
    computable_ite (computable_nat_lt hd hD)
      (hD.pair ((Primrec.nat_add.to_comp).comp hd (Computable.const 1)))
      (computable_ite
        (computable_nat_lt hHL
          ((computable_padicT (τ := τ) p).comp
            ((Primrec.nat_add.to_comp).comp hD (Computable.const 1))))
        (hD.pair (Computable.const 2))
        (((Primrec.nat_add.to_comp).comp hD (Computable.const 1)).pair (Computable.const 2)))
  have hD' : Computable (fun t : EpochTuple => (nextPair t).1) := Computable.fst.comp hnext
  have hd' : Computable (fun t : EpochTuple => (nextPair t).2) := Computable.snd.comp hnext
  have hτd : Computable (fun t : EpochTuple => τ t.2.1) := hτc.comp hd
  have hqL' : Computable (fun t : EpochTuple => p ^ 3 * t.2.2.2.1 ^ (τ t.2.1)) :=
    (Primrec.nat_mul.to_comp).comp (Computable.const (p ^ 3))
      ((primrec_nat_pow.to_comp).comp hHL hτd)
  have hqH' : Computable (fun t : EpochTuple => p ^ 4 * t.2.2.2.2.2 ^ (τ t.2.1)) :=
    (Primrec.nat_mul.to_comp).comp (Computable.const (p ^ 4))
      ((primrec_nat_pow.to_comp).comp hHH hτd)
  have hHL' : Computable (fun t : EpochTuple => (p ^ 3 * t.2.2.2.1 ^ (τ t.2.1)) ^ (nextPair t).2) :=
    (primrec_nat_pow.to_comp).comp hqL' hd'
  have hHH' : Computable (fun t : EpochTuple =>
      2 * padicU p (nextPair t).2 * (2 * (p ^ 4 * t.2.2.2.2.2 ^ (τ t.2.1))) ^ (nextPair t).2) :=
    (Primrec.nat_mul.to_comp).comp
      ((Primrec.nat_mul.to_comp).comp (Computable.const 2) ((computable_padicU p).comp hd'))
      ((primrec_nat_pow.to_comp).comp
        ((Primrec.nat_mul.to_comp).comp (Computable.const 2) hqH') hd')
  exact hD'.pair (hd'.pair (hqL'.pair (hHL'.pair (hqH'.pair hHH'))))

theorem computable_padicEpochTuple {τ : ℕ → ℕ} (hτc : Computable τ) (p : ℕ) [Fact p.Prime] :
    Computable (padicEpochTuple τ p) := by
  let init : EpochTuple :=
    let s := padicEpochInit p
    (s.D, s.d, s.qLow, s.HLow, s.qHigh, s.HHigh)
  have hstep : Computable₂ (fun (_ : ℕ) (x : ℕ × EpochTuple) => padicEpochTupleStep τ p x.2) :=
    (computable_padicEpochTupleStep hτc p).comp (Computable.snd.comp Computable.snd)
  have hrec := Computable.nat_rec Computable.id (Computable.const init) hstep
  refine hrec.of_eq fun k => ?_
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (padicEpochTupleStep τ p) ih

theorem computable_padicD {τ : ℕ → ℕ} (hτc : Computable τ) (p : ℕ) [Fact p.Prime] :
    Computable (padicD τ p) :=
  Computable.fst.comp (computable_padicEpochTuple hτc p)

theorem computable_padicDeg {τ : ℕ → ℕ} (hτc : Computable τ) (p : ℕ) [Fact p.Prime] :
    Computable (padicDeg τ p) :=
  (Computable.fst.comp Computable.snd).comp (computable_padicEpochTuple hτc p)

theorem computable_padicQLow {τ : ℕ → ℕ} (hτc : Computable τ) (p : ℕ) [Fact p.Prime] :
    Computable (padicQLow τ p) :=
  (Computable.fst.comp (Computable.snd.comp Computable.snd)).comp
    (computable_padicEpochTuple hτc p)

theorem computable_padicHLow {τ : ℕ → ℕ} (hτc : Computable τ) (p : ℕ) [Fact p.Prime] :
    Computable (padicHLow τ p) :=
  (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))).comp
    (computable_padicEpochTuple hτc p)

theorem computable_padicQHigh {τ : ℕ → ℕ} (hτc : Computable τ) (p : ℕ) [Fact p.Prime] :
    Computable (padicQHigh τ p) :=
  (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))).comp
    (computable_padicEpochTuple hτc p)

theorem computable_padicHHigh {τ : ℕ → ℕ} (hτc : Computable τ) (p : ℕ) [Fact p.Prime] :
    Computable (padicHHigh τ p) :=
  (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))).comp
    (computable_padicEpochTuple hτc p)

/-! ### Computability of `padicK0` via `Partrec.rfind` -/

theorem computable_padicK0 {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (hτc : Computable τ) (p : ℕ) [Fact p.Prime] :
    Computable (fun n => if hn : 1 ≤ n then padicK0 τ hτ p n hn else 0) := by
  let P : ℕ → ℕ → Prop := fun n k =>
    if 1 ≤ n then padicDeg τ p k = n + 1 else k = 0
  have hP_dec : Computable₂ (fun n k : ℕ => decide (P n k)) := by
    have h := computable_ite (computable_nat_le (Computable.const 1) Computable.fst)
      (computable_eq ((computable_padicDeg hτc p).comp Computable.snd)
        ((Primrec.nat_add.to_comp).comp Computable.fst (Computable.const 1)))
      (computable_eq Computable.snd (Computable.const 0))
    refine h.of_eq fun x => ?_
    rcases x with ⟨n, k⟩
    by_cases hn : 1 ≤ n <;> simp [P, hn]
  have hex : ∀ n, ∃ k, P n k := by
    intro n
    by_cases hn : 1 ≤ n
    · rcases padicDeg_frequently_eq τ hτ p (by omega : 2 ≤ n + 1) 0 with ⟨k, _, hdk⟩
      exact ⟨k, by simp [P, hn, hdk]⟩
    · exact ⟨0, by simp [P, hn]⟩
  refine (computable_nat_find hP_dec hex).of_eq fun n => ?_
  by_cases hn : 1 ≤ n
  · rw [dif_pos hn]
    unfold padicK0
    apply le_antisymm
    · refine Nat.find_min' (hex n) ?_
      have hspec := Nat.find_spec (padicDeg_frequently_eq τ hτ p (by omega : 2 ≤ n + 1) 0)
      simpa [P, hn] using hspec.2
    · refine Nat.find_min' (padicDeg_frequently_eq τ hτ p (by omega : 2 ≤ n + 1) 0) ?_
      have hspec := Nat.find_spec (hex n)
      exact ⟨Nat.zero_le _, by simpa [P, hn] using hspec⟩
  · rw [dif_neg hn]
    exact Nat.eq_zero_of_le_zero (Nat.find_min' (hex n) (by simp [P, hn]))

/-! ### Computability of `padicBinomApprox` -/

private lemma ratBinom_one_div_mul_eq (p d k v j : ℕ) :
    ratBinom ((1 : ℚ) / (d : ℚ)) j * ((k : ℚ) * (p : ℚ) ^ v) ^ j =
      ((if d = 0 then
          (∏ i ∈ Finset.range j, -(i : ℤ)) * ((k * p ^ v : ℕ) : ℤ) ^ j
        else
          (∏ i ∈ Finset.range j, (1 - (i : ℤ) * (d : ℤ))) * ((k * p ^ v : ℕ) : ℤ) ^ j : ℤ) : ℚ) /
      ((if d = 0 then j.factorial else d ^ j * j.factorial : ℕ) : ℚ) := by
  unfold ratBinom
  by_cases hd : d = 0
  · subst hd
    simp only [↓reduceIte, Nat.cast_zero, div_zero, zero_sub]
    push_cast
    rw [div_mul_eq_mul_div]
  · rw [if_neg hd, if_neg hd]
    have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    have hprod : (∏ i ∈ Finset.range j, ((1 : ℚ) / (d : ℚ) - (i : ℚ))) =
        ((∏ i ∈ Finset.range j, (1 - (i : ℤ) * (d : ℤ)) : ℤ) : ℚ) / ((d ^ j : ℕ) : ℚ) := by
      have hterm : ∀ i ∈ Finset.range j,
          (1 : ℚ) / (d : ℚ) - (i : ℚ) = ((1 - (i : ℤ) * (d : ℤ) : ℤ) : ℚ) / (d : ℚ) := by
        intro i _
        push_cast
        field_simp [hdQ]
      rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_const,
        Finset.card_range]
      push_cast
      rfl
    rw [hprod]
    push_cast
    rw [div_div, div_mul_eq_mul_div]

theorem computable_padicBinomApprox (p : ℕ) [Fact p.Prime] :
    Computable (fun x : ℕ × ℕ × ℕ × ℕ => padicBinomApprox p x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let Args := ℕ × ℕ × ℕ × ℕ
  let numF : Args → ℕ → ℤ := fun x j =>
    let d := x.1; let k := x.2.1; let v := x.2.2.1
    if d = 0 then
      (∏ i ∈ Finset.range j, -(i : ℤ)) * ((k * p ^ v : ℕ) : ℤ) ^ j
    else
      (∏ i ∈ Finset.range j, (1 - (i : ℤ) * (d : ℤ))) * ((k * p ^ v : ℕ) : ℤ) ^ j
  let denF : Args → ℕ → ℕ := fun x j =>
    let d := x.1
    if d = 0 then j.factorial else d ^ j * j.factorial
  have hd : Computable (fun a : Args × ℕ => a.1.1) := Computable.fst.comp Computable.fst
  have hk : Computable (fun a : Args × ℕ => a.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hv : Computable (fun a : Args × ℕ => a.1.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hj : Computable (fun a : Args × ℕ => a.2) := Computable.snd
  have hprod0 : Computable (fun a : Args × ℕ => ∏ i ∈ Finset.range a.2, -(i : ℤ)) :=
    computable_prod_range_int
      ((primrec_int_neg.to_comp).comp ((primrec_int_ofNat.to_comp).comp Computable.snd)) hj
  have hprod1 : Computable (fun a : Args × ℕ => ∏ i ∈ Finset.range a.2, (1 - (i : ℤ) * (a.1.1 : ℤ))) :=
    computable_prod_range_int
      ((primrec_int_sub.to_comp).comp (Computable.const (1 : ℤ))
        ((primrec_int_mul.to_comp).comp
          ((primrec_int_ofNat.to_comp).comp Computable.snd)
          ((primrec_int_ofNat.to_comp).comp (hd.comp Computable.fst)))) hj
  have hkpv : Computable (fun a : Args × ℕ => ((a.1.2.1 * p ^ a.1.2.2.1 : ℕ) : ℤ) ^ a.2) :=
    (primrec_int_pow.to_comp).comp
      ((primrec_int_ofNat.to_comp).comp
        ((Primrec.nat_mul.to_comp).comp hk
          ((primrec_nat_pow.to_comp).comp (Computable.const p) hv))) hj
  have hnumF : Computable₂ numF :=
    computable_ite (computable_eq hd (Computable.const 0))
      ((primrec_int_mul.to_comp).comp hprod0 hkpv)
      ((primrec_int_mul.to_comp).comp hprod1 hkpv)
  have hdenF : Computable₂ denF :=
    computable_ite (computable_eq hd (Computable.const 0))
      ((primrec_nat_factorial.to_comp).comp hj)
      ((Primrec.nat_mul.to_comp).comp
        ((primrec_nat_pow.to_comp).comp hd hj)
        ((primrec_nat_factorial.to_comp).comp hj))
  have hqRat : ComputableRat (fun a : Args × ℕ => (numF a.1 a.2 : ℚ) / (denF a.1 a.2 : ℚ)) :=
    computableRat_int_div_nat hnumF hdenF
  have hterm : Computable₂ (fun x : Args => fun j : ℕ =>
      let q : ℚ := ratBinom ((1 : ℚ) / (x.1 : ℚ)) j * ((x.2.1 : ℚ) * (p : ℚ) ^ x.2.2.1) ^ j
      q.num * Nat.gcdA q.den (p ^ (x.2.2.2 + 1))) := by
    have hM1 : Computable (fun a : Args × ℕ => p ^ (a.1.2.2.2 + 1)) :=
      (primrec_nat_pow.to_comp).comp (Computable.const p)
        ((Primrec.nat_add.to_comp).comp
          (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
          (Computable.const 1))
    have hcomp := (primrec_int_mul.to_comp).comp hqRat.1
      ((primrec_nat_gcdA.to_comp).comp hqRat.2 hM1)
    refine hcomp.of_eq fun a => ?_
    rcases a with ⟨⟨d, k, v, M⟩, j⟩
    have hqeq := (ratBinom_one_div_mul_eq p d k v j).symm
    dsimp only [numF, denF]
    rw [hqeq]
  have hM : Computable (fun x : Args => x.2.2.2 + 1) :=
    (Primrec.nat_add.to_comp).comp
      (Computable.snd.comp (Computable.snd.comp Computable.snd)) (Computable.const 1)
  exact computable_sum_range_int hterm hM

/-! ### Computability of `polyHeight (padicTranslatePolyComp ...)` and `padicTree` -/

private lemma polyHeight_padicTranslatePolyComp_eq (d u q : ℕ) (a : ℤ) :
    polyHeight (padicTranslatePolyComp d u q a) =
      (Finset.range (d + 1)).sup (fun j => (padicTranslateCoeff d u q a j).natAbs) := by
  unfold polyHeight
  apply le_antisymm
  · refine Finset.sup_le fun j hj => ?_
    have hmem : j ∈ (Finset.range (d + 1)).filter (fun i => padicTranslateCoeff d u q a i ≠ 0) := hj
    have hjr : j ∈ Finset.range (d + 1) := (Finset.mem_filter.mp hmem).1
    have hcoeff : (padicTranslatePolyComp d u q a).coeff j = padicTranslateCoeff d u q a j := rfl
    rw [hcoeff]
    exact Finset.le_sup (f := fun i => (padicTranslateCoeff d u q a i).natAbs) hjr
  · refine Finset.sup_le fun j hj => ?_
    by_cases h0 : padicTranslateCoeff d u q a j = 0
    · simp [h0]
    · have hmem : j ∈ (padicTranslatePolyComp d u q a).support :=
        Finset.mem_filter.mpr ⟨hj, h0⟩
      have hcoeff : (padicTranslatePolyComp d u q a).coeff j = padicTranslateCoeff d u q a j := rfl
      rw [← hcoeff]
      exact Finset.le_sup (f := fun i => ((padicTranslatePolyComp d u q a).coeff i).natAbs) hmem

private lemma computable_polyHeight_padicTranslatePolyComp :
    Computable (fun x : ℕ × ℕ × ℕ × ℤ => polyHeight (padicTranslatePolyComp x.1 x.2.1 x.2.2.1 x.2.2.2)) := by
  let Args := ℕ × ℕ × ℕ × ℤ
  have hd : Computable (fun a : Args × ℕ => a.1.1) := Computable.fst.comp Computable.fst
  have hu : Computable (fun a : Args × ℕ => a.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hq : Computable (fun a : Args × ℕ => a.1.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have ha : Computable (fun a : Args × ℕ => a.1.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hj : Computable (fun a : Args × ℕ => a.2) := Computable.snd
  have hcoeff : Computable₂ (fun x : Args => fun j : ℕ =>
      (padicTranslateCoeff x.1 x.2.1 x.2.2.1 x.2.2.2 j).natAbs) := by
    have hchoose : Computable (fun a : Args × ℕ => (Nat.choose a.1.1 a.2 : ℤ)) :=
      (primrec_int_ofNat.to_comp).comp ((primrec_nat_choose.to_comp).comp hd hj)
    have hnega : Computable (fun a : Args × ℕ => (-a.1.2.2.2) ^ (a.1.1 - a.2)) :=
      (primrec_int_pow.to_comp).comp ((primrec_int_neg.to_comp).comp ha)
        ((Primrec.nat_sub.to_comp).comp hd hj)
    have hqu : Computable (fun a : Args × ℕ => (a.1.2.2.1 : ℤ) ^ a.1.1 * (a.1.2.1 : ℤ)) :=
      (primrec_int_mul.to_comp).comp
        ((primrec_int_pow.to_comp).comp ((primrec_int_ofNat.to_comp).comp hq) hd)
        ((primrec_int_ofNat.to_comp).comp hu)
    have hsub0 : Computable (fun a : Args × ℕ =>
        if a.2 = 0 then (a.1.2.2.1 : ℤ) ^ a.1.1 * (a.1.2.1 : ℤ) else 0) :=
      computable_ite (computable_eq hj (Computable.const 0)) hqu (Computable.const (0 : ℤ))
    have hval : Computable (fun a : Args × ℕ =>
        padicTranslateCoeff a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2) :=
      computable_ite (computable_nat_le hj hd)
        ((primrec_int_sub.to_comp).comp
          ((primrec_int_mul.to_comp).comp hchoose hnega) hsub0)
        (Computable.const (0 : ℤ))
    exact (primrec_int_natAbs.to_comp).comp hval
  have hsup := computable_sup_range hcoeff
    ((Primrec.nat_add.to_comp).comp Computable.fst (Computable.const 1))
  refine hsup.of_eq fun x => ?_
  exact (polyHeight_padicTranslatePolyComp_eq x.1 x.2.1 x.2.2.1 x.2.2.2).symm

private abbrev TreeTuple := ℕ × ℤ × ℕ

private def padicTreeTuple (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (bits : List Bool) (k : ℕ) :
    TreeTuple :=
  let s := padicTree τ p (fun i => bits.getD i false) k
  (s.e, s.a, s.H)

private def padicTreeTupleStep (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
    (bits : List Bool) (pks : ℕ × TreeTuple) : TreeTuple :=
  let k := pks.1
  let se := pks.2.1
  let sa := pks.2.2.1
  let sH := pks.2.2.2
  let dk := padicDeg τ p k
  let dk1 := padicDeg τ p (k + 1)
  let e1 := Nat.clog p (p ^ 3 * sH ^ (τ dk))
  let q1 := p ^ e1
  let bit := bits.getD k false
  let b : ℤ := if bit then 1 else 0
  let approx := padicBinomApprox p dk (padicK p dk) (padicV p dk) e1
  let raw : ℤ := sa + ((p ^ se : ℕ) : ℤ) * approx + (1 + b) * ((p ^ (e1 - 2) : ℕ) : ℤ)
  let a1 : ℤ := raw % (q1 : ℤ)
  let H1 := polyHeight (padicTranslatePolyComp dk1 (padicU p dk1) q1 a1)
  (e1, a1, H1)

private def treeStepE1 (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
    (x : List Bool × (ℕ × TreeTuple)) : ℕ :=
  Nat.clog p (p ^ 3 * x.2.2.2.2 ^ (τ (padicDeg τ p x.2.1)))

private def treeStepA1 (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
    (x : List Bool × (ℕ × TreeTuple)) : ℤ :=
  let dk := padicDeg τ p x.2.1
  let e1 := treeStepE1 τ p x
  let b : ℤ := if x.1.getD x.2.1 false then 1 else 0
  let approx := padicBinomApprox p dk (padicK p dk) (padicV p dk) e1
  let raw : ℤ := x.2.2.2.1 + ((p ^ x.2.2.1 : ℕ) : ℤ) * approx + (1 + b) * ((p ^ (e1 - 2) : ℕ) : ℤ)
  raw % ((p ^ e1 : ℕ) : ℤ)

private def treeStepH1 (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
    (x : List Bool × (ℕ × TreeTuple)) : ℕ :=
  let dk1 := padicDeg τ p (x.2.1 + 1)
  polyHeight (padicTranslatePolyComp dk1 (padicU p dk1) (p ^ treeStepE1 τ p x) (treeStepA1 τ p x))

private lemma computable_treeStepE1 {τ : ℕ → ℕ} (hτc : Computable τ)
    (p : ℕ) [Fact p.Prime] : Computable (treeStepE1 τ p) := by
  unfold treeStepE1
  have hk : Computable (fun x : List Bool × (ℕ × TreeTuple) => x.2.1) :=
    Computable.fst.comp Computable.snd
  have hsH : Computable (fun x : List Bool × (ℕ × TreeTuple) => x.2.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  exact (primrec_nat_clog.to_comp).comp (Computable.const p)
    ((Primrec.nat_mul.to_comp).comp (Computable.const (p ^ 3))
      ((primrec_nat_pow.to_comp).comp hsH (hτc.comp ((computable_padicDeg hτc p).comp hk))))

private lemma computable_treeStepA1 {τ : ℕ → ℕ} (hτc : Computable τ)
    (p : ℕ) [Fact p.Prime] : Computable (treeStepA1 τ p) := by
  unfold treeStepA1
  let Inp := List Bool × (ℕ × TreeTuple)
  have hk : Computable (fun x : Inp => x.2.1) := Computable.fst.comp Computable.snd
  have hse : Computable (fun x : Inp => x.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hsa : Computable (fun x : Inp => x.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hdk : Computable (fun x : Inp => padicDeg τ p x.2.1) :=
    (computable_padicDeg hτc p).comp hk
  have he1 : Computable (treeStepE1 τ p) := computable_treeStepE1 hτc p
  have hq1 : Computable (fun x : Inp => p ^ treeStepE1 τ p x) :=
    (primrec_nat_pow.to_comp).comp (Computable.const p) he1
  have hbit : Computable (fun x : Inp => x.1.getD x.2.1 false) :=
    ((Primrec.option_getD.to_comp).comp
      ((Primrec.list_getElem?.to_comp).comp Computable.fst hk)
      (Computable.const false)).of_eq fun _ => List.getD_eq_getElem?_getD.symm
  have hb : Computable (fun x : Inp => if x.1.getD x.2.1 false then (1 : ℤ) else (0 : ℤ)) :=
    (Computable.cond hbit (Computable.const (1 : ℤ)) (Computable.const (0 : ℤ))).of_eq fun x => by
      cases x.1.getD x.2.1 false <;> rfl
  have harg : Computable (fun x : Inp =>
      (padicDeg τ p x.2.1, padicK p (padicDeg τ p x.2.1),
        padicV p (padicDeg τ p x.2.1), treeStepE1 τ p x)) :=
    hdk.pair (((computable_padicK p).comp hdk).pair (((computable_padicV p).comp hdk).pair he1))
  have happrox : Computable (fun x : Inp =>
      padicBinomApprox p (padicDeg τ p x.2.1) (padicK p (padicDeg τ p x.2.1))
        (padicV p (padicDeg τ p x.2.1)) (treeStepE1 τ p x)) :=
    ((computable_padicBinomApprox p).comp harg).of_eq fun _ => rfl
  have hpse : Computable (fun x : Inp => ((p ^ x.2.2.1 : ℕ) : ℤ)) :=
    (primrec_int_ofNat.to_comp).comp ((primrec_nat_pow.to_comp).comp (Computable.const p) hse)
  have hpe12 : Computable (fun x : Inp => ((p ^ (treeStepE1 τ p x - 2) : ℕ) : ℤ)) :=
    (primrec_int_ofNat.to_comp).comp
      ((primrec_nat_pow.to_comp).comp (Computable.const p)
        ((Primrec.nat_sub.to_comp).comp he1 (Computable.const 2)))
  have hraw := (primrec_int_add.to_comp).comp
    ((primrec_int_add.to_comp).comp hsa ((primrec_int_mul.to_comp).comp hpse happrox))
    ((primrec_int_mul.to_comp).comp
      ((primrec_int_add.to_comp).comp (Computable.const (1 : ℤ)) hb) hpe12)
  exact ((primrec_int_emod_nat.to_comp).comp hraw hq1).of_eq fun _ => rfl

private lemma computable_treeStepH1 {τ : ℕ → ℕ} (hτc : Computable τ)
    (p : ℕ) [Fact p.Prime] : Computable (treeStepH1 τ p) := by
  unfold treeStepH1
  let Inp := List Bool × (ℕ × TreeTuple)
  have hk : Computable (fun x : Inp => x.2.1) := Computable.fst.comp Computable.snd
  have hdk1 : Computable (fun x : Inp => padicDeg τ p (x.2.1 + 1)) :=
    (computable_padicDeg hτc p).comp ((Primrec.nat_add.to_comp).comp hk (Computable.const 1))
  have hq1 : Computable (fun x : Inp => p ^ treeStepE1 τ p x) :=
    (primrec_nat_pow.to_comp).comp (Computable.const p) (computable_treeStepE1 hτc p)
  have harg : Computable (fun x : Inp =>
      (padicDeg τ p (x.2.1 + 1), padicU p (padicDeg τ p (x.2.1 + 1)),
        p ^ treeStepE1 τ p x, treeStepA1 τ p x)) :=
    hdk1.pair (((computable_padicU p).comp hdk1).pair (hq1.pair (computable_treeStepA1 hτc p)))
  exact (computable_polyHeight_padicTranslatePolyComp.comp harg).of_eq fun _ => rfl

private lemma computable_padicTreeTupleStep {τ : ℕ → ℕ} (hτc : Computable τ)
    (p : ℕ) [Fact p.Prime] : Computable₂ (padicTreeTupleStep τ p) := by
  have h := (computable_treeStepE1 hτc p).pair
    ((computable_treeStepA1 hτc p).pair (computable_treeStepH1 hτc p))
  exact h.of_eq fun x => by
    rcases x with ⟨bits, k, se, sa, sH⟩
    rfl

theorem computable_padicTreeTuple {τ : ℕ → ℕ} (hτc : Computable τ) (p : ℕ) [Fact p.Prime] :
    Computable₂ (padicTreeTuple τ p) := by
  let init : TreeTuple :=
    let s := padicTreeInit p
    (s.e, s.a, s.H)
  have hstep : Computable₂ (fun (a : List Bool × ℕ) (pks : ℕ × TreeTuple) =>
      padicTreeTupleStep τ p a.1 pks) :=
    (computable_padicTreeTupleStep hτc p).comp
      (Computable.fst.comp Computable.fst) Computable.snd
  have hrec := Computable.nat_rec (α := List Bool × ℕ) Computable.snd (Computable.const init) hstep
  refine hrec.of_eq fun x => ?_
  rcases x with ⟨bits, k⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    change padicTreeTupleStep τ p bits (k, Nat.rec init (fun y IH => padicTreeTupleStep τ p bits (y, IH)) k) =
      padicTreeTuple τ p bits (k + 1)
    rw [ih]
    rfl

/-! ### Computability of `padicExpE`, `padicMStar`, `padicK1`, and the 4 Main Exports -/

theorem computable_padicExpE {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable (padicExpE τ) := by
  unfold padicExpE
  exact computable_prod_Icc
    ((Primrec.nat_mul.to_comp).comp Computable.snd (hτc.comp Computable.snd))
    (Computable.const 2) Computable.id

theorem computable_padicMStar {τ : ℕ → ℕ} (hτc : Computable τ) (p : ℕ) [Fact p.Prime] :
    Computable (padicMStar τ p) := by
  unfold padicMStar
  have hinner : Computable₂ (fun (_ : ℕ) (d : ℕ) => p ^ 4 * (2 * padicU p d * 2 ^ d) ^ τ d) :=
    (Primrec.nat_mul.to_comp).comp (Computable.const (p ^ 4))
      ((primrec_nat_pow.to_comp).comp
        ((Primrec.nat_mul.to_comp).comp
          ((Primrec.nat_mul.to_comp).comp (Computable.const 2)
            ((computable_padicU p).comp Computable.snd))
          ((primrec_nat_pow.to_comp).comp (Computable.const 2) Computable.snd))
        (hτc.comp Computable.snd))
  exact (primrec_nat_max.to_comp).comp (Computable.const (p ^ 4))
    (computable_sup_Icc hinner (Computable.const 2) Computable.id)

theorem computable_padicK1 {τ : ℕ → ℕ} (hτc : Computable τ) (p : ℕ) [Fact p.Prime] :
    Computable (padicK1 τ p) := by
  unfold padicK1
  have hE := computable_padicExpE hτc
  have hM := computable_padicMStar hτc p
  exact (Primrec.nat_mul.to_comp).comp
    ((primrec_nat_pow.to_comp).comp (Computable.const (p ^ 4)) hE)
    ((primrec_nat_pow.to_comp).comp hM
      ((Primrec.nat_mul.to_comp).comp Computable.id hE))

theorem computableRat_padicCExpRat {τ : ℕ → ℕ} (hτc : Computable τ) :
    ComputableRat (padicCExpRat τ) := by
  have heq : ∀ n : ℕ, padicCExpRat τ n =
      (((n * (2 * n + 3) ^ 2 * padicExpE τ n + 2 * n + 5 : ℕ) : ℤ) : ℚ) / ((2 : ℕ) : ℚ) := by
    intro n
    unfold padicCExpRat
    push_cast
    ring
  have hnum : Computable (fun n : ℕ => ((n * (2 * n + 3) ^ 2 * padicExpE τ n + 2 * n + 5 : ℕ) : ℤ)) :=
    (primrec_int_ofNat.to_comp).comp
      ((Primrec.nat_add.to_comp).comp
        ((Primrec.nat_add.to_comp).comp
          ((Primrec.nat_mul.to_comp).comp
            ((Primrec.nat_mul.to_comp).comp Computable.id
              ((primrec_nat_pow.to_comp).comp
                ((Primrec.nat_add.to_comp).comp
                  ((Primrec.nat_mul.to_comp).comp (Computable.const 2) Computable.id)
                  (Computable.const 3))
                (Computable.const 2)))
            (computable_padicExpE hτc))
          ((Primrec.nat_mul.to_comp).comp (Computable.const 2) Computable.id))
        (Computable.const 5))
  have hrat := computableRat_int_div_nat hnum (Computable.const 2)
  exact ⟨hrat.1.of_eq fun n => by rw [heq n], hrat.2.of_eq fun n => by rw [heq n]⟩

theorem computableRat_padicCConstRat {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (hτc : Computable τ) (p : ℕ) [Fact p.Prime] :
    ComputableRat (padicCConstRat τ hτ p) := by
  let k0 : ℕ → ℕ := fun n => if hn : 1 ≤ n then padicK0 τ hτ p n hn else 0
  let D : ℕ → ℕ := fun n =>
    if 1 ≤ n then
      c2PadicInvNat p n (n + 1) * (max (padicQHigh τ p (k0 n)) (padicK1 τ p n)) ^ (n * (n + 2))
    else 1
  have hk0 : Computable k0 := computable_padicK0 hτ hτc p
  have hD : Computable D := by
    refine computable_ite (computable_nat_le (Computable.const 1) Computable.id) ?_ (Computable.const 1)
    have hc2 : Computable (fun n : ℕ => c2PadicInvNat p n (n + 1)) :=
      (computable_c2PadicInvNat p).comp Computable.id
        ((Primrec.nat_add.to_comp).comp Computable.id (Computable.const 1))
    have hqH : Computable (fun n : ℕ => padicQHigh τ p (k0 n)) :=
      (computable_padicQHigh hτc p).comp hk0
    have hK1 : Computable (padicK1 τ p) := computable_padicK1 hτc p
    have hmax : Computable (fun n : ℕ => max (padicQHigh τ p (k0 n)) (padicK1 τ p n)) :=
      (primrec_nat_max.to_comp).comp hqH hK1
    have hexp : Computable (fun n : ℕ => n * (n + 2)) :=
      (Primrec.nat_mul.to_comp).comp Computable.id
        ((Primrec.nat_add.to_comp).comp Computable.id (Computable.const 2))
    exact (Primrec.nat_mul.to_comp).comp hc2 ((primrec_nat_pow.to_comp).comp hmax hexp)
  have heq : ∀ n : ℕ, padicCConstRat τ hτ p n = ((1 : ℤ) : ℚ) / (D n : ℚ) := by
    intro n
    unfold padicCConstRat
    by_cases hn : 1 ≤ n
    · rw [dif_pos hn]
      simp [D, k0, hn]
    · rw [dif_neg hn]
      simp [D, hn]
  have hrat := computableRat_int_div_nat (Computable.const (1 : ℤ)) hD
  exact ⟨hrat.1.of_eq fun n => by rw [heq n], hrat.2.of_eq fun n => by rw [heq n]⟩

theorem computable_padicModulus : Computable padicModulus :=
  Computable.id

theorem computable_padicAPrefix {τ : ℕ → ℕ} (hτc : Computable τ) (p : ℕ) [Fact p.Prime] :
    Computable₂ (padicAPrefix τ p) := by
  exact (Computable.fst.comp Computable.snd).comp (computable_padicTreeTuple hτc p)

/-! ## Part 4: Strengthened `theorem_1_3_computable` -/

/-- Strengthened Theorem 1.3 with formal Turing computability (`Computable` / `ComputableRat`)
of the rational transcendence-measure bounds, finite-prefix modulus, and finite-prefix integer
approximants, matching the second conjunct of `comparator/Challenge.lean`. -/
theorem theorem_1_3_computable (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] :
    ∃ (Φp : (ℕ → Bool) → ℤ_[p]) (cp Cp : ℕ → ℚ) (Lp : ℕ → ℕ) (b : List Bool → ℕ → ℤ),
      Continuous Φp ∧ Function.Injective Φp ∧
      (∀ n ≥ 1, (0 : ℚ) < cp n ∧ (0 : ℚ) < Cp n) ∧
      (Computable τ → ComputableRat cp ∧ ComputableRat Cp ∧ Computable Lp ∧ Computable₂ b) ∧
      (∀ ε M, 1 ≤ M →
        ‖((Φp ε : ℤ_[p]) : ℚ_[p]) -
          (b (List.ofFn (fun i : Fin (Lp M) => ε i)) M : ℚ_[p])‖ < (p : ℝ)⁻¹ ^ M) ∧
      (∀ ε,
        IsPadicTNumber p ((Φp ε : ℤ_[p]) : ℚ_[p]) ∧
        (∀ d ≥ 2, ((τ d - 1 : ℕ) : EReal) ≤ padicKoksmaWStar p ((Φp ε : ℤ_[p]) : ℚ_[p]) d ∧
                  padicKoksmaWStar p ((Φp ε : ℤ_[p]) : ℚ_[p]) d ≤ padicMahlerW p ((Φp ε : ℤ_[p]) : ℚ_[p]) d) ∧
        (∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
          (cp n : ℝ) * (polyHeight P : ℝ) ^ (-(Cp n : ℝ)) ≤
            ‖Polynomial.aeval ((Φp ε : ℤ_[p]) : ℚ_[p]) P‖)) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  let τ' := padicTauTilde τ
  have hτ' : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ' d := fun d hd => padicTauTilde_ge_four_sq τ hτ hd
  have hτ'_mono : ∀ d₁ d₂, 2 ≤ d₁ → d₁ ≤ d₂ → τ' d₁ ≤ τ' d₂ := fun _ _ _ h => padicTauTilde_mono τ h
  refine ⟨padicPhi τ' hτ' p, padicCConstRat τ' hτ' p, padicCExpRat τ',
    padicModulus, padicAPrefix τ' p,
    padicPhi_continuous τ' hτ' p,
    padicPhi_injective τ' hτ' p,
    fun n hn => ⟨padicCConstRat_pos τ' hτ' p hn, padicCExpRat_pos τ' hτ' hn⟩,
    fun hτc =>
      have hτ'c : Computable τ' := computable_padicTauTilde hτc
      ⟨computableRat_padicCConstRat hτ' hτ'c p,
       computableRat_padicCExpRat hτ'c,
       computable_padicModulus,
       computable_padicAPrefix hτ'c p⟩,
    fun ε M hM => by
      rw [padicAPrefix_eq]
      exact lemma_6_2_iv_approx τ' hτ' p ε M hM,
    ?_⟩
  intro ε
  have hmeas : ∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
      padicCConst τ' hτ' p n * (polyHeight P : ℝ) ^ (-padicCExp τ' n) ≤
        ‖Polynomial.aeval ((padicPhi τ' hτ' p ε : ℤ_[p]) : ℚ_[p]) P‖ :=
    fun n hn P hP0 hPdeg => proposition_6_5 τ' hτ' hτ'_mono p ε hn P hP0 hPdeg
  have hmeasRat : ∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
      (padicCConstRat τ' hτ' p n : ℝ) * (polyHeight P : ℝ) ^ (-(padicCExpRat τ' n : ℝ)) ≤
        ‖Polynomial.aeval ((padicPhi τ' hτ' p ε : ℤ_[p]) : ℚ_[p]) P‖ := by
    intro n hn P hP0 hPdeg
    rw [padicCExpRat_eq]
    have hH_nonneg : (0 : ℝ) ≤ (polyHeight P : ℝ) ^ (-padicCExp τ' n) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact le_trans (mul_le_mul_of_nonneg_right (padicCConstRat_le τ' hτ' p hn) hH_nonneg)
      (hmeas n hn P hP0 hPdeg)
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
  refine ⟨⟨?_, ?_⟩, hw_bounds, hmeasRat⟩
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

/-! ## Part 5: Joint Turing Computability in the Prime `p` and Uniform Theorem 1.3 -/

private def padicValNatU (p d : ℕ) : ℕ :=
  if p ≤ 1 then 0
  else if d = 0 then 0
  else Nat.rec 0 (fun j ih => if d % p ^ (j + 1) = 0 then j + 1 else ih) d

private lemma primrec_padicValNatU : Primrec₂ padicValNatU := by
  have hstep : Primrec₂ (fun (x : ℕ × ℕ) (j : ℕ × ℕ) =>
      if x.2 % x.1 ^ (j.1 + 1) = 0 then j.1 + 1 else j.2) :=
    Primrec.ite
      (Primrec.eq.comp
        (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.fst)
          (primrec_nat_pow.comp (Primrec.fst.comp Primrec.fst)
            (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))))
        (Primrec.const 0))
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.ite (Primrec.nat_le.comp Primrec.fst (Primrec.const 1)) (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 0)
      (Primrec.nat_rec' Primrec.snd (Primrec.const 0) hstep))

private lemma padicValNatU_eq {p : ℕ} (hp : p.Prime) (d : ℕ) :
    padicValNatU p d = padicValNat p d := by
  have hp1 : ¬ p ≤ 1 := by have := hp.two_le; omega
  unfold padicValNatU
  rw [if_neg hp1]
  by_cases hd : d = 0
  · subst hd; simp
  · rw [if_neg hd]
    haveI : Fact p.Prime := ⟨hp⟩
    have hspec : ∀ k : ℕ,
        Nat.rec 0 (fun j ih => if d % p ^ (j + 1) = 0 then j + 1 else ih) k =
          min k (padicValNat p d) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        change (if d % p ^ (k + 1) = 0 then k + 1 else
          Nat.rec 0 (fun j ih => if d % p ^ (j + 1) = 0 then j + 1 else ih) k) =
          min (k + 1) (padicValNat p d)
        by_cases hdvd : d % p ^ (k + 1) = 0
        · rw [if_pos hdvd]
          have hle : k + 1 ≤ padicValNat p d :=
            (padicValNat_dvd_iff_le hd).mp (Nat.dvd_of_mod_eq_zero hdvd)
          omega
        · rw [if_neg hdvd, ih]
          have hlt : padicValNat p d < k + 1 := by
            by_contra h
            push Not at h
            exact hdvd (Nat.mod_eq_zero_of_dvd ((padicValNat_dvd_iff_le hd).mpr h))
          omega
    rw [hspec d]
    have hle : padicValNat p d ≤ d := by
      have hdvd : p ^ padicValNat p d ∣ d := pow_padicValNat_dvd
      have hpow_le : p ^ padicValNat p d ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hdvd
      have hlt : padicValNat p d < p ^ padicValNat p d :=
        lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le _)
      omega
    omega

private lemma computable_decide_prime : Computable (fun p : ℕ => decide p.Prime) := by
  let hasDiv : ℕ → ℕ := fun p => (Finset.Ico 2 p).sup (fun d => if p % d = 0 then 1 else 0)
  have hhasDiv : Computable hasDiv :=
    computable_sup_Ico
      (computable_ite
        (computable_eq ((Primrec.nat_mod.to_comp).comp Computable.fst Computable.snd) (Computable.const 0))
        (Computable.const 1) (Computable.const 0))
      (Computable.const 2) Computable.id
  have hcheck : Computable (fun p : ℕ => if 2 ≤ p then decide (hasDiv p = 0) else false) :=
    computable_ite
      (computable_nat_le (Computable.const 2) Computable.id)
      (computable_eq hhasDiv (Computable.const 0))
      (Computable.const false)
  refine hcheck.of_eq fun p => ?_
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, Nat.prime_def_lt]
  by_cases hp2 : 2 ≤ p
  · rw [if_pos hp2, decide_eq_true_eq]
    constructor
    · intro hsup
      refine ⟨hp2, fun m hm hdvd => ?_⟩
      by_contra hm1
      have hm2 : 2 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hdvd; omega
        · omega
      have hle : (if p % m = 0 then 1 else 0) ≤ hasDiv p :=
        Finset.le_sup (f := fun d => if p % d = 0 then 1 else 0) (Finset.mem_Ico.mpr ⟨hm2, hm⟩)
      rw [if_pos (Nat.mod_eq_zero_of_dvd hdvd)] at hle
      omega
    · rintro ⟨_, hmin⟩
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd => by
        rw [Finset.mem_Ico] at hd
        split_ifs with hmod
        · have := hmin d hd.2 (Nat.dvd_of_mod_eq_zero hmod)
          omega
        · exact Nat.zero_le 0)
  · rw [if_neg hp2]
    simp [hp2]

private def padeBpNatU (p m d : ℕ) : ℕ :=
  72 * (64 * d ^ 3 * 256 ^ d) ^ m * p ^ (2 * (1 + padicValNatU p d))

private lemma padeBpNatU_eq {p : ℕ} (hp : p.Prime) (m d : ℕ) :
    padeBpNatU p m d = padeBpNat p m d := by
  unfold padeBpNatU padeBpNat
  rw [padicValNatU_eq hp d]

private lemma computable_padeBpNatU :
    Computable (fun x : ℕ × ℕ × ℕ => padeBpNatU x.1 x.2.1 x.2.2) := by
  unfold padeBpNatU
  have hp : Computable (fun x : ℕ × ℕ × ℕ => x.1) := Computable.fst
  have hm : Computable (fun x : ℕ × ℕ × ℕ => x.2.1) := Computable.fst.comp Computable.snd
  have hd : Computable (fun x : ℕ × ℕ × ℕ => x.2.2) := Computable.snd.comp Computable.snd
  have hd3 : Computable (fun x : ℕ × ℕ × ℕ => x.2.2 ^ 3) :=
    (primrec_nat_pow.to_comp).comp hd (Computable.const 3)
  have h256 : Computable (fun x : ℕ × ℕ × ℕ => 256 ^ x.2.2) :=
    (primrec_nat_pow.to_comp).comp (Computable.const 256) hd
  have hbase : Computable (fun x : ℕ × ℕ × ℕ => 64 * x.2.2 ^ 3 * 256 ^ x.2.2) :=
    (Primrec.nat_mul.to_comp).comp
      ((Primrec.nat_mul.to_comp).comp (Computable.const 64) hd3) h256
  have hpow1 : Computable (fun x : ℕ × ℕ × ℕ => (64 * x.2.2 ^ 3 * 256 ^ x.2.2) ^ x.2.1) :=
    (primrec_nat_pow.to_comp).comp hbase hm
  have hval : Computable (fun x : ℕ × ℕ × ℕ => padicValNatU x.1 x.2.2) :=
    (primrec_padicValNatU.to_comp).comp hp hd
  have hpow2 : Computable (fun x : ℕ × ℕ × ℕ => x.1 ^ (2 * (1 + padicValNatU x.1 x.2.2))) :=
    (primrec_nat_pow.to_comp).comp hp
      ((Primrec.nat_mul.to_comp).comp (Computable.const 2)
        ((Primrec.nat_add.to_comp).comp (Computable.const 1) hval))
  exact (Primrec.nat_mul.to_comp).comp
    ((Primrec.nat_mul.to_comp).comp (Computable.const 72) hpow1) hpow2

private def padicVU (p d : ℕ) : ℕ :=
  max 1 (Nat.clog p (padeBpNatU p (d - 1) d ^ (2 * d ^ 2)))

private lemma padicVU_eq {p : ℕ} (hp : p.Prime) (d : ℕ) :
    padicVU p d = padicV p d := by
  unfold padicVU padicV
  rw [padeBpNatU_eq hp (d - 1) d]

private lemma computable_padicVU : Computable₂ padicVU := by
  unfold padicVU
  have hBpArg : Computable (fun x : ℕ × ℕ => (x.1, x.2 - 1, x.2)) :=
    Computable.fst.pair
      (((Primrec.nat_sub.to_comp).comp Computable.snd (Computable.const 1)).pair Computable.snd)
  have hBp : Computable (fun x : ℕ × ℕ => padeBpNatU x.1 (x.2 - 1) x.2) :=
    (computable_padeBpNatU.comp hBpArg).of_eq fun _ => rfl
  have hexp : Computable (fun x : ℕ × ℕ => 2 * x.2 ^ 2) :=
    (Primrec.nat_mul.to_comp).comp (Computable.const 2)
      ((primrec_nat_pow.to_comp).comp Computable.snd (Computable.const 2))
  have hpow : Computable (fun x : ℕ × ℕ => padeBpNatU x.1 (x.2 - 1) x.2 ^ (2 * x.2 ^ 2)) :=
    (primrec_nat_pow.to_comp).comp hBp hexp
  exact (primrec_nat_max.to_comp).comp (Computable.const 1)
    ((primrec_nat_clog.to_comp).comp Computable.fst hpow)

private lemma computable_auxPrime : Computable auxPrime := by
  unfold auxPrime
  exact computable_ite (computable_eq Computable.id (Computable.const 2))
    (Computable.const 3) (Computable.const 2)

private def padicKU (p d : ℕ) : ℕ :=
  let lst : List ℕ := if p = 2 then [1, 2, 3, 4, 5, 6, 7, 8] else [1, 2, 3]
  (lst.find? (fun k => (1 + k * p ^ padicVU p d) % (auxPrime p) ^ 2 == auxPrime p)).getD 1

private lemma padicKU_eq {p : ℕ} (hp : p.Prime) (d : ℕ) :
    padicKU p d = padicK p d := by
  unfold padicKU padicK
  rw [padicVU_eq hp d]
  have h9 : (List.range 9).tail = [1, 2, 3, 4, 5, 6, 7, 8] := by decide
  have h4 : (List.range 4).tail = [1, 2, 3] := by decide
  by_cases h2 : p = 2
  · subst h2
    simp [auxPrime, h9]
  · simp [auxPrime, h2, h4]

private lemma computable_padicKU : Computable₂ padicKU := by
  unfold padicKU
  have haux : Computable (fun x : (ℕ × ℕ) × ℕ => auxPrime x.1.1) :=
    computable_auxPrime.comp (Computable.fst.comp Computable.fst)
  have haux2 : Computable (fun x : (ℕ × ℕ) × ℕ => (auxPrime x.1.1) ^ 2) :=
    (primrec_nat_pow.to_comp).comp haux (Computable.const 2)
  have hpow : Computable (fun x : (ℕ × ℕ) × ℕ => x.1.1 ^ padicVU x.1.1 x.1.2) :=
    (primrec_nat_pow.to_comp).comp
      (Computable.fst.comp Computable.fst)
      (computable_padicVU.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst))
  have hval : Computable (fun x : (ℕ × ℕ) × ℕ =>
      (1 + x.2 * x.1.1 ^ padicVU x.1.1 x.1.2) % (auxPrime x.1.1) ^ 2) :=
    (Primrec.nat_mod.to_comp).comp
      ((Primrec.nat_add.to_comp).comp (Computable.const 1)
        ((Primrec.nat_mul.to_comp).comp Computable.snd hpow))
      haux2
  have hpred : Computable (fun x : (ℕ × ℕ) × ℕ =>
      (1 + x.2 * x.1.1 ^ padicVU x.1.1 x.1.2) % (auxPrime x.1.1) ^ 2 == auxPrime x.1.1) := by
    refine (computable_eq hval haux).of_eq fun x => ?_
    by_cases h : (1 + x.2 * x.1.1 ^ padicVU x.1.1 x.1.2) % (auxPrime x.1.1) ^ 2 = auxPrime x.1.1 <;>
      simp [h]
  have hfind : ∀ (l : List ℕ), Computable (fun x : ℕ × ℕ =>
      l.find? (fun k => (1 + k * x.1 ^ padicVU x.1 x.2) % (auxPrime x.1) ^ 2 == auxPrime x.1)) := by
    intro l
    induction l with
    | nil => exact Computable.const none
    | cons a t ih =>
      have harg : Computable (fun x : ℕ × ℕ => (x, a)) :=
        Computable.id.pair (Computable.const a)
      have ha : Computable (fun x : ℕ × ℕ =>
          (1 + a * x.1 ^ padicVU x.1 x.2) % (auxPrime x.1) ^ 2 == auxPrime x.1) :=
        (hpred.comp harg).of_eq fun _ => rfl
      refine (Computable.cond ha (Computable.const (some a)) ih).of_eq fun x => ?_
      simp only [List.find?_cons]
      cases ((1 + a * x.1 ^ padicVU x.1 x.2) % (auxPrime x.1) ^ 2 == auxPrime x.1) <;> rfl
  have hboth := computable_ite (computable_eq Computable.fst (Computable.const 2))
    (hfind [1, 2, 3, 4, 5, 6, 7, 8]) (hfind [1, 2, 3])
  refine ((Primrec.option_getD.to_comp).comp hboth (Computable.const 1)).of_eq fun x => ?_
  by_cases h2 : x.1 = 2 <;> simp [h2]

private def padicUU (p d : ℕ) : ℕ :=
  1 + padicKU p d * p ^ padicVU p d

private lemma padicUU_eq {p : ℕ} (hp : p.Prime) (d : ℕ) :
    padicUU p d = padicU p d := by
  unfold padicUU padicU
  rw [padicKU_eq hp d, padicVU_eq hp d]

private lemma computable_padicUU : Computable₂ padicUU := by
  unfold padicUU
  exact (Primrec.nat_add.to_comp).comp (Computable.const 1)
    ((Primrec.nat_mul.to_comp).comp computable_padicKU
      ((primrec_nat_pow.to_comp).comp Computable.fst computable_padicVU))

private def c2PadicInvNatU (p n d : ℕ) : ℕ :=
  (n + 1).factorial * (2 * (n + 1).factorial * p ^ padicVU p d) ^ (n + 1) * 2 ^ ((n + 1) * (n + 2))

private lemma c2PadicInvNatU_eq {p : ℕ} (hp : p.Prime) (n d : ℕ) :
    c2PadicInvNatU p n d = c2PadicInvNat p n d := by
  unfold c2PadicInvNatU c2PadicInvNat
  rw [padicVU_eq hp d]

private lemma computable_c2PadicInvNatU :
    Computable (fun x : ℕ × ℕ × ℕ => c2PadicInvNatU x.1 x.2.1 x.2.2) := by
  unfold c2PadicInvNatU
  have hp : Computable (fun x : ℕ × ℕ × ℕ => x.1) := Computable.fst
  have hn : Computable (fun x : ℕ × ℕ × ℕ => x.2.1) := Computable.fst.comp Computable.snd
  have hd : Computable (fun x : ℕ × ℕ × ℕ => x.2.2) := Computable.snd.comp Computable.snd
  have hn1 : Computable (fun x : ℕ × ℕ × ℕ => x.2.1 + 1) :=
    (Primrec.nat_add.to_comp).comp hn (Computable.const 1)
  have hfac : Computable (fun x : ℕ × ℕ × ℕ => (x.2.1 + 1).factorial) :=
    (primrec_nat_factorial.to_comp).comp hn1
  have hpv : Computable (fun x : ℕ × ℕ × ℕ => x.1 ^ padicVU x.1 x.2.2) :=
    (primrec_nat_pow.to_comp).comp hp (computable_padicVU.comp hp hd)
  have hbase : Computable (fun x : ℕ × ℕ × ℕ => 2 * (x.2.1 + 1).factorial * x.1 ^ padicVU x.1 x.2.2) :=
    (Primrec.nat_mul.to_comp).comp
      ((Primrec.nat_mul.to_comp).comp (Computable.const 2) hfac) hpv
  have hpow1 := (primrec_nat_pow.to_comp).comp hbase hn1
  have hpow2 : Computable (fun x : ℕ × ℕ × ℕ => 2 ^ ((x.2.1 + 1) * (x.2.1 + 2))) :=
    (primrec_nat_pow.to_comp).comp (Computable.const 2)
      ((Primrec.nat_mul.to_comp).comp hn1
        ((Primrec.nat_add.to_comp).comp hn (Computable.const 2)))
  exact (Primrec.nat_mul.to_comp).comp ((Primrec.nat_mul.to_comp).comp hfac hpow1) hpow2

def c2PadicInvSqU (p n d : ℕ) : ℕ :=
  c1PadicInvSq p n (padicVU p d) * 2 ^ ((n + 1) * (2 * n + 3))

lemma c2PadicInvSqU_eq {p : ℕ} (hp : p.Prime) (n d : ℕ) :
    c2PadicInvSqU p n d = c2PadicInvSq p n d := by
  unfold c2PadicInvSqU c2PadicInvSq
  rw [padicVU_eq hp d]

lemma computable_c2PadicInvSqU :
    Computable (fun x : ℕ × ℕ × ℕ => c2PadicInvSqU x.1 x.2.1 x.2.2) := by
  unfold c2PadicInvSqU c1PadicInvSq
  have hp : Computable (fun x : ℕ × ℕ × ℕ => x.1) := Computable.fst
  have hn : Computable (fun x : ℕ × ℕ × ℕ => x.2.1) := Computable.fst.comp Computable.snd
  have hd : Computable (fun x : ℕ × ℕ × ℕ => x.2.2) := Computable.snd.comp Computable.snd
  have hn1 : Computable (fun x : ℕ × ℕ × ℕ => x.2.1 + 1) :=
    (Primrec.succ.to_comp).comp hn
  have hfac : Computable (fun x : ℕ × ℕ × ℕ => (x.2.1 + 1).factorial) :=
    (primrec_nat_factorial.to_comp).comp hn1
  have hv : Computable (fun x : ℕ × ℕ × ℕ => padicVU x.1 x.2.2) :=
    computable_padicVU.comp hp hd
  have hpv : Computable (fun x : ℕ × ℕ × ℕ => x.1 ^ padicVU x.1 x.2.2) :=
    (primrec_nat_pow.to_comp).comp hp hv
  have h2n1 : Computable (fun x : ℕ × ℕ × ℕ => 2 * x.2.1 + 1) :=
    (Primrec.succ.to_comp).comp ((Primrec.nat_mul.to_comp).comp (Computable.const 2) hn)
  have h2n3 : Computable (fun x : ℕ × ℕ × ℕ => 2 * x.2.1 + 3) :=
    (Primrec.nat_add.to_comp).comp ((Primrec.nat_mul.to_comp).comp (Computable.const 2) hn)
      (Computable.const 3)
  have hc1 := (Primrec.nat_mul.to_comp).comp
    ((primrec_nat_pow.to_comp).comp hfac (Computable.const 2))
    ((primrec_nat_pow.to_comp).comp
      ((Primrec.nat_mul.to_comp).comp ((Primrec.nat_mul.to_comp).comp (Computable.const 2) hfac) hpv)
      h2n1)
  have h2 := (primrec_nat_pow.to_comp).comp (Computable.const 2)
    ((Primrec.nat_mul.to_comp).comp hn1 h2n3)
  exact (Primrec.nat_mul.to_comp).comp hc1 h2

private lemma padicTTermU_exists {t2 : ℕ} (ht2 : 1 ≤ t2) (p D n : ℕ) :
    ∃ K : ℕ, (4 * c2PadicInvSqU p n D) ^ (D + 2) ≤ K ^ t2 :=
  ⟨(4 * c2PadicInvSqU p n D) ^ (D + 2), Nat.le_self_pow (by omega) _⟩

def padicTTermU (t2 p D n : ℕ) : ℕ :=
  if ht2 : 1 ≤ t2 then Nat.find (padicTTermU_exists ht2 p D n) else 2

lemma padicTTermU_eq (t2 : ℕ) {p : ℕ} (hp : p.Prime) (D n : ℕ) :
    padicTTermU t2 p D n = padicTTerm t2 p D n := by
  unfold padicTTermU padicTTerm
  by_cases h : 1 ≤ t2
  · simp only [h, ↓reduceDIte]
    exact Nat.find_congr' fun {K} => by rw [c2PadicInvSqU_eq hp n D]
  · simp [h]

lemma computable_padicTTermU :
    Computable (fun x : (ℕ × ℕ × ℕ) × ℕ => padicTTermU x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  let In := (ℕ × ℕ × ℕ) × ℕ
  let P : In → ℕ → Prop := fun x K =>
    (4 * c2PadicInvSqU x.1.2.1 x.2 x.1.2.2) ^ (x.1.2.2 + 2) ≤ K ^ (max 1 x.1.1)
  have hex : ∀ x, ∃ K, P x K := fun x => padicTTermU_exists (le_max_left 1 x.1.1) x.1.2.1 x.1.2.2 x.2
  have hP : Computable₂ (fun x K => decide (P x K)) := by
    have ht2 : Computable (fun a : In × ℕ => max 1 a.1.1.1) :=
      (primrec_nat_max.to_comp).comp (Computable.const 1)
        (Computable.fst.comp (Computable.fst.comp Computable.fst))
    have hp : Computable (fun a : In × ℕ => a.1.1.2.1) :=
      Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
    have hD : Computable (fun a : In × ℕ => a.1.1.2.2) :=
      Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
    have hn : Computable (fun a : In × ℕ => a.1.2) :=
      Computable.snd.comp Computable.fst
    have hc2 : Computable (fun a : In × ℕ => c2PadicInvSqU a.1.1.2.1 a.1.2 a.1.1.2.2) :=
      (computable_c2PadicInvSqU.comp (hp.pair (hn.pair hD))).of_eq fun _ => rfl
    have hlhs := (primrec_nat_pow.to_comp).comp
      ((Primrec.nat_mul.to_comp).comp (Computable.const 4) hc2)
      ((Primrec.nat_add.to_comp).comp hD (Computable.const 2))
    have hrhs := (primrec_nat_pow.to_comp).comp Computable.snd ht2
    exact computable_nat_le hlhs hrhs
  have hfind := computable_nat_find hP hex
  have hcond : Computable (fun x : In => decide (1 ≤ x.1.1)) :=
    computable_nat_le (Computable.const 1) (Computable.fst.comp Computable.fst)
  refine (computable_ite hcond hfind (Computable.const 2)).of_eq fun x => ?_
  unfold padicTTermU
  by_cases h : 1 ≤ x.1.1
  · simp only [h, ↓reduceIte, ↓reduceDIte]
    exact Nat.find_congr' fun {K} => by simp [P, Nat.max_eq_right h]
  · simp [h]

def padicTU3 (t2 p D : ℕ) : ℕ :=
  max 2 ((Finset.Ico 1 D).sup (padicTTermU t2 p D))

lemma computable_padicTU3 :
    Computable (fun x : ℕ × ℕ × ℕ => padicTU3 x.1 x.2.1 x.2.2) := by
  unfold padicTU3
  exact (primrec_nat_max.to_comp).comp (Computable.const 2)
    (computable_sup_Ico computable_padicTTermU (Computable.const 1)
      (Computable.snd.comp Computable.snd))

private def padicTU (τ : ℕ → ℕ) (p D : ℕ) : ℕ :=
  padicTU3 (τ 2) p D

private lemma padicTU_eq (τ : ℕ → ℕ) {p : ℕ} (hp : p.Prime) (D : ℕ) :
    padicTU τ p D = padicT τ p D := by
  unfold padicTU padicTU3 padicT
  congr 1
  exact Finset.sup_congr rfl fun n _ => padicTTermU_eq (τ 2) hp D n

private lemma computable_padicTU (τ : ℕ → ℕ) : Computable₂ (padicTU τ) := by
  have harg : Computable (fun x : ℕ × ℕ => (τ 2, x.1, x.2)) :=
    (Computable.const (τ 2)).pair Computable.id
  exact (computable_padicTU3.comp harg).of_eq fun _ => rfl

private lemma padicE1U_exists {p : ℕ} (hp : 2 ≤ p) :
    ∃ e : ℕ, 1 ≤ e ∧ 4 * c2PadicInvSqU p 1 2 ≤ p ^ (16 * e) := by
  refine ⟨4 * c2PadicInvSqU p 1 2 + 1, by omega, ?_⟩
  set N := 4 * c2PadicInvSqU p 1 2
  have h1 : N < 2 ^ (N + 1) := lt_trans (by omega) Nat.lt_two_pow_self
  have h2 : 2 ^ (N + 1) ≤ p ^ (N + 1) := Nat.pow_le_pow_left hp _
  have h3 : p ^ (N + 1) ≤ p ^ (16 * (N + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

def padicE1U (p : ℕ) : ℕ :=
  if hp : 2 ≤ p then Nat.find (padicE1U_exists hp) else 1

lemma padicE1U_eq {p : ℕ} (hp : p.Prime) : padicE1U p = padicE1 p := by
  unfold padicE1U padicE1
  rw [dif_pos hp.two_le, dif_pos hp.two_le]
  exact Nat.find_congr' fun {e} => by rw [c2PadicInvSqU_eq hp 1 2]

lemma computable_padicE1U : Computable padicE1U := by
  let P : ℕ → ℕ → Prop := fun p e =>
    1 ≤ e ∧ 4 * c2PadicInvSqU (max 2 p) 1 2 ≤ (max 2 p) ^ (16 * e)
  have hex : ∀ p, ∃ e, P p e := fun p => padicE1U_exists (le_max_left 2 p)
  have hP : Computable₂ (fun p e => decide (P p e)) := by
    have hp : Computable (fun a : ℕ × ℕ => max 2 a.1) :=
      (primrec_nat_max.to_comp).comp (Computable.const 2) Computable.fst
    have hc2 : Computable (fun a : ℕ × ℕ => c2PadicInvSqU (max 2 a.1) 1 2) :=
      (computable_c2PadicInvSqU.comp (hp.pair (Computable.const (1, 2)))).of_eq fun _ => rfl
    have hc1 : Computable (fun a : ℕ × ℕ => decide (1 ≤ a.2)) :=
      computable_nat_le (Computable.const 1) Computable.snd
    have hc2le := computable_nat_le
      ((Primrec.nat_mul.to_comp).comp (Computable.const 4) hc2)
      ((primrec_nat_pow.to_comp).comp hp
        ((Primrec.nat_mul.to_comp).comp (Computable.const 16) Computable.snd))
    exact (Primrec.and.to_comp.comp hc1 hc2le).of_eq fun a => by simp [P]
  have hfind := computable_nat_find hP hex
  refine (computable_ite (computable_nat_le (Computable.const 2) Computable.id)
    hfind (Computable.const 1)).of_eq fun p => ?_
  unfold padicE1U
  by_cases h : 2 ≤ p
  · simp only [id, h, ↓reduceIte, ↓reduceDIte]
    exact Nat.find_congr' fun {e} => by simp [P, Nat.max_eq_right h]
  · simp [id, h]

private def padicEpochTupleInitU (p : ℕ) : EpochTuple :=
  let q1 := p ^ padicE1U p
  (2, 2, q1, q1 ^ 2, q1, 2 * padicUU p 2 * (2 * q1) ^ 2)

private def padicEpochTupleStepU (τ : ℕ → ℕ) (p : ℕ) (t : EpochTuple) : EpochTuple :=
  let D := t.1
  let d := t.2.1
  let HLow := t.2.2.2.1
  let HHigh := t.2.2.2.2.2
  let nextPair : ℕ × ℕ :=
    if d < D then (D, d + 1)
    else if HLow < padicTU τ p (D + 1) then (D, 2)
    else (D + 1, 2)
  let D' := nextPair.1
  let d' := nextPair.2
  let qL' := p ^ 3 * HLow ^ (τ d)
  let qH' := p ^ 4 * HHigh ^ (τ d)
  (D', d', qL', qL' ^ d', qH', 2 * padicUU p d' * (2 * qH') ^ d')

private def padicEpochTupleU (τ : ℕ → ℕ) (p k : ℕ) : EpochTuple :=
  Nat.rec (padicEpochTupleInitU p) (fun _ ih => padicEpochTupleStepU τ p ih) k

private lemma padicEpochTupleU_eq (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    padicEpochTupleU τ p k = padicEpochTuple τ p k := by
  have hp : p.Prime := Fact.out
  induction k with
  | zero =>
    simp [padicEpochTupleU, padicEpochTupleInitU, padicEpochTuple, padicEpoch,
      padicEpochInit, padicE1U_eq hp, padicUU_eq hp]
  | succ k ih =>
    change padicEpochTupleStepU τ p (padicEpochTupleU τ p k) =
      padicEpochTupleStep τ p (padicEpochTuple τ p k)
    rw [ih]
    unfold padicEpochTupleStepU padicEpochTupleStep
    dsimp only
    rw [padicTU_eq τ hp]
    simp only [padicUU_eq hp]

private lemma computable_padicEpochTupleInitU : Computable padicEpochTupleInitU := by
  unfold padicEpochTupleInitU
  have hq1 : Computable (fun p : ℕ => p ^ padicE1U p) :=
    (primrec_nat_pow.to_comp).comp Computable.id computable_padicE1U
  have hq1sq : Computable (fun p : ℕ => (p ^ padicE1U p) ^ 2) :=
    (primrec_nat_pow.to_comp).comp hq1 (Computable.const 2)
  have hu2 : Computable (fun p : ℕ => padicUU p 2) :=
    computable_padicUU.comp Computable.id (Computable.const 2)
  have hHH : Computable (fun p : ℕ => 2 * padicUU p 2 * (2 * p ^ padicE1U p) ^ 2) :=
    (Primrec.nat_mul.to_comp).comp
      ((Primrec.nat_mul.to_comp).comp (Computable.const 2) hu2)
      ((primrec_nat_pow.to_comp).comp
        ((Primrec.nat_mul.to_comp).comp (Computable.const 2) hq1) (Computable.const 2))
  exact (Computable.const 2).pair
    ((Computable.const 2).pair (hq1.pair (hq1sq.pair (hq1.pair hHH))))

private lemma computable_padicEpochTupleStepU {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable₂ (padicEpochTupleStepU τ) := by
  let Inp := ℕ × EpochTuple
  have hp : Computable (fun x : Inp => x.1) := Computable.fst
  have hD : Computable (fun x : Inp => x.2.1) := Computable.fst.comp Computable.snd
  have hd : Computable (fun x : Inp => x.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hHL : Computable (fun x : Inp => x.2.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hHH : Computable (fun x : Inp => x.2.2.2.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
  let nextPair : Inp → ℕ × ℕ := fun x =>
    if x.2.2.1 < x.2.1 then (x.2.1, x.2.2.1 + 1)
    else if x.2.2.2.2.1 < padicTU τ x.1 (x.2.1 + 1) then (x.2.1, 2)
    else (x.2.1 + 1, 2)
  have hnext : Computable nextPair :=
    computable_ite (computable_nat_lt hd hD)
      (hD.pair ((Primrec.nat_add.to_comp).comp hd (Computable.const 1)))
      (computable_ite
        (computable_nat_lt hHL
          ((computable_padicTU τ).comp hp ((Primrec.nat_add.to_comp).comp hD (Computable.const 1))))
        (hD.pair (Computable.const 2))
        (((Primrec.nat_add.to_comp).comp hD (Computable.const 1)).pair (Computable.const 2)))
  have hD' : Computable (fun x : Inp => (nextPair x).1) := Computable.fst.comp hnext
  have hd' : Computable (fun x : Inp => (nextPair x).2) := Computable.snd.comp hnext
  have hτd : Computable (fun x : Inp => τ x.2.2.1) := hτc.comp hd
  have hp3 : Computable (fun x : Inp => x.1 ^ 3) :=
    (primrec_nat_pow.to_comp).comp hp (Computable.const 3)
  have hp4 : Computable (fun x : Inp => x.1 ^ 4) :=
    (primrec_nat_pow.to_comp).comp hp (Computable.const 4)
  have hqL' := (Primrec.nat_mul.to_comp).comp hp3 ((primrec_nat_pow.to_comp).comp hHL hτd)
  have hqH' := (Primrec.nat_mul.to_comp).comp hp4 ((primrec_nat_pow.to_comp).comp hHH hτd)
  have hHL' := (primrec_nat_pow.to_comp).comp hqL' hd'
  have hHH' := (Primrec.nat_mul.to_comp).comp
    ((Primrec.nat_mul.to_comp).comp (Computable.const 2) (computable_padicUU.comp hp hd'))
    ((primrec_nat_pow.to_comp).comp
      ((Primrec.nat_mul.to_comp).comp (Computable.const 2) hqH') hd')
  exact (hD'.pair (hd'.pair (hqL'.pair (hHL'.pair (hqH'.pair hHH'))))).of_eq fun _ => rfl

private lemma computable_padicEpochTupleU {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable₂ (padicEpochTupleU τ) := by
  have hinit : Computable (fun x : ℕ × ℕ => padicEpochTupleInitU x.1) :=
    computable_padicEpochTupleInitU.comp Computable.fst
  have hstep : Computable₂ (fun (x : ℕ × ℕ) (y : ℕ × EpochTuple) =>
      padicEpochTupleStepU τ x.1 y.2) :=
    (computable_padicEpochTupleStepU hτc).comp
      (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec Computable.snd hinit hstep).of_eq fun _ => rfl

private def padicDegU (τ : ℕ → ℕ) (p k : ℕ) : ℕ :=
  (padicEpochTupleU τ p k).2.1

private def padicQHighU (τ : ℕ → ℕ) (p k : ℕ) : ℕ :=
  (padicEpochTupleU τ p k).2.2.2.2.1

private lemma padicDegU_eq (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    padicDegU τ p k = padicDeg τ p k := by
  unfold padicDegU
  rw [padicEpochTupleU_eq τ p k]
  rfl

private lemma padicQHighU_eq (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    padicQHighU τ p k = padicQHigh τ p k := by
  unfold padicQHighU
  rw [padicEpochTupleU_eq τ p k]
  rfl

private def padicK0UPred (τ : ℕ → ℕ) (pn : ℕ × ℕ) (k : ℕ) : Prop :=
  if pn.1.Prime then if 1 ≤ pn.2 then padicDegU τ pn.1 k = pn.2 + 1 else k = 0 else k = 0

private instance instDecidablePadicK0UPred (τ : ℕ → ℕ) (pn : ℕ × ℕ) :
    DecidablePred (padicK0UPred τ pn) := by
  intro k
  unfold padicK0UPred
  infer_instance

private lemma padicK0U_exists (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (pn : ℕ × ℕ) :
    ∃ k, padicK0UPred τ pn k := by
  rcases pn with ⟨p, n⟩
  by_cases hp : p.Prime
  · haveI : Fact p.Prime := ⟨hp⟩
    by_cases hn : 1 ≤ n
    · rcases padicDeg_frequently_eq τ hτ p (by omega : 2 ≤ n + 1) 0 with ⟨k, _, hdk⟩
      exact ⟨k, by simp [padicK0UPred, hp, hn, padicDegU_eq τ p k, hdk]⟩
    · exact ⟨0, by simp [padicK0UPred, hp, hn]⟩
  · exact ⟨0, by simp [padicK0UPred, hp]⟩

private def padicK0U (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (p n : ℕ) : ℕ :=
  Nat.find (padicK0U_exists τ hτ (p, n))

private lemma padicK0U_eq (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    padicK0U τ hτ p n = padicK0 τ hτ p n hn := by
  have hp : p.Prime := Fact.out
  unfold padicK0U padicK0
  apply le_antisymm
  · refine Nat.find_min' (padicK0U_exists τ hτ (p, n)) ?_
    have hspec := Nat.find_spec (padicDeg_frequently_eq τ hτ p (by omega : 2 ≤ n + 1) 0)
    simpa [padicK0UPred, hp, hn, padicDegU_eq τ p] using hspec.2
  · refine Nat.find_min' (padicDeg_frequently_eq τ hτ p (by omega : 2 ≤ n + 1) 0) ?_
    have hspec := Nat.find_spec (padicK0U_exists τ hτ (p, n))
    simp only [padicK0UPred, hp, ↓reduceIte, hn, padicDegU_eq τ p] at hspec
    exact ⟨Nat.zero_le _, hspec⟩

private lemma computable_padicK0U {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (hτc : Computable τ) : Computable₂ (padicK0U τ hτ) := by
  have hdeg : Computable₂ (padicDegU τ) :=
    (Computable.fst.comp Computable.snd).comp (computable_padicEpochTupleU hτc)
  have hP_dec : Computable₂ (fun (pn : ℕ × ℕ) (k : ℕ) => decide (padicK0UPred τ pn k)) := by
    have h := computable_ite
      (computable_decide_prime.comp (Computable.fst.comp Computable.fst))
      (computable_ite
        (computable_nat_le (Computable.const 1) (Computable.snd.comp Computable.fst))
        (computable_eq
          (hdeg.comp (Computable.fst.comp Computable.fst) Computable.snd)
          ((Primrec.nat_add.to_comp).comp (Computable.snd.comp Computable.fst) (Computable.const 1)))
        (computable_eq Computable.snd (Computable.const 0)))
      (computable_eq Computable.snd (Computable.const 0))
    refine h.of_eq fun x => ?_
    rcases x with ⟨⟨p, n⟩, k⟩
    by_cases hp : p.Prime <;> by_cases hn : 1 ≤ n <;> simp [padicK0UPred, hp, hn]
  exact computable_nat_find hP_dec (padicK0U_exists τ hτ)

private lemma computable_padicBinomApprox_uniform :
    Computable (fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
      padicBinomApprox x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  let Args := ℕ × ℕ × ℕ × ℕ × ℕ
  let numF : Args → ℕ → ℤ := fun x j =>
    let p := x.1; let d := x.2.1; let k := x.2.2.1; let v := x.2.2.2.1
    if d = 0 then
      (∏ i ∈ Finset.range j, -(i : ℤ)) * ((k * p ^ v : ℕ) : ℤ) ^ j
    else
      (∏ i ∈ Finset.range j, (1 - (i : ℤ) * (d : ℤ))) * ((k * p ^ v : ℕ) : ℤ) ^ j
  let denF : Args → ℕ → ℕ := fun x j =>
    let d := x.2.1
    if d = 0 then j.factorial else d ^ j * j.factorial
  have hp : Computable (fun a : Args × ℕ => a.1.1) := Computable.fst.comp Computable.fst
  have hd : Computable (fun a : Args × ℕ => a.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hk : Computable (fun a : Args × ℕ => a.1.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hv : Computable (fun a : Args × ℕ => a.1.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  have hMarg : Computable (fun a : Args × ℕ => a.1.2.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  have hj : Computable (fun a : Args × ℕ => a.2) := Computable.snd
  have hprod0 : Computable (fun a : Args × ℕ => ∏ i ∈ Finset.range a.2, -(i : ℤ)) :=
    computable_prod_range_int
      ((primrec_int_neg.to_comp).comp ((primrec_int_ofNat.to_comp).comp Computable.snd)) hj
  have hprod1 : Computable (fun a : Args × ℕ => ∏ i ∈ Finset.range a.2, (1 - (i : ℤ) * (a.1.2.1 : ℤ))) :=
    computable_prod_range_int
      ((primrec_int_sub.to_comp).comp (Computable.const (1 : ℤ))
        ((primrec_int_mul.to_comp).comp
          ((primrec_int_ofNat.to_comp).comp Computable.snd)
          ((primrec_int_ofNat.to_comp).comp (hd.comp Computable.fst)))) hj
  have hkpv : Computable (fun a : Args × ℕ => ((a.1.2.2.1 * a.1.1 ^ a.1.2.2.2.1 : ℕ) : ℤ) ^ a.2) :=
    (primrec_int_pow.to_comp).comp
      ((primrec_int_ofNat.to_comp).comp
        ((Primrec.nat_mul.to_comp).comp hk ((primrec_nat_pow.to_comp).comp hp hv))) hj
  have hnumF : Computable₂ numF :=
    computable_ite (computable_eq hd (Computable.const 0))
      ((primrec_int_mul.to_comp).comp hprod0 hkpv)
      ((primrec_int_mul.to_comp).comp hprod1 hkpv)
  have hdenF : Computable₂ denF :=
    computable_ite (computable_eq hd (Computable.const 0))
      ((primrec_nat_factorial.to_comp).comp hj)
      ((Primrec.nat_mul.to_comp).comp
        ((primrec_nat_pow.to_comp).comp hd hj)
        ((primrec_nat_factorial.to_comp).comp hj))
  have hqRat : ComputableRat (fun a : Args × ℕ => (numF a.1 a.2 : ℚ) / (denF a.1 a.2 : ℚ)) :=
    computableRat_int_div_nat hnumF hdenF
  have hterm : Computable₂ (fun x : Args => fun j : ℕ =>
      let q : ℚ := ratBinom ((1 : ℚ) / (x.2.1 : ℚ)) j * ((x.2.2.1 : ℚ) * (x.1 : ℚ) ^ x.2.2.2.1) ^ j
      q.num * Nat.gcdA q.den (x.1 ^ (x.2.2.2.2 + 1))) := by
    have hM1 : Computable (fun a : Args × ℕ => a.1.1 ^ (a.1.2.2.2.2 + 1)) :=
      (primrec_nat_pow.to_comp).comp hp ((Primrec.nat_add.to_comp).comp hMarg (Computable.const 1))
    have hcomp := (primrec_int_mul.to_comp).comp hqRat.1
      ((primrec_nat_gcdA.to_comp).comp hqRat.2 hM1)
    refine hcomp.of_eq fun a => ?_
    rcases a with ⟨⟨p, d, k, v, M⟩, j⟩
    have hqeq := (ratBinom_one_div_mul_eq p d k v j).symm
    dsimp only [numF, denF]
    rw [hqeq]
  have hM : Computable (fun x : Args => x.2.2.2.2 + 1) :=
    (Primrec.nat_add.to_comp).comp
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (Computable.const 1)
  exact computable_sum_range_int hterm hM

private def padicTreeTupleInitU (p : ℕ) : TreeTuple :=
  let e0 := padicE1U p
  let q0 := p ^ e0
  (e0, 0, polyHeight (padicTranslatePolyComp 2 (padicUU p 2) q0 0))

private def treeStepE1U (τ : ℕ → ℕ) (x : (ℕ × List Bool) × (ℕ × TreeTuple)) : ℕ :=
  let p := x.1.1
  Nat.clog p (p ^ 3 * x.2.2.2.2 ^ (τ (padicDegU τ p x.2.1)))

private def treeStepA1U (τ : ℕ → ℕ) (x : (ℕ × List Bool) × (ℕ × TreeTuple)) : ℤ :=
  let p := x.1.1
  let dk := padicDegU τ p x.2.1
  let e1 := treeStepE1U τ x
  let b : ℤ := if x.1.2.getD x.2.1 false then 1 else 0
  let approx := padicBinomApprox p dk (padicKU p dk) (padicVU p dk) e1
  let raw : ℤ := x.2.2.2.1 + ((p ^ x.2.2.1 : ℕ) : ℤ) * approx + (1 + b) * ((p ^ (e1 - 2) : ℕ) : ℤ)
  raw % ((p ^ e1 : ℕ) : ℤ)

private def treeStepH1U (τ : ℕ → ℕ) (x : (ℕ × List Bool) × (ℕ × TreeTuple)) : ℕ :=
  let p := x.1.1
  let dk1 := padicDegU τ p (x.2.1 + 1)
  polyHeight (padicTranslatePolyComp dk1 (padicUU p dk1) (p ^ treeStepE1U τ x) (treeStepA1U τ x))

private def padicTreeTupleStepU (τ : ℕ → ℕ) (pb : ℕ × List Bool) (pks : ℕ × TreeTuple) :
    TreeTuple :=
  (treeStepE1U τ (pb, pks), treeStepA1U τ (pb, pks), treeStepH1U τ (pb, pks))

private def padicTreeTupleU (τ : ℕ → ℕ) (p : ℕ) (bits : List Bool) (k : ℕ) : TreeTuple :=
  Nat.rec (padicTreeTupleInitU p) (fun y ih => padicTreeTupleStepU τ (p, bits) (y, ih)) k

private lemma padicTreeTupleU_eq (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (bits : List Bool) (k : ℕ) :
    padicTreeTupleU τ p bits k = padicTreeTuple τ p bits k := by
  have hp : p.Prime := Fact.out
  induction k with
  | zero =>
    simp [padicTreeTupleU, padicTreeTupleInitU, padicTreeTuple, padicTree, padicTreeInit,
      padicE1U_eq hp, padicUU_eq hp]
  | succ k ih =>
    change padicTreeTupleStepU τ (p, bits) (k, padicTreeTupleU τ p bits k) =
      padicTreeTupleStep τ p bits (k, padicTreeTuple τ p bits k)
    rw [ih]
    simp only [padicTreeTupleStepU, treeStepH1U, treeStepA1U, treeStepE1U, padicTreeTupleStep,
      padicDegU_eq τ p, padicKU_eq hp, padicVU_eq hp, padicUU_eq hp]

private lemma computable_padicTreeTupleInitU : Computable padicTreeTupleInitU := by
  unfold padicTreeTupleInitU
  have he0 := computable_padicE1U
  have hq0 : Computable (fun p : ℕ => p ^ padicE1U p) :=
    (primrec_nat_pow.to_comp).comp Computable.id he0
  have hu2 : Computable (fun p : ℕ => padicUU p 2) :=
    computable_padicUU.comp Computable.id (Computable.const 2)
  have harg0 : Computable (fun p : ℕ => (2, padicUU p 2, p ^ padicE1U p, (0 : ℤ))) :=
    (Computable.const 2).pair (hu2.pair (hq0.pair (Computable.const (0 : ℤ))))
  have hH0 : Computable (fun p : ℕ => polyHeight (padicTranslatePolyComp 2 (padicUU p 2) (p ^ padicE1U p) 0)) :=
    (computable_polyHeight_padicTranslatePolyComp.comp harg0).of_eq fun _ => rfl
  exact he0.pair ((Computable.const (0 : ℤ)).pair hH0)

private lemma computable_treeStepE1U {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable (treeStepE1U τ) := by
  unfold treeStepE1U
  let Inp := (ℕ × List Bool) × (ℕ × TreeTuple)
  have hp : Computable (fun x : Inp => x.1.1) := Computable.fst.comp Computable.fst
  have hk : Computable (fun x : Inp => x.2.1) := Computable.fst.comp Computable.snd
  have hsH : Computable (fun x : Inp => x.2.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hdeg : Computable₂ (padicDegU τ) :=
    (Computable.fst.comp Computable.snd).comp (computable_padicEpochTupleU hτc)
  exact (primrec_nat_clog.to_comp).comp hp
    ((Primrec.nat_mul.to_comp).comp
      ((primrec_nat_pow.to_comp).comp hp (Computable.const 3))
      ((primrec_nat_pow.to_comp).comp hsH (hτc.comp (hdeg.comp hp hk))))

private lemma computable_treeStepA1U {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable (treeStepA1U τ) := by
  unfold treeStepA1U
  let Inp := (ℕ × List Bool) × (ℕ × TreeTuple)
  have hp : Computable (fun x : Inp => x.1.1) := Computable.fst.comp Computable.fst
  have hbits : Computable (fun x : Inp => x.1.2) := Computable.snd.comp Computable.fst
  have hk : Computable (fun x : Inp => x.2.1) := Computable.fst.comp Computable.snd
  have hse : Computable (fun x : Inp => x.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hsa : Computable (fun x : Inp => x.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hdeg : Computable₂ (padicDegU τ) :=
    (Computable.fst.comp Computable.snd).comp (computable_padicEpochTupleU hτc)
  have hdk : Computable (fun x : Inp => padicDegU τ x.1.1 x.2.1) := hdeg.comp hp hk
  have he1 : Computable (treeStepE1U τ) := computable_treeStepE1U hτc
  have hq1 : Computable (fun x : Inp => x.1.1 ^ treeStepE1U τ x) :=
    (primrec_nat_pow.to_comp).comp hp he1
  have hbit : Computable (fun x : Inp => x.1.2.getD x.2.1 false) :=
    ((Primrec.option_getD.to_comp).comp
      ((Primrec.list_getElem?.to_comp).comp hbits hk)
      (Computable.const false)).of_eq fun _ => List.getD_eq_getElem?_getD.symm
  have hb : Computable (fun x : Inp => if x.1.2.getD x.2.1 false then (1 : ℤ) else (0 : ℤ)) :=
    (Computable.cond hbit (Computable.const (1 : ℤ)) (Computable.const (0 : ℤ))).of_eq fun x => by
      cases x.1.2.getD x.2.1 false <;> rfl
  have harg : Computable (fun x : Inp =>
      (x.1.1, padicDegU τ x.1.1 x.2.1, padicKU x.1.1 (padicDegU τ x.1.1 x.2.1),
        padicVU x.1.1 (padicDegU τ x.1.1 x.2.1), treeStepE1U τ x)) :=
    hp.pair (hdk.pair ((computable_padicKU.comp hp hdk).pair ((computable_padicVU.comp hp hdk).pair he1)))
  have happrox : Computable (fun x : Inp =>
      padicBinomApprox x.1.1 (padicDegU τ x.1.1 x.2.1) (padicKU x.1.1 (padicDegU τ x.1.1 x.2.1))
        (padicVU x.1.1 (padicDegU τ x.1.1 x.2.1)) (treeStepE1U τ x)) :=
    (computable_padicBinomApprox_uniform.comp harg).of_eq fun _ => rfl
  have hpse : Computable (fun x : Inp => ((x.1.1 ^ x.2.2.1 : ℕ) : ℤ)) :=
    (primrec_int_ofNat.to_comp).comp ((primrec_nat_pow.to_comp).comp hp hse)
  have hpe12 : Computable (fun x : Inp => ((x.1.1 ^ (treeStepE1U τ x - 2) : ℕ) : ℤ)) :=
    (primrec_int_ofNat.to_comp).comp
      ((primrec_nat_pow.to_comp).comp hp ((Primrec.nat_sub.to_comp).comp he1 (Computable.const 2)))
  have hraw := (primrec_int_add.to_comp).comp
    ((primrec_int_add.to_comp).comp hsa ((primrec_int_mul.to_comp).comp hpse happrox))
    ((primrec_int_mul.to_comp).comp
      ((primrec_int_add.to_comp).comp (Computable.const (1 : ℤ)) hb) hpe12)
  exact ((primrec_int_emod_nat.to_comp).comp hraw hq1).of_eq fun _ => rfl

private lemma computable_treeStepH1U {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable (treeStepH1U τ) := by
  unfold treeStepH1U
  let Inp := (ℕ × List Bool) × (ℕ × TreeTuple)
  have hp : Computable (fun x : Inp => x.1.1) := Computable.fst.comp Computable.fst
  have hk : Computable (fun x : Inp => x.2.1) := Computable.fst.comp Computable.snd
  have hdeg : Computable₂ (padicDegU τ) :=
    (Computable.fst.comp Computable.snd).comp (computable_padicEpochTupleU hτc)
  have hdk1 : Computable (fun x : Inp => padicDegU τ x.1.1 (x.2.1 + 1)) :=
    hdeg.comp hp ((Primrec.nat_add.to_comp).comp hk (Computable.const 1))
  have hq1 : Computable (fun x : Inp => x.1.1 ^ treeStepE1U τ x) :=
    (primrec_nat_pow.to_comp).comp hp (computable_treeStepE1U hτc)
  have harg := hdk1.pair ((computable_padicUU.comp hp hdk1).pair (hq1.pair (computable_treeStepA1U hτc)))
  exact (computable_polyHeight_padicTranslatePolyComp.comp harg).of_eq fun _ => rfl

private lemma computable_padicTreeTupleU {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable (fun x : ℕ × List Bool × ℕ => padicTreeTupleU τ x.1 x.2.1 x.2.2) := by
  let Out := ℕ × List Bool × ℕ
  have hstep : Computable₂ (fun (a : Out) (pks : ℕ × TreeTuple) =>
      padicTreeTupleStepU τ (a.1, a.2.1) pks) :=
    ((computable_treeStepE1U hτc).pair
      ((computable_treeStepA1U hτc).pair (computable_treeStepH1U hτc))).comp
      (((Computable.fst.comp Computable.fst).pair
        (Computable.fst.comp (Computable.snd.comp Computable.fst))).pair Computable.snd)
  have hinit : Computable (fun a : Out => padicTreeTupleInitU a.1) :=
    computable_padicTreeTupleInitU.comp Computable.fst
  have hk : Computable (fun a : Out => a.2.2) := Computable.snd.comp Computable.snd
  exact (Computable.nat_rec hk hinit hstep).of_eq fun _ => rfl

private def padicMStarU (τ : ℕ → ℕ) (p n : ℕ) : ℕ :=
  max (p ^ 4) ((Finset.Icc 2 n).sup (fun d => p ^ 4 * (2 * padicUU p d * 2 ^ d) ^ τ d))

private lemma padicMStarU_eq (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicMStarU τ p n = padicMStar τ p n := by
  have hp : p.Prime := Fact.out
  unfold padicMStarU padicMStar
  congr 1
  exact Finset.sup_congr rfl fun d _ => by rw [padicUU_eq hp d]

private lemma computable_padicMStarU {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable₂ (padicMStarU τ) := by
  unfold padicMStarU
  have hinner : Computable₂ (fun (x : ℕ × ℕ) (d : ℕ) =>
      x.1 ^ 4 * (2 * padicUU x.1 d * 2 ^ d) ^ τ d) :=
    (Primrec.nat_mul.to_comp).comp
      ((primrec_nat_pow.to_comp).comp (Computable.fst.comp Computable.fst) (Computable.const 4))
      ((primrec_nat_pow.to_comp).comp
        ((Primrec.nat_mul.to_comp).comp
          ((Primrec.nat_mul.to_comp).comp (Computable.const 2)
            (computable_padicUU.comp (Computable.fst.comp Computable.fst) Computable.snd))
          ((primrec_nat_pow.to_comp).comp (Computable.const 2) Computable.snd))
        (hτc.comp Computable.snd))
  exact (primrec_nat_max.to_comp).comp
    ((primrec_nat_pow.to_comp).comp Computable.fst (Computable.const 4))
    (computable_sup_Icc hinner (Computable.const 2) Computable.snd)

private def padicK1U (τ : ℕ → ℕ) (p n : ℕ) : ℕ :=
  (p ^ 4) ^ padicExpE τ n * padicMStarU τ p n ^ (n * padicExpE τ n)

private lemma padicK1U_eq (τ : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicK1U τ p n = padicK1 τ p n := by
  unfold padicK1U padicK1
  rw [padicMStarU_eq τ p n]

private lemma computable_padicK1U {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable₂ (padicK1U τ) := by
  unfold padicK1U
  have hE : Computable (fun x : ℕ × ℕ => padicExpE τ x.2) :=
    (computable_padicExpE hτc).comp Computable.snd
  exact (Primrec.nat_mul.to_comp).comp
    ((primrec_nat_pow.to_comp).comp
      ((primrec_nat_pow.to_comp).comp Computable.fst (Computable.const 4)) hE)
    ((primrec_nat_pow.to_comp).comp (computable_padicMStarU hτc)
      ((Primrec.nat_mul.to_comp).comp Computable.snd hE))

/-- Prime-indexed rational transcendence-measure constant `c_n^{(p)} ∈ ℚ` extended by `1` on
non-primes for joint computability in `(p, n)`. -/
def padicCConstRatUniform (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) (p n : ℕ) : ℚ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    padicCConstRat τ hτ p n
  else 1

/-- Prime-indexed finite-prefix modulus `L_p(M) = M`. -/
def padicModulusUniform (_p M : ℕ) : ℕ := M

/-- Prime-indexed finite-prefix integer approximant `b(p, bits, M) ∈ ℤ` extended by `0` on
non-primes for joint computability in `(p, bits, M)`. -/
def padicAPrefixUniform (τ : ℕ → ℕ) (p : ℕ) (bits : List Bool) (M : ℕ) : ℤ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    padicAPrefix τ p bits M
  else 0

theorem computableRat_padicCConstRatUniform {τ : ℕ → ℕ} (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d)
    (hτc : Computable τ) : ComputableRat₂ (padicCConstRatUniform τ hτ) := by
  let D : ℕ × ℕ → ℕ := fun x =>
    if x.1.Prime then
      if 1 ≤ x.2 then
        c2PadicInvNatU x.1 x.2 (x.2 + 1) *
          (max (padicQHighU τ x.1 (padicK0U τ hτ x.1 x.2)) (padicK1U τ x.1 x.2)) ^ (x.2 * (x.2 + 2))
      else 1
    else 1
  have hqH : Computable₂ (padicQHighU τ) :=
    (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))).comp
      (computable_padicEpochTupleU hτc)
  have hD : Computable D := by
    refine computable_ite (computable_decide_prime.comp Computable.fst)
      (computable_ite (computable_nat_le (Computable.const 1) Computable.snd) ?_ (Computable.const 1))
      (Computable.const 1)
    have hc2arg : Computable (fun x : ℕ × ℕ => (x.1, x.2, x.2 + 1)) :=
      Computable.fst.pair
        (Computable.snd.pair ((Primrec.nat_add.to_comp).comp Computable.snd (Computable.const 1)))
    have hc2 : Computable (fun x : ℕ × ℕ => c2PadicInvNatU x.1 x.2 (x.2 + 1)) :=
      (computable_c2PadicInvNatU.comp hc2arg).of_eq fun _ => rfl
    have hqHv : Computable (fun x : ℕ × ℕ => padicQHighU τ x.1 (padicK0U τ hτ x.1 x.2)) :=
      hqH.comp Computable.fst (computable_padicK0U hτ hτc)
    have hK1v : Computable (fun x : ℕ × ℕ => padicK1U τ x.1 x.2) := computable_padicK1U hτc
    have hmax := (primrec_nat_max.to_comp).comp hqHv hK1v
    have hexp : Computable (fun x : ℕ × ℕ => x.2 * (x.2 + 2)) :=
      (Primrec.nat_mul.to_comp).comp Computable.snd
        ((Primrec.nat_add.to_comp).comp Computable.snd (Computable.const 2))
    exact (Primrec.nat_mul.to_comp).comp hc2 ((primrec_nat_pow.to_comp).comp hmax hexp)
  have heq : ∀ x : ℕ × ℕ, padicCConstRatUniform τ hτ x.1 x.2 = ((1 : ℤ) : ℚ) / (D x : ℚ) := by
    rintro ⟨p, n⟩
    unfold padicCConstRatUniform
    by_cases hp : p.Prime
    · haveI : Fact p.Prime := ⟨hp⟩
      rw [dif_pos hp]
      unfold padicCConstRat
      by_cases hn : 1 ≤ n
      · rw [dif_pos hn]
        simp [D, hp, hn, c2PadicInvNatU_eq hp, padicK0U_eq τ hτ p hn,
          padicQHighU_eq τ p, padicK1U_eq τ p]
      · rw [dif_neg hn]
        simp [D, hp, hn]
    · rw [dif_neg hp]
      simp [D, hp]
  have hrat := computableRat_int_div_nat (Computable.const (1 : ℤ)) hD
  exact ⟨hrat.1.of_eq fun x => congrArg Rat.num (heq x).symm,
    hrat.2.of_eq fun x => congrArg Rat.den (heq x).symm⟩

theorem computable_padicModulusUniform : Computable₂ padicModulusUniform :=
  Computable.snd

theorem computable_padicAPrefixUniform {τ : ℕ → ℕ} (hτc : Computable τ) :
    Computable (fun x : ℕ × List Bool × ℕ => padicAPrefixUniform τ x.1 x.2.1 x.2.2) := by
  have h := computable_ite (computable_decide_prime.comp Computable.fst)
    ((Computable.fst.comp Computable.snd).comp (computable_padicTreeTupleU hτc))
    (Computable.const (0 : ℤ))
  refine h.of_eq fun x => ?_
  rcases x with ⟨p, bits, M⟩
  unfold padicAPrefixUniform
  by_cases hp : p.Prime
  · haveI : Fact p.Prime := ⟨hp⟩
    rw [if_pos hp, dif_pos hp]
    rw [padicTreeTupleU_eq τ p bits M]
    rfl
  · rw [if_neg hp, dif_neg hp]

/-- Uniform-in-`p` strengthened Theorem 1.3 with joint Turing computability in `(p, ...)` and the
explicit prime-independent closed-form rational exponent (6.19), matching the second conjunct of
`comparator/Challenge.lean`. -/
theorem theorem_1_3_computable_uniform (τ : ℕ → ℕ) (hτ : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ d) :
    let τtilde : ℕ → ℕ := fun d => (Finset.Icc 2 d).sup τ
    let E : ℕ → ℕ := fun n => ∏ d ∈ Finset.Icc 2 n, (d * τtilde d)
    ∃ (cp : ℕ → ℕ → ℚ) (Cp : ℕ → ℚ) (Lp : ℕ → ℕ → ℕ) (b : ℕ → List Bool → ℕ → ℤ),
      (∀ p : ℕ, p.Prime → ∀ n ≥ 1, (0 : ℚ) < cp p n) ∧
      (∀ n ≥ 1, (0 : ℚ) < Cp n ∧
        Cp n = 2 * (n : ℚ) * ((n : ℚ) + 3 / 2) ^ 2 * (E n : ℚ) + (n : ℚ) + 5 / 2) ∧
      (Computable τ →
        ComputableRat₂ cp ∧ ComputableRat Cp ∧ Computable₂ Lp ∧
        Computable (fun x : ℕ × List Bool × ℕ => b x.1 x.2.1 x.2.2)) ∧
      (∀ (p : ℕ) [Fact p.Prime],
        ∃ (Φp : (ℕ → Bool) → ℤ_[p]),
          Continuous Φp ∧ Function.Injective Φp ∧
          (∀ ε M, 1 ≤ M →
            ‖((Φp ε : ℤ_[p]) : ℚ_[p]) -
              (b p (List.ofFn (fun i : Fin (Lp p M) => ε i)) M : ℚ_[p])‖ < (p : ℝ)⁻¹ ^ M) ∧
          (∀ ε,
            IsPadicTNumber p ((Φp ε : ℤ_[p]) : ℚ_[p]) ∧
            (∀ d ≥ 2, ((τ d - 1 : ℕ) : EReal) ≤ padicKoksmaWStar p ((Φp ε : ℤ_[p]) : ℚ_[p]) d ∧
                      padicKoksmaWStar p ((Φp ε : ℤ_[p]) : ℚ_[p]) d ≤ padicMahlerW p ((Φp ε : ℤ_[p]) : ℚ_[p]) d) ∧
            (∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
              (cp p n : ℝ) * (polyHeight P : ℝ) ^ (-(Cp n : ℝ)) ≤
                ‖Polynomial.aeval ((Φp ε : ℤ_[p]) : ℚ_[p]) P‖))) := by
  let τ' := padicTauTilde τ
  have hτ' : ∀ d ≥ 2, 4 * d ^ 2 ≤ τ' d := fun d hd => padicTauTilde_ge_four_sq τ hτ hd
  have hτ'_mono : ∀ d₁ d₂, 2 ≤ d₁ → d₁ ≤ d₂ → τ' d₁ ≤ τ' d₂ := fun _ _ _ h => padicTauTilde_mono τ h
  refine ⟨padicCConstRatUniform τ' hτ', padicCExpRat τ',
    padicModulusUniform, padicAPrefixUniform τ', ?_, ?_, ?_, ?_⟩
  · intro p hp n hn
    haveI : Fact p.Prime := ⟨hp⟩
    simp only [padicCConstRatUniform, hp, ↓reduceDIte]
    exact padicCConstRat_pos τ' hτ' p hn
  · intro n hn
    exact ⟨padicCExpRat_pos τ' hτ' hn, rfl⟩
  · intro hτc
    have hτ'c : Computable τ' := computable_padicTauTilde hτc
    exact ⟨computableRat_padicCConstRatUniform hτ' hτ'c,
      computableRat_padicCExpRat hτ'c,
      computable_padicModulusUniform,
      computable_padicAPrefixUniform hτ'c⟩
  · intro p _
    have hp : p.Prime := Fact.out
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    refine ⟨padicPhi τ' hτ' p,
      padicPhi_continuous τ' hτ' p,
      padicPhi_injective τ' hτ' p,
      fun ε M hM => by
        have hb : padicAPrefixUniform τ' p
            (List.ofFn (fun i : Fin (padicModulusUniform p M) => ε i)) M = padicA τ' p ε M := by
          unfold padicAPrefixUniform padicModulusUniform
          rw [dif_pos hp]
          exact padicAPrefix_eq τ' p ε M
        rw [hb]
        exact lemma_6_2_iv_approx τ' hτ' p ε M hM,
      ?_⟩
    intro ε
    have hmeas : ∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
        padicCConst τ' hτ' p n * (polyHeight P : ℝ) ^ (-padicCExp τ' n) ≤
          ‖Polynomial.aeval ((padicPhi τ' hτ' p ε : ℤ_[p]) : ℚ_[p]) P‖ :=
      fun n hn P hP0 hPdeg => proposition_6_5 τ' hτ' hτ'_mono p ε hn P hP0 hPdeg
    have hmeasRat : ∀ n ≥ 1, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ n →
        (padicCConstRatUniform τ' hτ' p n : ℝ) * (polyHeight P : ℝ) ^ (-(padicCExpRat τ' n : ℝ)) ≤
          ‖Polynomial.aeval ((padicPhi τ' hτ' p ε : ℤ_[p]) : ℚ_[p]) P‖ := by
      intro n hn P hP0 hPdeg
      have hc : padicCConstRatUniform τ' hτ' p n = padicCConstRat τ' hτ' p n := by
        unfold padicCConstRatUniform; rw [dif_pos hp]
      rw [hc, padicCExpRat_eq]
      have hH_nonneg : (0 : ℝ) ≤ (polyHeight P : ℝ) ^ (-padicCExp τ' n) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      exact le_trans (mul_le_mul_of_nonneg_right (padicCConstRat_le τ' hτ' p hn) hH_nonneg)
        (hmeas n hn P hP0 hPdeg)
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
    refine ⟨⟨?_, ?_⟩, hw_bounds, hmeasRat⟩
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


/-! ### Reusable Computability Aliases for Uniform-in-`τ` Export -/

def padicU_VU := padicVU
def padicU_KU := padicKU
def padicU_UU := padicUU
lemma padicU_VU_eq {p : ℕ} (hp : p.Prime) (d : ℕ) : padicU_VU p d = padicV p d := padicVU_eq hp d
lemma padicU_KU_eq {p : ℕ} (hp : p.Prime) (d : ℕ) : padicU_KU p d = padicK p d := padicKU_eq hp d
lemma padicU_UU_eq {p : ℕ} (hp : p.Prime) (d : ℕ) : padicU_UU p d = padicU p d := padicUU_eq hp d
lemma padicU_computable_VU : Computable₂ padicU_VU := computable_padicVU
lemma padicU_computable_KU : Computable₂ padicU_KU := computable_padicKU
lemma padicU_computable_UU : Computable₂ padicU_UU := computable_padicUU
lemma padicU_computable_decide_prime : Computable (fun p : ℕ => decide p.Prime) :=
  computable_decide_prime
lemma padicU_computable_binomApprox :
    Computable (fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
      padicBinomApprox x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := computable_padicBinomApprox_uniform
lemma padicU_computable_polyHeight :
    Computable (fun x : ℕ × ℕ × ℕ × ℤ => polyHeight (padicTranslatePolyComp x.1 x.2.1 x.2.2.1 x.2.2.2)) :=
  computable_polyHeight_padicTranslatePolyComp
lemma padicU_primrec_nat_pow : Primrec₂ (fun a b : ℕ => a ^ b) := primrec_nat_pow
lemma padicU_primrec_nat_max : Primrec₂ (max : ℕ → ℕ → ℕ) := primrec_nat_max
lemma padicU_primrec_nat_clog : Primrec₂ Nat.clog := primrec_nat_clog
lemma padicU_primrec_int_ofNat : Primrec (fun n : ℕ => (n : ℤ)) := primrec_int_ofNat
lemma padicU_primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := primrec_int_add
lemma padicU_primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := primrec_int_mul
lemma padicU_primrec_int_emod_nat : Primrec₂ (fun (z : ℤ) (m : ℕ) => z % (m : ℤ)) := primrec_int_emod_nat
lemma padicU_computable_ite {α σ : Type*} [Primcodable α] [Primcodable σ]
    {c : α → Prop} [DecidablePred c] {f g : α → σ}
    (hc : Computable (fun a => decide (c a))) (hf : Computable f) (hg : Computable g) :
    Computable (fun a => if c a then f a else g a) := computable_ite hc hf hg
lemma padicU_computable_nat_le {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a => decide (f a ≤ g a)) := computable_nat_le hf hg
lemma padicU_computable_nat_lt {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun a => decide (f a < g a)) := computable_nat_lt hf hg
lemma padicU_computable_eq {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => decide (f a = g a)) := computable_eq hf hg
lemma padicU_computable_sup_Icc {α : Type*} [Primcodable α]
    {f : α → ℕ → ℕ} {lo hi : α → ℕ}
    (hf : Computable₂ f) (hlo : Computable lo) (hhi : Computable hi) :
    Computable (fun a => (Finset.Icc (lo a) (hi a)).sup (f a)) := computable_sup_Icc hf hlo hhi
lemma padicU_computable_prod_Icc {α : Type*} [Primcodable α]
    {f : α → ℕ → ℕ} {lo hi : α → ℕ}
    (hf : Computable₂ f) (hlo : Computable lo) (hhi : Computable hi) :
    Computable (fun a => ∏ i ∈ Finset.Icc (lo a) (hi a), f a i) := computable_prod_Icc hf hlo hhi
lemma padicU_computable_nat_find {α : Type*} [Primcodable α]
    {p : α → ℕ → Prop} [∀ a, DecidablePred (p a)]
    (hp : Computable₂ (fun a n => decide (p a n)))
    (hex : ∀ a, ∃ n, p a n) :
    Computable (fun a => Nat.find (hex a)) := computable_nat_find hp hex
lemma padicU_computableRat_int_div_nat {α : Type*} [Primcodable α]
    {num : α → ℤ} {den : α → ℕ}
    (hnum : Computable num) (hden : Computable den) :
    ComputableRat (fun a => (num a : ℚ) / (den a : ℚ)) := computableRat_int_div_nat hnum hden

end EffectiveMahlerTNumbers
