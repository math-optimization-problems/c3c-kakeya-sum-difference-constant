module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Rat.Cast.Order
public import C3c.MultinomialTypicality

@[expose] public section

namespace C3c

def S_nat : ℕ := 497323236409786642155382248146820840100456150797347717440463976893159497012533375533056

def S_int : ℤ := (S_nat : ℤ)

abbrev S_real : ℝ := (S_int : ℝ)

lemma S_nat_pos : 0 < S_nat := by decide

lemma S_int_pos : (0 : ℤ) < S_int := by decide

lemma S_real_pos : (0 : ℝ) < S_real := by
  unfold S_real S_int S_nat; norm_num

def floorDivNat (a : ℤ) (b : ℕ) : ℤ :=
  match a with
  | Int.ofNat m => Int.ofNat (m / b)
  | Int.negSucc m => Int.negSucc (m / b)

def ceilDivNat (a : ℤ) (b : ℕ) : ℤ :=
  floorDivNat (a + ((b - 1 : ℕ) : ℤ)) b

lemma floorDivNat_mul_le (a : ℤ) {b : ℕ} (hb : 0 < b) :
    floorDivNat a b * (b : ℤ) ≤ a := by
  cases a with
  | ofNat m =>
      simp only [floorDivNat, Int.ofNat_eq_natCast]
      have h : m / b * b ≤ m := Nat.div_mul_le_self m b
      exact_mod_cast h
  | negSucc m =>
      simp only [floorDivNat, Int.negSucc_eq]
      have hdiv := Nat.div_add_mod m b
      have hmod : m % b < b := Nat.mod_lt m hb
      set q : ℕ := m / b
      have h1 : m + 1 ≤ (q + 1) * b := by nlinarith
      have h2 : ((m + 1 : ℕ) : ℤ) ≤ (((q + 1) * b : ℕ) : ℤ) := by exact_mod_cast h1
      push_cast at h2
      linarith

lemma floorDivNat_le (a : ℤ) {b : ℕ} (hb : 0 < b) :
    (floorDivNat a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbr : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hbr]
  have hmul : floorDivNat a b * (b : ℤ) ≤ a := floorDivNat_mul_le a hb
  exact_mod_cast hmul

lemma le_ceilDivNat_mul (a : ℤ) {b : ℕ} (hb : 0 < b) :
    a ≤ ceilDivNat a b * (b : ℤ) := by
  unfold ceilDivNat
  generalize hx : a + ((b - 1 : ℕ) : ℤ) = x
  have hx_lt : x < (floorDivNat x b + 1) * (b : ℤ) := by
    cases x with
    | ofNat m =>
        simp only [floorDivNat, Int.ofNat_eq_natCast]
        have hdiv := Nat.div_add_mod m b
        have hmod : m % b < b := Nat.mod_lt m hb
        have h1 : m < (m / b + 1) * b := by nlinarith
        exact_mod_cast h1
    | negSucc m =>
        simp only [floorDivNat, Int.negSucc_eq]
        set q : ℕ := m / b
        have h : q * b ≤ m := Nat.div_mul_le_self m b
        have h1 : ((q * b : ℕ) : ℤ) ≤ (m : ℤ) := by exact_mod_cast h
        push_cast at h1
        linarith
  have hb1 : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
  rw [hb1] at hx
  linarith

lemma le_ceilDivNat (a : ℤ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDivNat a b : ℝ) := by
  have hbr : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hbr]
  have hmul : a ≤ ceilDivNat a b * (b : ℤ) := le_ceilDivNat_mul a hb
  exact_mod_cast hmul

def hornerStep (k : ℕ) (n lo hi : ℤ) : ℤ × ℤ :=
  let den : ℕ := k * S_nat
  if 0 ≤ n then
    (S_int + floorDivNat (lo * n) den, S_int + ceilDivNat (hi * n) den)
  else
    (S_int + floorDivNat (hi * n) den, S_int + ceilDivNat (lo * n) den)

def expHornerPosLo : ℕ → ℤ → ℤ → ℤ
  | 0, _, lo => lo
  | k + 1, n, lo => expHornerPosLo k n (S_int + floorDivNat (lo * n) ((k + 1) * S_nat))

def expHornerPosHi : ℕ → ℤ → ℤ → ℤ
  | 0, _, hi => hi
  | k + 1, n, hi => expHornerPosHi k n (S_int + ceilDivNat (hi * n) ((k + 1) * S_nat))

def expHornerNeg : ℕ → ℤ → ℤ → ℤ → ℤ × ℤ
  | 0, _, lo, hi => (lo, hi)
  | k + 1, n, lo, hi =>
      expHornerNeg k n
        (S_int + floorDivNat (hi * n) ((k + 1) * S_nat))
        (S_int + ceilDivNat (lo * n) ((k + 1) * S_nat))

def expInterval (n : ℤ) : ℤ × ℤ :=
  if 0 ≤ n then
    (expHornerPosLo 53 n S_int - 1, expHornerPosHi 53 n S_int + 1)
  else
    let p := expHornerNeg 53 n S_int S_int
    (p.1 - 1, p.2 + 1)

noncomputable def realHorner : ℕ → ℝ → ℝ → ℝ
  | 0, _, v => v
  | k + 1, x, v => realHorner k x (1 + x / ((k + 1 : ℕ) : ℝ) * v)

lemma realHorner_eq_taylor (x : ℝ) :
    ∀ (k : ℕ) (v : ℝ),
      realHorner k x v =
        (∑ j ∈ Finset.range k, x ^ j / (j.factorial : ℝ)) +
          x ^ k / (k.factorial : ℝ) * v
  | 0, v => by simp [realHorner]
  | k + 1, v => by
      simp only [realHorner]
      rw [realHorner_eq_taylor x k (1 + x / ((k + 1 : ℕ) : ℝ) * v)]
      rw [Finset.sum_range_succ, add_assoc]
      congr 1
      have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; rfl
      rw [pow_succ, hfac]
      ring

lemma hornerPosLo_step {k : ℕ} (hk : 0 < k) {n : ℤ} (hn : 0 ≤ n) (lo : ℤ) {v : ℝ}
    (hlo : (lo : ℝ) / S_real ≤ v) :
    ((S_int + floorDivNat (lo * n) (k * S_nat) : ℤ) : ℝ) / S_real ≤
      1 + ((n : ℝ) / S_real) / (k : ℝ) * v := by
  have hS : (0 : ℝ) < S_real := S_real_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hden_pos : 0 < k * S_nat := Nat.mul_pos hk S_nat_pos
  have hnr : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcoeff : 0 ≤ ((n : ℝ) / S_real) / (k : ℝ) := by positivity
  have hprod := mul_le_mul_of_nonneg_left hlo hcoeff
  have hfl := floorDivNat_le (lo * n) hden_pos
  have hden_r : ((k * S_nat : ℕ) : ℝ) = (k : ℝ) * S_real := by
    unfold S_real S_int; push_cast; rfl
  rw [hden_r] at hfl
  push_cast
  rw [add_div, div_self hS.ne']
  have h1 : (floorDivNat (lo * n) (k * S_nat) : ℝ) / S_real ≤
      ((n : ℝ) / S_real) / (k : ℝ) * ((lo : ℝ) / S_real) := by
    have : (((lo * n : ℤ) : ℝ) / ((k : ℝ) * S_real)) / S_real =
        ((n : ℝ) / S_real) / (k : ℝ) * ((lo : ℝ) / S_real) := by push_cast; ring
    rw [← this]
    exact div_le_div_of_nonneg_right hfl hS.le
  linarith

lemma hornerPosHi_step {k : ℕ} (hk : 0 < k) {n : ℤ} (hn : 0 ≤ n) (hi : ℤ) {v : ℝ}
    (hhi : v ≤ (hi : ℝ) / S_real) :
    1 + ((n : ℝ) / S_real) / (k : ℝ) * v ≤
      ((S_int + ceilDivNat (hi * n) (k * S_nat) : ℤ) : ℝ) / S_real := by
  have hS : (0 : ℝ) < S_real := S_real_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hden_pos : 0 < k * S_nat := Nat.mul_pos hk S_nat_pos
  have hnr : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcoeff : 0 ≤ ((n : ℝ) / S_real) / (k : ℝ) := by positivity
  have hprod := mul_le_mul_of_nonneg_left hhi hcoeff
  have hce := le_ceilDivNat (hi * n) hden_pos
  have hden_r : ((k * S_nat : ℕ) : ℝ) = (k : ℝ) * S_real := by
    unfold S_real S_int; push_cast; rfl
  rw [hden_r] at hce
  push_cast
  rw [add_div, div_self hS.ne']
  have h2 : ((n : ℝ) / S_real) / (k : ℝ) * ((hi : ℝ) / S_real) ≤
      (ceilDivNat (hi * n) (k * S_nat) : ℝ) / S_real := by
    have : (((hi * n : ℤ) : ℝ) / ((k : ℝ) * S_real)) / S_real =
        ((n : ℝ) / S_real) / (k : ℝ) * ((hi : ℝ) / S_real) := by push_cast; ring
    rw [← this]
    exact div_le_div_of_nonneg_right hce hS.le
  linarith

lemma expHornerPosLo_sound {n : ℤ} (hn : 0 ≤ n) :
    ∀ (k : ℕ) (lo : ℤ) (v : ℝ),
      (lo : ℝ) / S_real ≤ v →
      ((expHornerPosLo k n lo : ℤ) : ℝ) / S_real ≤ realHorner k ((n : ℝ) / S_real) v
  | 0, _, _, hlo => hlo
  | k + 1, lo, _, hlo =>
      expHornerPosLo_sound hn k _ _ (hornerPosLo_step (Nat.succ_pos k) hn lo hlo)

lemma expHornerPosHi_sound {n : ℤ} (hn : 0 ≤ n) :
    ∀ (k : ℕ) (hi : ℤ) (v : ℝ),
      v ≤ (hi : ℝ) / S_real →
      realHorner k ((n : ℝ) / S_real) v ≤ ((expHornerPosHi k n hi : ℤ) : ℝ) / S_real
  | 0, _, _, hhi => hhi
  | k + 1, hi, _, hhi =>
      expHornerPosHi_sound hn k _ _ (hornerPosHi_step (Nat.succ_pos k) hn hi hhi)

lemma expHornerNeg_sound {n : ℤ} (hn : n < 0) :
    ∀ (k : ℕ) (lo hi : ℤ) (v : ℝ),
      (lo : ℝ) / S_real ≤ v → v ≤ (hi : ℝ) / S_real →
      (((expHornerNeg k n lo hi).1 : ℝ) / S_real ≤ realHorner k ((n : ℝ) / S_real) v) ∧
      (realHorner k ((n : ℝ) / S_real) v ≤ ((expHornerNeg k n lo hi).2 : ℝ) / S_real)
  | 0, _, _, _, hlo, hhi => ⟨hlo, hhi⟩
  | k + 1, lo, hi, v, hlo, hhi => by
      have hS : (0 : ℝ) < S_real := S_real_pos
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hden_pos : 0 < (k + 1) * S_nat := Nat.mul_pos (Nat.succ_pos k) S_nat_pos
      have hnr : (n : ℝ) ≤ 0 := (Int.cast_lt_zero.mpr hn).le
      have hcoeff : ((n : ℝ) / S_real) / ((k + 1 : ℕ) : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnr hS.le) hk_pos.le
      have hprod_lo := mul_le_mul_of_nonpos_left hhi hcoeff
      have hprod_hi := mul_le_mul_of_nonpos_left hlo hcoeff
      have hfl := floorDivNat_le (hi * n) hden_pos
      have hce := le_ceilDivNat (lo * n) hden_pos
      have hden_r : (((k + 1) * S_nat : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * S_real := by
        rw [Nat.cast_mul]; rfl
      rw [hden_r] at hfl hce
      have hstep_lo : ((S_int + floorDivNat (hi * n) ((k + 1) * S_nat) : ℤ) : ℝ) / S_real ≤
          1 + ((n : ℝ) / S_real) / ((k + 1 : ℕ) : ℝ) * v := by
        rw [Int.cast_add, add_div, div_self hS.ne']
        have h1 : (floorDivNat (hi * n) ((k + 1) * S_nat) : ℝ) / S_real ≤
            ((n : ℝ) / S_real) / ((k + 1 : ℕ) : ℝ) * ((hi : ℝ) / S_real) := by
          have : (((hi * n : ℤ) : ℝ) / (((k + 1 : ℕ) : ℝ) * S_real)) / S_real =
              ((n : ℝ) / S_real) / ((k + 1 : ℕ) : ℝ) * ((hi : ℝ) / S_real) := by
            rw [Int.cast_mul]; ring
          rw [← this]
          exact div_le_div_of_nonneg_right hfl hS.le
        linarith
      have hstep_hi : 1 + ((n : ℝ) / S_real) / ((k + 1 : ℕ) : ℝ) * v ≤
          ((S_int + ceilDivNat (lo * n) ((k + 1) * S_nat) : ℤ) : ℝ) / S_real := by
        rw [Int.cast_add, add_div, div_self hS.ne']
        have h2 : ((n : ℝ) / S_real) / ((k + 1 : ℕ) : ℝ) * ((lo : ℝ) / S_real) ≤
            (ceilDivNat (lo * n) ((k + 1) * S_nat) : ℝ) / S_real := by
          have : (((lo * n : ℤ) : ℝ) / (((k + 1 : ℕ) : ℝ) * S_real)) / S_real =
              ((n : ℝ) / S_real) / ((k + 1 : ℕ) : ℝ) * ((lo : ℝ) / S_real) := by
            rw [Int.cast_mul]; ring
          rw [← this]
          exact div_le_div_of_nonneg_right hce hS.le
        linarith
      exact expHornerNeg_sound hn k _ _ _ hstep_lo hstep_hi

theorem expInterval_sound {n : ℤ} (hn : |n| * 5 ≤ 2 * S_int) :
    (((expInterval n).1 : ℝ) / S_real ≤ Real.exp ((n : ℝ) / S_real)) ∧
    (Real.exp ((n : ℝ) / S_real) ≤ ((expInterval n).2 : ℝ) / S_real) := by
  have hS : (0 : ℝ) < S_real := S_real_pos
  set x : ℝ := (n : ℝ) / S_real
  have hx_abs : |x| ≤ 2 / 5 := by
    rw [abs_div, abs_of_pos hS, div_le_iff₀ hS]
    have hnr : |(n : ℝ)| * 5 ≤ 2 * S_real := by
      rw [← Int.cast_abs]; unfold S_real; exact_mod_cast hn
    linarith
  have hx_le1 : |x| ≤ 1 := hx_abs.trans (by norm_num)
  have hrem := Real.exp_bound hx_le1 (n := 54) (by norm_num)
  have htail_le : |x| ^ 54 * ((54 : ℕ).succ / (((54 : ℕ).factorial : ℝ) * 54)) ≤ 1 / S_real := by
    have hpow : |x| ^ 54 ≤ (2 / 5 : ℝ) ^ 54 :=
      pow_le_pow_left₀ (abs_nonneg x) hx_abs 54
    have hconst : (2 / 5 : ℝ) ^ 54 * ((54 : ℕ).succ / ((Nat.factorial 54 : ℝ) * 54)) ≤ 1 / S_real := by
      have hnat : 2 ^ 54 * (54 + 1) * S_nat ≤ 5 ^ 54 * (Nat.factorial 54 * 54) := by decide
      have hr : ((2 ^ 54 * (54 + 1) * S_nat : ℕ) : ℝ) ≤ ((5 ^ 54 * (Nat.factorial 54 * 54) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      have hden_pos : (0 : ℝ) < (5 : ℝ) ^ 54 * ((Nat.factorial 54 : ℝ) * 54) := by positivity
      have hcast_eq : (2 / 5 : ℝ) ^ 54 * ((54 : ℕ).succ / ((Nat.factorial 54 : ℝ) * 54)) =
          ((2 : ℝ) ^ 54 * ((54 + 1 : ℕ) : ℝ)) / ((5 : ℝ) ^ 54 * ((Nat.factorial 54 : ℝ) * 54)) := by
        rw [div_pow]; push_cast; ring
      rw [hcast_eq, div_le_div_iff₀ hden_pos hS]
      unfold S_real S_int
      push_cast at hr ⊢
      linarith
    exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans hconst
  have herr : |Real.exp x - ∑ m ∈ Finset.range 54, x ^ m / (m.factorial : ℝ)| ≤ 1 / S_real :=
    hrem.trans htail_le
  have hpoly : realHorner 53 x 1 = ∑ m ∈ Finset.range 54, x ^ m / (m.factorial : ℝ) := by
    rw [realHorner_eq_taylor x 53 1, mul_one, ← Finset.sum_range_succ]
  rcases abs_le.mp herr with ⟨hlow, hhigh⟩
  unfold expInterval
  split_ifs with hnn
  · have hlo := expHornerPosLo_sound hnn 53 S_int 1 (by rw [div_self hS.ne'])
    have hhi := expHornerPosHi_sound hnn 53 S_int 1 (by rw [div_self hS.ne'])
    rw [hpoly] at hlo hhi
    constructor
    · push_cast; rw [sub_div]; linarith
    · push_cast; rw [add_div]; linarith
  · have hnn' : n < 0 := lt_of_not_ge hnn
    have hboth := expHornerNeg_sound hnn' 53 S_int S_int 1
      (by rw [div_self hS.ne']) (by rw [div_self hS.ne'])
    rw [hpoly] at hboth
    constructor
    · push_cast; rw [sub_div]; linarith [hboth.1]
    · push_cast; rw [add_div]; linarith [hboth.2]

lemma log_ge_of_expInterval {num den : ℕ} {n : ℤ}
    (hnum : 0 < num) (hden : 0 < den) (hn : |n| * 5 ≤ 2 * S_int)
    (hchk : (expInterval n).2 * (den : ℤ) ≤ (num : ℤ) * S_int) :
    (n : ℝ) / S_real ≤ Real.log ((num : ℝ) / (den : ℝ)) := by
  have hnum_r : (0 : ℝ) < (num : ℝ) := Nat.cast_pos.mpr hnum
  have hden_r : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  rw [Real.le_log_iff_exp_le (div_pos hnum_r hden_r)]
  have hexp := (expInterval_sound hn).2
  have hrat : ((expInterval n).2 : ℝ) / S_real ≤ (num : ℝ) / (den : ℝ) := by
    rw [div_le_div_iff₀ S_real_pos hden_r]
    unfold S_real; exact_mod_cast hchk
  exact hexp.trans hrat

lemma log_le_of_expInterval {num den : ℕ} {n : ℤ}
    (hnum : 0 < num) (hden : 0 < den) (hn : |n| * 5 ≤ 2 * S_int)
    (hchk : (num : ℤ) * S_int ≤ (expInterval n).1 * (den : ℤ)) :
    Real.log ((num : ℝ) / (den : ℝ)) ≤ (n : ℝ) / S_real := by
  have hnum_r : (0 : ℝ) < (num : ℝ) := Nat.cast_pos.mpr hnum
  have hden_r : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  rw [Real.log_le_iff_le_exp (div_pos hnum_r hden_r)]
  have hexp := (expInterval_sound hn).1
  have hrat : (num : ℝ) / (den : ℝ) ≤ ((expInterval n).1 : ℝ) / S_real := by
    rw [div_le_div_iff₀ hden_r S_real_pos]
    unfold S_real; exact_mod_cast hchk
  exact hrat.trans hexp

def ln43_lo : ℤ := 143070979328794415275470289717611185497923712094568429686861285089567141146210256644461
def ln43_hi : ℤ := 143070979328794415275470289717611185497923712094568429686861285089567141146210256644465
def ln98_lo : ℤ := 58576240486801918352589008633276218783095749571848391861961339114385535665964870640449
def ln98_hi : ℤ := 58576240486801918352589008633276218783095749571848391861961339114385535665964870640452

def ln2_lo : ℤ := 2 * ln43_lo + ln98_lo
def ln2_hi : ℤ := 2 * ln43_hi + ln98_hi

lemma log2_decomp : Real.log 2 = 2 * Real.log (4 / 3 : ℝ) + Real.log (9 / 8 : ℝ) := by
  have h2 : (2 : ℝ) = (4 / 3 : ℝ) ^ 2 * (9 / 8 : ℝ) := by norm_num
  conv_lhs => rw [h2]
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num

lemma log2_bounds :
    (ln2_lo : ℝ) / S_real ≤ Real.log 2 ∧ Real.log 2 ≤ (ln2_hi : ℝ) / S_real := by
  have h43_lo : (ln43_lo : ℝ) / S_real ≤ Real.log ((4 : ℕ) / (3 : ℕ) : ℝ) :=
    log_ge_of_expInterval (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have h43_hi : Real.log ((4 : ℕ) / (3 : ℕ) : ℝ) ≤ (ln43_hi : ℝ) / S_real :=
    log_le_of_expInterval (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have h98_lo : (ln98_lo : ℝ) / S_real ≤ Real.log ((9 : ℕ) / (8 : ℕ) : ℝ) :=
    log_ge_of_expInterval (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have h98_hi : Real.log ((9 : ℕ) / (8 : ℕ) : ℝ) ≤ (ln98_hi : ℝ) / S_real :=
    log_le_of_expInterval (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at h43_lo h43_hi h98_lo h98_hi
  rw [log2_decomp]
  unfold ln2_lo ln2_hi
  push_cast
  constructor
  · rw [add_div, mul_div_assoc]; linarith
  · rw [add_div, mul_div_assoc]; linarith

lemma neg_log_ge_of_cert {w D e : ℕ} {n : ℤ}
    (hw : 0 < w) (hD : 0 < D) (hn : |n| * 5 ≤ 2 * S_int)
    (hchk : ((w * 2 ^ e : ℕ) : ℤ) * S_int ≤ (expInterval n).1 * (D : ℤ)) :
    (((e : ℤ) * ln2_lo - n : ℤ) : ℝ) / S_real ≤ -Real.log ((w : ℝ) / (D : ℝ)) := by
  have hwe : 0 < w * 2 ^ e := Nat.mul_pos hw (by positivity)
  have hm_hi : Real.log (((w * 2 ^ e : ℕ) : ℝ) / (D : ℝ)) ≤ (n : ℝ) / S_real :=
    log_le_of_expInterval hwe hD hn hchk
  have hsplit : Real.log (((w * 2 ^ e : ℕ) : ℝ) / (D : ℝ)) =
      Real.log ((w : ℝ) / (D : ℝ)) + (e : ℝ) * Real.log 2 := by
    have heq : ((w * 2 ^ e : ℕ) : ℝ) / (D : ℝ) = ((w : ℝ) / (D : ℝ)) * (2 : ℝ) ^ e := by
      push_cast; ring
    rw [heq, Real.log_mul (div_pos (Nat.cast_pos.mpr hw) (Nat.cast_pos.mpr hD)).ne' (by positivity),
      Real.log_pow]
  rw [hsplit] at hm_hi
  have h2lo := log2_bounds.1
  have he_nonneg : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  have hmul : (e : ℝ) * ((ln2_lo : ℝ) / S_real) ≤ (e : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left h2lo he_nonneg
  push_cast
  rw [sub_div, mul_div_assoc]
  linarith

lemma neg_log_le_of_cert {w D e : ℕ} {n : ℤ}
    (hw : 0 < w) (hD : 0 < D) (hn : |n| * 5 ≤ 2 * S_int)
    (hchk : (expInterval n).2 * (D : ℤ) ≤ ((w * 2 ^ e : ℕ) : ℤ) * S_int) :
    -Real.log ((w : ℝ) / (D : ℝ)) ≤ (((e : ℤ) * ln2_hi - n : ℤ) : ℝ) / S_real := by
  have hwe : 0 < w * 2 ^ e := Nat.mul_pos hw (by positivity)
  have hm_lo : (n : ℝ) / S_real ≤ Real.log (((w * 2 ^ e : ℕ) : ℝ) / (D : ℝ)) :=
    log_ge_of_expInterval hwe hD hn hchk
  have hsplit : Real.log (((w * 2 ^ e : ℕ) : ℝ) / (D : ℝ)) =
      Real.log ((w : ℝ) / (D : ℝ)) + (e : ℝ) * Real.log 2 := by
    have heq : ((w * 2 ^ e : ℕ) : ℝ) / (D : ℝ) = ((w : ℝ) / (D : ℝ)) * (2 : ℝ) ^ e := by
      push_cast; ring
    rw [heq, Real.log_mul (div_pos (Nat.cast_pos.mpr hw) (Nat.cast_pos.mpr hD)).ne' (by positivity),
      Real.log_pow]
  rw [hsplit] at hm_lo
  have h2hi := log2_bounds.2
  have he_nonneg : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  have hmul : (e : ℝ) * Real.log 2 ≤ (e : ℝ) * ((ln2_hi : ℝ) / S_real) :=
    mul_le_mul_of_nonneg_left h2hi he_nonneg
  push_cast
  rw [sub_div, mul_div_assoc]
  linarith

def rowOkLower (D : ℕ) (w e : ℕ) (n : ℤ) : Bool :=
  decide (0 < w) && decide (|n| * 5 ≤ 2 * S_int) &&
    decide (((w * 2 ^ e : ℕ) : ℤ) * S_int ≤ (expInterval n).1 * (D : ℤ))

def rowOkUpper (D : ℕ) (w e : ℕ) (n : ℤ) : Bool :=
  decide (0 < w) && decide (|n| * 5 ≤ 2 * S_int) &&
    decide ((expInterval n).2 * (D : ℤ) ≤ ((w * 2 ^ e : ℕ) : ℤ) * S_int)

def finSumInt {m : ℕ} (f : Fin m → ℤ) : ℤ :=
  ((List.finRange m).map f).sum

lemma finSumInt_eq_sum {m : ℕ} (f : Fin m → ℤ) :
    finSumInt f = ∑ i : Fin m, f i := by
  unfold finSumInt
  rw [Fin.sum_univ_def]

def checkEntropyLower {m : ℕ} (D : ℕ) (w : Fin m → ℕ) (cert : Fin m → ℕ × ℤ) (target : ℤ) : Bool :=
  (List.finRange m).all (fun i => rowOkLower D (w i) (cert i).1 (cert i).2) &&
    decide (target ≤ finSumInt (fun i => (w i : ℤ) * (((cert i).1 : ℤ) * ln2_lo - (cert i).2)))

def checkEntropyUpper {m : ℕ} (D : ℕ) (w : Fin m → ℕ) (cert : Fin m → ℕ × ℤ) (target : ℤ) : Bool :=
  (List.finRange m).all (fun i => rowOkUpper D (w i) (cert i).1 (cert i).2) &&
    decide (finSumInt (fun i => (w i : ℤ) * (((cert i).1 : ℤ) * ln2_hi - (cert i).2)) ≤ target)

theorem entropy_ge_of_check {m : ℕ} {D : ℕ} (hD : 0 < D)
    (w : Fin m → ℕ) (cert : Fin m → ℕ × ℤ) (target : ℤ)
    (hchk : checkEntropyLower D w cert target = true) :
    (target : ℝ) / ((D : ℝ) * S_real) ≤ shannonEntropy (fun i => (w i : ℝ) / (D : ℝ)) := by
  simp only [checkEntropyLower, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hrows, hsum_int⟩
  rw [finSumInt_eq_sum] at hsum_int
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hDS_pos : (0 : ℝ) < (D : ℝ) * S_real := mul_pos hD_pos S_real_pos
  have hterm : ∀ i : Fin m,
      (((w i : ℤ) * (((cert i).1 : ℤ) * ln2_lo - (cert i).2) : ℤ) : ℝ) / ((D : ℝ) * S_real) ≤
        -((w i : ℝ) / (D : ℝ) * Real.log ((w i : ℝ) / (D : ℝ))) := by
    intro i
    have hri := hrows i (List.mem_finRange i)
    simp only [rowOkLower, Bool.and_eq_true, decide_eq_true_eq] at hri
    rcases hri with ⟨⟨hw, hn⟩, hexp⟩
    have hnl := neg_log_ge_of_cert hw hD hn hexp
    have hmul := mul_le_mul_of_nonneg_left hnl (div_nonneg (Nat.cast_nonneg (w i)) hD_pos.le)
    have hlhs : ((w i : ℝ) / (D : ℝ)) * ((((cert i).1 : ℤ) * ln2_lo - (cert i).2 : ℤ) : ℝ) / S_real =
        (((w i : ℤ) * (((cert i).1 : ℤ) * ln2_lo - (cert i).2) : ℤ) : ℝ) / ((D : ℝ) * S_real) := by
      push_cast; ring
    have hrhs : ((w i : ℝ) / (D : ℝ)) * (-Real.log ((w i : ℝ) / (D : ℝ))) =
        -((w i : ℝ) / (D : ℝ) * Real.log ((w i : ℝ) / (D : ℝ))) := by ring
    rw [mul_div_assoc', hlhs, hrhs] at hmul
    exact hmul
  unfold shannonEntropy
  rw [← Finset.sum_neg_distrib]
  calc (target : ℝ) / ((D : ℝ) * S_real)
      ≤ ((∑ i : Fin m, (w i : ℤ) * (((cert i).1 : ℤ) * ln2_lo - (cert i).2) : ℤ) : ℝ) /
          ((D : ℝ) * S_real) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hsum_int) hDS_pos.le
    _ = ∑ i : Fin m,
          (((w i : ℤ) * (((cert i).1 : ℤ) * ln2_lo - (cert i).2) : ℤ) : ℝ) / ((D : ℝ) * S_real) := by
        rw [Int.cast_sum, Finset.sum_div]
    _ ≤ ∑ i : Fin m, -((w i : ℝ) / (D : ℝ) * Real.log ((w i : ℝ) / (D : ℝ))) :=
        Finset.sum_le_sum fun i _ => hterm i

theorem entropy_le_of_check {m : ℕ} {D : ℕ} (hD : 0 < D)
    (w : Fin m → ℕ) (cert : Fin m → ℕ × ℤ) (target : ℤ)
    (hchk : checkEntropyUpper D w cert target = true) :
    shannonEntropy (fun i => (w i : ℝ) / (D : ℝ)) ≤ (target : ℝ) / ((D : ℝ) * S_real) := by
  simp only [checkEntropyUpper, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hrows, hsum_int⟩
  rw [finSumInt_eq_sum] at hsum_int
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hDS_pos : (0 : ℝ) < (D : ℝ) * S_real := mul_pos hD_pos S_real_pos
  have hterm : ∀ i : Fin m,
      -((w i : ℝ) / (D : ℝ) * Real.log ((w i : ℝ) / (D : ℝ))) ≤
        (((w i : ℤ) * (((cert i).1 : ℤ) * ln2_hi - (cert i).2) : ℤ) : ℝ) / ((D : ℝ) * S_real) := by
    intro i
    have hri := hrows i (List.mem_finRange i)
    simp only [rowOkUpper, Bool.and_eq_true, decide_eq_true_eq] at hri
    rcases hri with ⟨⟨hw, hn⟩, hexp⟩
    have hnl := neg_log_le_of_cert hw hD hn hexp
    have hmul := mul_le_mul_of_nonneg_left hnl (div_nonneg (Nat.cast_nonneg (w i)) hD_pos.le)
    have hrhs : ((w i : ℝ) / (D : ℝ)) * ((((cert i).1 : ℤ) * ln2_hi - (cert i).2 : ℤ) : ℝ) / S_real =
        (((w i : ℤ) * (((cert i).1 : ℤ) * ln2_hi - (cert i).2) : ℤ) : ℝ) / ((D : ℝ) * S_real) := by
      push_cast; ring
    have hlhs : ((w i : ℝ) / (D : ℝ)) * (-Real.log ((w i : ℝ) / (D : ℝ))) =
        -((w i : ℝ) / (D : ℝ) * Real.log ((w i : ℝ) / (D : ℝ))) := by ring
    rw [mul_div_assoc', hlhs, hrhs] at hmul
    exact hmul
  unfold shannonEntropy
  rw [← Finset.sum_neg_distrib]
  calc ∑ i : Fin m, -((w i : ℝ) / (D : ℝ) * Real.log ((w i : ℝ) / (D : ℝ)))
      ≤ ∑ i : Fin m,
          (((w i : ℤ) * (((cert i).1 : ℤ) * ln2_hi - (cert i).2) : ℤ) : ℝ) / ((D : ℝ) * S_real) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = ((∑ i : Fin m, (w i : ℤ) * (((cert i).1 : ℤ) * ln2_hi - (cert i).2) : ℤ) : ℝ) /
          ((D : ℝ) * S_real) := by
        rw [Int.cast_sum, Finset.sum_div]
    _ ≤ (target : ℝ) / ((D : ℝ) * S_real) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hsum_int) hDS_pos.le

end C3c
