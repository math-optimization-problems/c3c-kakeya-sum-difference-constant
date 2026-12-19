module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace C3c

def empCount {m N : ℕ} (f : Fin N → Fin m) (i : Fin m) : ℕ :=
  (Finset.univ.filter (fun r : Fin N => f r = i)).card

def TypeClass {m : ℕ} (N : ℕ) (t : Fin m → ℕ) : Finset (Fin N → Fin m) :=
  Finset.univ.filter (fun f : Fin N → Fin m => ∀ i : Fin m, empCount f i = t i)

def ValidTypes (N m : ℕ) : Finset (Fin m → Fin (N + 1)) :=
  Finset.univ.filter (fun s : Fin m → Fin (N + 1) => ∑ i : Fin m, (s i : ℕ) = N)

noncomputable def shannonEntropy {m : ℕ} (p : Fin m → ℝ) : ℝ :=
  - ∑ i : Fin m, p i * Real.log (p i)

lemma empCount_le {m N : ℕ} (f : Fin N → Fin m) (i : Fin m) : empCount f i ≤ N := by
  calc empCount f i ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
    _ = N := Fintype.card_fin N

lemma sum_empCount {m N : ℕ} (f : Fin N → Fin m) : ∑ i : Fin m, empCount f i = N := by
  unfold empCount
  rw [← Finset.card_biUnion]
  · have huniv : (Finset.univ : Finset (Fin m)).biUnion
        (fun i => Finset.univ.filter (fun r : Fin N => f r = i)) = Finset.univ := by
      ext r
      simp
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r hri hrj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hri hrj
    exact hij (hri.symm.trans hrj)

lemma prod_eq_prod_pow_empCount {m N : ℕ} (p : Fin m → ℝ) (f : Fin N → Fin m) :
    ∏ r : Fin N, p (f r) = ∏ i : Fin m, p i ^ empCount f i := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := f) (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hconst : ∀ r ∈ Finset.univ.filter (fun r : Fin N => f r = i), p (f r) = p i := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [hr]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  rfl

theorem sum_types_weight_eq_one {m N : ℕ} {p : Fin m → ℝ} (hsum : ∑ i : Fin m, p i = 1) :
    ∑ s ∈ ValidTypes N m,
      ((TypeClass N (fun i => (s i : ℕ))).card : ℝ) * ∏ i : Fin m, p i ^ (s i : ℕ) = 1 := by
  let empType : (Fin N → Fin m) → (Fin m → Fin (N + 1)) :=
    fun f i => ⟨empCount f i, Nat.lt_succ_of_le (empCount_le f i)⟩
  have hmaps : ∀ f ∈ (Finset.univ : Finset (Fin N → Fin m)), empType f ∈ ValidTypes N m := by
    intro f _
    simp only [ValidTypes, Finset.mem_filter, Finset.mem_univ, true_and]
    exact sum_empCount f
  have hexp : (1 : ℝ) = ∑ f : Fin N → Fin m, ∏ r : Fin N, p (f r) := by
    rw [← one_pow N, ← hsum, Fintype.sum_pow]
  rw [hexp, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hfiber : Finset.univ.filter (fun f : Fin N → Fin m => empType f = s) =
      TypeClass N (fun i => (s i : ℕ)) := by
    ext f
    simp only [TypeClass, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Fin.ext_iff, empType]
  rw [hfiber]
  have hterm : ∀ f ∈ TypeClass N (fun i => (s i : ℕ)),
      ∏ r : Fin N, p (f r) = ∏ i : Fin m, p i ^ (s i : ℕ) := by
    intro f hf
    rw [prod_eq_prod_pow_empCount]
    simp only [TypeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    refine Finset.prod_congr rfl fun i _ => by rw [hf i]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

lemma prod_pow_eq_exp_neg_entropy {m N : ℕ} {p : Fin m → ℝ} {t : Fin m → ℕ}
    (hp : ∀ i, 0 < p i) (ht : ∀ i, (t i : ℝ) = (N : ℝ) * p i) :
    ∏ i : Fin m, p i ^ t i = Real.exp (-((N : ℝ) * shannonEntropy p)) := by
  have h1 : ∀ i : Fin m, p i ^ t i = Real.exp ((t i : ℝ) * Real.log (p i)) := by
    intro i
    rw [Real.exp_nat_mul, Real.exp_log (hp i)]
  simp_rw [h1]
  rw [← Real.exp_sum]
  congr 1
  unfold shannonEntropy
  rw [mul_neg, neg_neg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by rw [ht i]; ring

theorem typeClass_card_le_exp_entropy {m N : ℕ} {p : Fin m → ℝ} {t : Fin m → ℕ}
    (hp : ∀ i, 0 < p i) (hsum : ∑ i : Fin m, p i = 1)
    (ht_sum : ∑ i : Fin m, t i = N) (ht : ∀ i, (t i : ℝ) = (N : ℝ) * p i) :
    ((TypeClass N t).card : ℝ) ≤ Real.exp ((N : ℝ) * shannonEntropy p) := by
  have htle : ∀ i, t i ≤ N := fun i => by
    rw [← ht_sum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let s₀ : Fin m → Fin (N + 1) := fun i => ⟨t i, Nat.lt_succ_of_le (htle i)⟩
  have hs₀ : s₀ ∈ ValidTypes N m := by
    simp only [ValidTypes, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ht_sum
  have hnonneg : ∀ s ∈ ValidTypes N m,
      0 ≤ ((TypeClass N (fun i => (s i : ℕ))).card : ℝ) * ∏ i : Fin m, p i ^ (s i : ℕ) := by
    intro s _
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (hp i).le _)
  have hle1 : ((TypeClass N t).card : ℝ) * ∏ i : Fin m, p i ^ t i ≤ 1 := by
    have hsingle := Finset.single_le_sum hnonneg hs₀
    rw [sum_types_weight_eq_one hsum] at hsingle
    simpa [s₀] using hsingle
  rw [prod_pow_eq_exp_neg_entropy hp ht] at hle1
  have hpos : 0 < Real.exp ((N : ℝ) * shannonEntropy p) := Real.exp_pos _
  calc ((TypeClass N t).card : ℝ)
      = ((TypeClass N t).card : ℝ) * Real.exp (-((N : ℝ) * shannonEntropy p)) *
          Real.exp ((N : ℝ) * shannonEntropy p) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp ((N : ℝ) * shannonEntropy p) :=
        mul_le_mul_of_nonneg_right hle1 hpos.le
    _ = Real.exp ((N : ℝ) * shannonEntropy p) := one_mul _

lemma empCount_update_eq {m N : ℕ} (f : Fin N → Fin m) (r : Fin N) (a b : Fin m)
    (hfr : f r = a) (hab : a ≠ b) :
    ∀ i : Fin m, empCount (Function.update f r b) i =
      if i = b then empCount f b + 1
      else if i = a then empCount f a - 1
      else empCount f i := by
  intro i
  unfold empCount
  by_cases hib : i = b
  · subst hib
    have hsub : Finset.univ.filter (fun k : Fin N => Function.update f r i k = i) =
        insert r (Finset.univ.filter (fun k : Fin N => f k = i)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hkr : k = r
      · subst hkr; simp
      · simp [Function.update, hkr]
    have hnotmem : r ∉ Finset.univ.filter (fun k : Fin N => f k = i) := by
      simp [hfr, hab]
    rw [hsub, Finset.card_insert_of_notMem hnotmem]
    simp
  · by_cases hia : i = a
    · subst hia
      have hsub : Finset.univ.filter (fun k : Fin N => Function.update f r b k = i) =
          (Finset.univ.filter (fun k : Fin N => f k = i)).erase r := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hkr : k = r
        · subst hkr; simp [hab.symm]
        · simp [Function.update, hkr]
      have hmem : r ∈ Finset.univ.filter (fun k : Fin N => f k = i) := by simp [hfr]
      rw [hsub, Finset.card_erase_of_mem hmem]
      simp [hib]
    · have hsub : Finset.univ.filter (fun k : Fin N => Function.update f r b k = i) =
          Finset.univ.filter (fun k : Fin N => f k = i) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hkr : k = r
        · subst hkr; simp [hfr, Ne.symm hia, Ne.symm hib]
        · simp [Function.update, hkr]
      rw [hsub]
      simp [hib, hia]

lemma typeClass_swap_card {m N : ℕ} (s : Fin m → ℕ) {a b : Fin m} (hab : a ≠ b) (hsa : 1 ≤ s a) :
    let s' : Fin m → ℕ := Function.update (Function.update s a (s a - 1)) b (s b + 1)
    (s b + 1) * (TypeClass N s').card = s a * (TypeClass N s).card := by
  intro s'
  let E₁ : Finset ((Fin N → Fin m) × Fin N) :=
    (TypeClass N s ×ˢ Finset.univ).filter (fun p => p.1 p.2 = a)
  let E₂ : Finset ((Fin N → Fin m) × Fin N) :=
    (TypeClass N s' ×ˢ Finset.univ).filter (fun p => p.1 p.2 = b)
  have hE₁ : E₁.card = s a * (TypeClass N s).card := by
    have hbi : E₁ = (TypeClass N s).biUnion (fun f =>
        (Finset.univ.filter (fun r : Fin N => f r = a)).image (fun r => (f, r))) := by
      ext ⟨f, r⟩
      simp [E₁]
    rw [hbi, Finset.card_biUnion]
    · have hconst : ∀ f ∈ TypeClass N s,
          ((Finset.univ.filter (fun r : Fin N => f r = a)).image (fun r => (f, r))).card = s a := by
        intro f hf
        rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => by injection h)]
        simp only [TypeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        exact hf a
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro f₁ _ f₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨g, r⟩ h1 h2
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨_, _, h1eq⟩
      rcases h2 with ⟨_, _, h2eq⟩
      exact hne ((Prod.mk.inj h1eq).1.trans (Prod.mk.inj h2eq).1.symm)
  have hE₂ : E₂.card = (s b + 1) * (TypeClass N s').card := by
    have hbi : E₂ = (TypeClass N s').biUnion (fun g =>
        (Finset.univ.filter (fun r : Fin N => g r = b)).image (fun r => (g, r))) := by
      ext ⟨g, r⟩
      simp [E₂]
    rw [hbi, Finset.card_biUnion]
    · have hconst : ∀ g ∈ TypeClass N s',
          ((Finset.univ.filter (fun r : Fin N => g r = b)).image (fun r => (g, r))).card = s b + 1 := by
        intro g hg
        rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => by injection h)]
        simp only [TypeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        have hb := hg b
        unfold empCount at hb
        simpa [s'] using hb
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro g₁ _ g₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨g, r⟩ h1 h2
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨_, _, h1eq⟩
      rcases h2 with ⟨_, _, h2eq⟩
      exact hne ((Prod.mk.inj h1eq).1.trans (Prod.mk.inj h2eq).1.symm)
  have hbij : E₂.card = E₁.card := by
    refine Finset.card_bij (fun p _ => (Function.update p.1 p.2 a, p.2)) ?_ ?_ ?_
    · intro ⟨g, r⟩ hgr
      simp only [E₂, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hgr
      rcases hgr with ⟨hg, hgrb⟩
      simp only [E₁, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
      refine ⟨?_, by simp⟩
      simp only [TypeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      intro i
      rw [empCount_update_eq g r b a hgrb hab.symm i]
      have hgi := hg i
      by_cases hia : i = a
      · subst hia
        have hs'i : s' i = s i - 1 := by simp [s', hab]
        simp only [ite_true]
        omega
      · by_cases hib : i = b
        · subst hib
          have hs'i : s' i = s i + 1 := by simp [s']
          simp only [hia, ite_false, ite_true]
          omega
        · have hs'i : s' i = s i := by simp [s', hia, hib]
          simp only [hia, hib, ite_false]
          omega
    · intro ⟨g₁, r₁⟩ h1 ⟨g₂, r₂⟩ h2 heq
      simp only [E₂, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at h1 h2
      rcases Prod.mk.inj heq with ⟨hfun, hr⟩
      subst hr
      refine Prod.ext (funext fun k => ?_) rfl
      by_cases hkr : k = r₁
      · subst hkr; exact h1.2.trans h2.2.symm
      · have := congrFun hfun k
        simpa [Function.update, hkr] using this
    · intro ⟨f, r⟩ hfr
      simp only [E₁, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hfr
      rcases hfr with ⟨hf, hfra⟩
      refine ⟨(Function.update f r b, r), ?_, ?_⟩
      · simp only [E₂, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        refine ⟨?_, by simp⟩
        simp only [TypeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        intro i
        rw [empCount_update_eq f r a b hfra hab i]
        by_cases hib : i = b
        · subst hib; simp [s', hf i]
        · by_cases hia : i = a
          · subst hia; simp [s', hab, hf i]
          · simp [s', hib, hia, hf i]
      · refine Prod.ext (funext fun k => ?_) rfl
        by_cases hkr : k = r
        · subst hkr; simp [hfra]
        · simp [Function.update, hkr]
  rw [← hE₂, ← hE₁, hbij]

theorem typeClass_card_ge_exp_entropy {m N : ℕ} {t : Fin m → ℕ}
    (hN : 0 < N) (ht_pos : ∀ i : Fin m, 0 < t i) (ht_sum : ∑ i : Fin m, t i = N) :
    let p : Fin m → ℝ := fun i => (t i : ℝ) / (N : ℝ)
    (((N + 1 : ℝ) ^ m)⁻¹) * Real.exp ((N : ℝ) * shannonEntropy p) ≤ ((TypeClass N t).card : ℝ) := by
  intro p
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp_pos : ∀ i : Fin m, 0 < p i := fun i => div_pos (Nat.cast_pos.mpr (ht_pos i)) hNpos
  have hp_sum : ∑ i : Fin m, p i = 1 := by
    simp only [p, ← Finset.sum_div]
    rw [← Nat.cast_sum, ht_sum, div_self hNpos.ne']
  have htle : ∀ i, t i ≤ N := fun i => by
    rw [← ht_sum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let s₀ : Fin m → Fin (N + 1) := fun i => ⟨t i, Nat.lt_succ_of_le (htle i)⟩
  have hs₀ : s₀ ∈ ValidTypes N m := by
    simp only [ValidTypes, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ht_sum
  let W : (Fin m → Fin (N + 1)) → ℝ := fun s =>
    ((TypeClass N (fun i => (s i : ℕ))).card : ℝ) * ∏ i : Fin m, p i ^ (s i : ℕ)
  obtain ⟨s_max, hs_max_mem, hs_max_ge⟩ :=
    Finset.exists_max_image (ValidTypes N m) W ⟨s₀, hs₀⟩
  have hW_pos : 0 < W s_max := by
    by_contra hle
    push Not at hle
    have hsum_le : ∑ s ∈ ValidTypes N m, W s ≤ 0 :=
      Finset.sum_nonpos fun s hs => (hs_max_ge s hs).trans hle
    have hsum_eq : ∑ s ∈ ValidTypes N m, W s = 1 := sum_types_weight_eq_one hp_sum
    linarith
  have hmax_eq : s_max = s₀ := by
    by_contra hne
    have hsum_smax : ∑ i : Fin m, (s_max i : ℕ) = N := by
      simp only [ValidTypes, Finset.mem_filter, Finset.mem_univ, true_and] at hs_max_mem
      exact hs_max_mem
    have hex_gt : ∃ a : Fin m, t a < (s_max a : ℕ) := by
      by_contra hno
      push Not at hno
      have hall_eq : ∀ i : Fin m, (s_max i : ℕ) = t i := by
        by_contra hnotall
        push Not at hnotall
        rcases hnotall with ⟨j, hj⟩
        have hlt : (s_max j : ℕ) < t j := lt_of_le_of_ne (hno j) hj
        have hsum_lt : ∑ i : Fin m, (s_max i : ℕ) < ∑ i : Fin m, t i :=
          Finset.sum_lt_sum (fun i _ => hno i) ⟨j, Finset.mem_univ j, hlt⟩
        omega
      exact hne (funext fun i => Fin.ext (hall_eq i))
    have hex_lt : ∃ b : Fin m, (s_max b : ℕ) < t b := by
      by_contra hno
      push Not at hno
      rcases hex_gt with ⟨a, ha⟩
      have hsum_gt : ∑ i : Fin m, t i < ∑ i : Fin m, (s_max i : ℕ) :=
        Finset.sum_lt_sum (fun i _ => hno i) ⟨a, Finset.mem_univ a, ha⟩
      omega
    rcases hex_gt with ⟨a, ha⟩
    rcases hex_lt with ⟨b, hb⟩
    have hab : a ≠ b := fun h => by subst h; omega
    have hsa : 1 ≤ (s_max a : ℕ) := by have := ht_pos a; omega
    have hsb_lt : (s_max b : ℕ) + 1 < N + 1 := by have := htle b; omega
    let s_nat : Fin m → ℕ := fun i => (s_max i : ℕ)
    let s'_nat : Fin m → ℕ := Function.update (Function.update s_nat a (s_nat a - 1)) b (s_nat b + 1)
    let s' : Fin m → Fin (N + 1) := fun i =>
      if hi : i = b then ⟨s_nat b + 1, hsb_lt⟩
      else if hi' : i = a then ⟨s_nat a - 1, by dsimp only [s_nat]; have := (s_max a).isLt; omega⟩
      else s_max i
    have hs'_val : ∀ i : Fin m, (s' i : ℕ) = s'_nat i := by
      intro i
      by_cases hib : i = b
      · subst hib; simp [s', s'_nat]
      · by_cases hia : i = a
        · subst hia; simp [s', s'_nat, hab]
        · simp [s', s'_nat, hib, hia, s_nat]
    have hs'_mem : s' ∈ ValidTypes N m := by
      simp only [ValidTypes, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsum_eq : ∑ i : Fin m, (s' i : ℕ) =
          (∑ i ∈ (Finset.univ.erase a).erase b, s_nat i) + (s_nat a - 1) + (s_nat b + 1) := by
        have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
        rw [← Finset.sum_erase_add _ _ hb_mem]
        have hcongr : ∑ i ∈ (Finset.univ.erase a).erase b, (s' i : ℕ) =
            ∑ i ∈ (Finset.univ.erase a).erase b, s_nat i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp only [Finset.mem_erase] at hi
          rw [hs'_val i]; simp [s'_nat, hi.1, hi.2.1]
        rw [hcongr, hs'_val a, hs'_val b]
        simp only [s'_nat, Function.update_self, Function.update_of_ne hab]
        ring
      have hsum_orig : ∑ i : Fin m, s_nat i =
          (∑ i ∈ (Finset.univ.erase a).erase b, s_nat i) + s_nat a + s_nat b := by
        have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
        rw [← Finset.sum_erase_add _ _ hb_mem]
        ring
      have hsum_nat : ∑ i : Fin m, s_nat i = N := hsum_smax
      have hsa_nat : 1 ≤ s_nat a := hsa
      omega
    have hcard_swap : ((s_nat b + 1 : ℕ) : ℝ) * ((TypeClass N s'_nat).card : ℝ) =
        ((s_nat a : ℕ) : ℝ) * ((TypeClass N s_nat).card : ℝ) := by
      exact_mod_cast typeClass_swap_card s_nat hab hsa
    have hprod_swap : (∏ i : Fin m, p i ^ s'_nat i) * p a = (∏ i : Fin m, p i ^ s_nat i) * p b := by
      have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
      rw [← Finset.prod_erase_mul _ _ hb_mem]
      conv_rhs =>
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
        rw [← Finset.prod_erase_mul _ _ hb_mem]
      have hcongr : ∏ i ∈ (Finset.univ.erase a).erase b, p i ^ s'_nat i =
          ∏ i ∈ (Finset.univ.erase a).erase b, p i ^ s_nat i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp only [Finset.mem_erase] at hi
        simp [s'_nat, hi.1, hi.2.1]
      rw [hcongr]
      have ha_val : s'_nat a = s_nat a - 1 := by simp [s'_nat, hab]
      have hb_val : s'_nat b = s_nat b + 1 := by simp [s'_nat]
      rw [ha_val, hb_val, pow_succ]
      have hpa : p a ^ (s_nat a - 1) * p a = p a ^ s_nat a := by
        rw [← pow_succ, Nat.sub_add_cancel hsa]
      calc (∏ x ∈ (Finset.univ.erase a).erase b, p x ^ s_nat x) * (p b ^ s_nat b * p b) *
            p a ^ (s_nat a - 1) * p a
          = (∏ x ∈ (Finset.univ.erase a).erase b, p x ^ s_nat x) * p b ^ s_nat b *
            (p a ^ (s_nat a - 1) * p a) * p b := by ring
        _ = (∏ x ∈ (Finset.univ.erase a).erase b, p x ^ s_nat x) * p b ^ s_nat b *
            p a ^ s_nat a * p b := by rw [hpa]
    have hW_eq : ((s_nat b + 1 : ℕ) : ℝ) * p a * W s' = ((s_nat a : ℕ) : ℝ) * p b * W s_max := by
      have hTC : TypeClass N (fun i => (s' i : ℕ)) = TypeClass N s'_nat := by
        congr 1; funext i; exact hs'_val i
      have hP : ∏ i : Fin m, p i ^ (s' i : ℕ) = ∏ i : Fin m, p i ^ s'_nat i :=
        Finset.prod_congr rfl fun i _ => by rw [hs'_val i]
      show ((s_nat b + 1 : ℕ) : ℝ) * p a *
          (((TypeClass N (fun i => (s' i : ℕ))).card : ℝ) * ∏ i : Fin m, p i ^ (s' i : ℕ)) =
          ((s_nat a : ℕ) : ℝ) * p b *
          (((TypeClass N s_nat).card : ℝ) * ∏ i : Fin m, p i ^ s_nat i)
      rw [hTC, hP]
      calc ((s_nat b + 1 : ℕ) : ℝ) * p a *
              (((TypeClass N s'_nat).card : ℝ) * ∏ i : Fin m, p i ^ s'_nat i)
          = (((s_nat b + 1 : ℕ) : ℝ) * ((TypeClass N s'_nat).card : ℝ)) *
              ((∏ i : Fin m, p i ^ s'_nat i) * p a) := by ring
        _ = (((s_nat a : ℕ) : ℝ) * ((TypeClass N s_nat).card : ℝ)) *
              ((∏ i : Fin m, p i ^ s_nat i) * p b) := by rw [hcard_swap, hprod_swap]
        _ = ((s_nat a : ℕ) : ℝ) * p b *
              (((TypeClass N s_nat).card : ℝ) * ∏ i : Fin m, p i ^ s_nat i) := by ring
    have hW_le : W s' ≤ W s_max := hs_max_ge s' hs'_mem
    have hmul_le : ((s_nat b + 1 : ℕ) : ℝ) * p a * W s' ≤ ((s_nat b + 1 : ℕ) : ℝ) * p a * W s_max :=
      mul_le_mul_of_nonneg_left hW_le (by positivity)
    rw [hW_eq] at hmul_le
    have hcoeff_le : ((s_nat a : ℕ) : ℝ) * p b ≤ ((s_nat b + 1 : ℕ) : ℝ) * p a :=
      le_of_mul_le_mul_right hmul_le hW_pos
    have hnat_lt : (s_nat b + 1) * t a < s_nat a * t b := by
      have h1 : s_nat b + 1 ≤ t b := hb
      have h2 : t a < s_nat a := ha
      have h3 : 0 < t b := ht_pos b
      nlinarith
    have hreal_lt : ((s_nat b + 1 : ℕ) : ℝ) * p a < ((s_nat a : ℕ) : ℝ) * p b := by
      simp only [p, ← mul_div_assoc]
      rw [div_lt_div_iff_of_pos_right hNpos]
      exact_mod_cast hnat_lt
    linarith
  have hcard_types : ((ValidTypes N m).card : ℝ) ≤ (N + 1 : ℝ) ^ m := by
    have hle : (ValidTypes N m).card ≤ (Finset.univ : Finset (Fin m → Fin (N + 1))).card :=
      Finset.card_filter_le _ _
    have hcard_univ : (Finset.univ : Finset (Fin m → Fin (N + 1))).card = (N + 1) ^ m := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast hle.trans_eq hcard_univ
  have h1_le : (1 : ℝ) ≤ (N + 1 : ℝ) ^ m * W s₀ := by
    have hsum1 : ∑ s ∈ ValidTypes N m, W s = 1 := sum_types_weight_eq_one hp_sum
    have hsum_le : ∑ s ∈ ValidTypes N m, W s ≤ ((ValidTypes N m).card : ℝ) * W s₀ := by
      calc ∑ s ∈ ValidTypes N m, W s
          ≤ ∑ _s ∈ ValidTypes N m, W s_max := Finset.sum_le_sum fun s hs => hs_max_ge s hs
        _ = ((ValidTypes N m).card : ℝ) * W s_max := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((ValidTypes N m).card : ℝ) * W s₀ := by rw [hmax_eq]
    have hW0_pos : 0 ≤ W s₀ := by rw [← hmax_eq]; exact hW_pos.le
    calc (1 : ℝ) = ∑ s ∈ ValidTypes N m, W s := hsum1.symm
      _ ≤ ((ValidTypes N m).card : ℝ) * W s₀ := hsum_le
      _ ≤ (N + 1 : ℝ) ^ m * W s₀ := mul_le_mul_of_nonneg_right hcard_types hW0_pos
  have ht_eq : ∀ i : Fin m, (t i : ℝ) = (N : ℝ) * p i := by
    intro i; simp only [p]; field_simp [hNpos.ne']
  have hW0_eq : W s₀ = ((TypeClass N t).card : ℝ) * Real.exp (-((N : ℝ) * shannonEntropy p)) := by
    simpa [W, s₀] using congrArg (fun x => ((TypeClass N t).card : ℝ) * x)
      (prod_pow_eq_exp_neg_entropy hp_pos ht_eq)
  rw [hW0_eq] at h1_le
  have hden_pos : (0 : ℝ) < (N + 1 : ℝ) ^ m := by positivity
  have hexp_pos : (0 : ℝ) < Real.exp ((N : ℝ) * shannonEntropy p) := Real.exp_pos _
  calc (((N + 1 : ℝ) ^ m)⁻¹) * Real.exp ((N : ℝ) * shannonEntropy p)
      = (((N + 1 : ℝ) ^ m)⁻¹) * (1 * Real.exp ((N : ℝ) * shannonEntropy p)) := by ring
    _ ≤ (((N + 1 : ℝ) ^ m)⁻¹) *
          (((N + 1 : ℝ) ^ m * (((TypeClass N t).card : ℝ) *
            Real.exp (-((N : ℝ) * shannonEntropy p)))) *
          Real.exp ((N : ℝ) * shannonEntropy p)) := by
        gcongr
    _ = ((TypeClass N t).card : ℝ) *
          ((((N + 1 : ℝ) ^ m)⁻¹ * (N + 1 : ℝ) ^ m) *
            (Real.exp (-((N : ℝ) * shannonEntropy p)) * Real.exp ((N : ℝ) * shannonEntropy p))) := by
        ring
    _ = ((TypeClass N t).card : ℝ) := by
        rw [inv_mul_cancel₀ hden_pos.ne', ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, mul_one]

lemma pushforward_mem_typeClass {m k N : ℕ} (φ : Fin m → Fin k) (t : Fin m → ℕ)
    {f : Fin N → Fin m} (hf : f ∈ TypeClass N t) :
    (fun r => φ (f r)) ∈ TypeClass N (fun j => ∑ i ∈ Finset.univ.filter (fun i => φ i = j), t i) := by
  simp only [TypeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
  intro j
  unfold empCount
  have hbi : Finset.univ.filter (fun r : Fin N => φ (f r) = j) =
      (Finset.univ.filter (fun i : Fin m => φ i = j)).biUnion
        (fun i => Finset.univ.filter (fun r : Fin N => f r = i)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro h; exact ⟨f r, h, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact hi
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => hf i
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)

end C3c
