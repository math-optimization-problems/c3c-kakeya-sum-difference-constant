module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import C3c.Defs
public import C3c.MultinomialTypicality

@[expose] public section

namespace C3c

def encodeBase (B : ℤ) {N : ℕ} (z : Fin N → ℤ) : ℤ :=
  ∑ r : Fin N, B ^ (r : ℕ) * z r

lemma encodeBase_add (B : ℤ) {N : ℕ} (u v : Fin N → ℤ) :
    encodeBase B (fun r => u r + v r) = encodeBase B u + encodeBase B v := by
  unfold encodeBase
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => by ring

lemma encodeBase_sub (B : ℤ) {N : ℕ} (u v : Fin N → ℤ) :
    encodeBase B (fun r => u r - v r) = encodeBase B u - encodeBase B v := by
  unfold encodeBase
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => by ring

lemma encodeBase_smul (B c : ℤ) {N : ℕ} (u : Fin N → ℤ) :
    encodeBase B (fun r => c * u r) = c * encodeBase B u := by
  unfold encodeBase
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring

theorem encodeBase_injective {B : ℤ} (hB : 0 < B) :
    ∀ {N : ℕ} {u v : Fin N → ℤ},
      (∀ r : Fin N, |u r - v r| < B) → encodeBase B u = encodeBase B v → u = v
  | 0, _, _, _, _ => funext fun r => Fin.elim0 r
  | N + 1, u, v, hbound, heq => by
    have hsplit : ∀ w : Fin (N + 1) → ℤ,
        encodeBase B w = w 0 + B * encodeBase B (fun r : Fin N => w r.succ) := by
      intro w
      unfold encodeBase
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', Finset.mul_sum, mul_assoc]
    rw [hsplit u, hsplit v] at heq
    have hdvd : B ∣ (u 0 - v 0) :=
      ⟨encodeBase B (fun r : Fin N => v r.succ) - encodeBase B (fun r : Fin N => u r.succ), by linarith⟩
    have h0 : u 0 = v 0 := by
      rcases hdvd with ⟨q, hq⟩
      have habs : |u 0 - v 0| = B * |q| := by
        rw [hq, abs_mul, abs_of_pos hB]
      have hq0 : q = 0 := by
        have hlt := hbound 0
        rw [habs] at hlt
        have hqlt : |q| < 1 := by nlinarith
        have hqabs0 : |q| = 0 := by have := abs_nonneg q; omega
        exact abs_eq_zero.mp hqabs0
      rw [hq0, mul_zero] at hq
      linarith
    have htail_eq : encodeBase B (fun r : Fin N => u r.succ) =
        encodeBase B (fun r : Fin N => v r.succ) := by
      have hmul : B * encodeBase B (fun r : Fin N => u r.succ) =
          B * encodeBase B (fun r : Fin N => v r.succ) := by linarith
      exact mul_left_cancel₀ hB.ne' hmul
    have htail := encodeBase_injective hB (fun r => hbound r.succ) htail_eq
    funext r
    refine Fin.cases h0 (fun j => congrFun htail j) r

def concatDigits {N₁ N₂ : ℕ} (u : Fin N₁ → ℤ) (v : Fin N₂ → ℤ) : Fin (N₁ + N₂) → ℤ :=
  Fin.append u v

lemma concatDigits_add {N₁ N₂ : ℕ} (u₁ u₂ : Fin N₁ → ℤ) (v₁ v₂ : Fin N₂ → ℤ) :
    concatDigits (fun r => u₁ r + u₂ r) (fun r => v₁ r + v₂ r) =
      fun r => concatDigits u₁ v₁ r + concatDigits u₂ v₂ r := by
  funext r
  unfold concatDigits
  refine Fin.addCases (fun i => by simp) (fun j => by simp) r

lemma concatDigits_sub {N₁ N₂ : ℕ} (u₁ u₂ : Fin N₁ → ℤ) (v₁ v₂ : Fin N₂ → ℤ) :
    concatDigits (fun r => u₁ r - u₂ r) (fun r => v₁ r - v₂ r) =
      fun r => concatDigits u₁ v₁ r - concatDigits u₂ v₂ r := by
  funext r
  unfold concatDigits
  refine Fin.addCases (fun i => by simp) (fun j => by simp) r

lemma concatDigits_smul (c : ℤ) {N₁ N₂ : ℕ} (u : Fin N₁ → ℤ) (v : Fin N₂ → ℤ) :
    concatDigits (fun r => c * u r) (fun r => c * v r) =
      fun r => c * concatDigits u v r := by
  funext r
  unfold concatDigits
  refine Fin.addCases (fun i => by simp) (fun j => by simp) r

structure PushforwardSpec (m : ℕ) (S : Fin m → ℤ × ℤ) (w : Fin m → ℕ) (L : ℤ × ℤ → ℤ) where
  k : ℕ
  φ : Fin m → Fin k
  ψ : Fin k → ℤ
  hcomp : ∀ i : Fin m, ψ (φ i) = L (S i)
  hW_pos : ∀ j : Fin k, 0 < ∑ i ∈ Finset.univ.filter (fun i => φ i = j), w i

def PushforwardSpec.weights {m : ℕ} {S : Fin m → ℤ × ℤ} {w : Fin m → ℕ} {L : ℤ × ℤ → ℤ}
    (P : PushforwardSpec m S w L) (j : Fin P.k) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => P.φ i = j), w i

noncomputable def PushforwardSpec.prob {m : ℕ} {S : Fin m → ℤ × ℤ} {w : Fin m → ℕ} {L : ℤ × ℤ → ℤ}
    (P : PushforwardSpec m S w L) (D_w : ℕ) (j : Fin P.k) : ℝ :=
  (P.weights j : ℝ) / (D_w : ℝ)

lemma PushforwardSpec.sum_weights {m : ℕ} {S : Fin m → ℤ × ℤ} {w : Fin m → ℕ} {L : ℤ × ℤ → ℤ}
    (P : PushforwardSpec m S w L) :
    ∑ j : Fin P.k, P.weights j = ∑ i : Fin m, w i := by
  unfold PushforwardSpec.weights
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

lemma twoLaw_linear_image_card_le
    {m₁ m₂ : ℕ} {S₁ : Fin m₁ → ℤ × ℤ} {S₂ : Fin m₂ → ℤ × ℤ}
    {w₁ : Fin m₁ → ℕ} {w₂ : Fin m₂ → ℕ} {D_w c₁ c₂ k_mul : ℕ}
    (hDw : 0 < D_w) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hk : 0 < k_mul)
    (hw₁_sum : ∑ i, w₁ i = D_w) (hw₂_sum : ∑ j, w₂ j = D_w)
    (L : ℤ × ℤ → ℤ) (P₁ : PushforwardSpec m₁ S₁ w₁ L) (P₂ : PushforwardSpec m₂ S₂ w₂ L)
    (L_real : ℝ × ℝ → ℝ)
    (hL_lin : ∀ {N : ℕ} (x y : Fin N → ℤ),
      L_real ((encodeBase 256 x : ℝ), (encodeBase 256 y : ℝ)) =
        (encodeBase 256 (fun r => L (x r, y r)) : ℝ)) :
    let N₁ := k_mul * c₁ * D_w
    let N₂ := k_mul * c₂ * D_w
    let t₁ : Fin m₁ → ℕ := fun i => k_mul * c₁ * w₁ i
    let t₂ : Fin m₂ → ℕ := fun j => k_mul * c₂ * w₂ j
    let Ω := TypeClass N₁ t₁ ×ˢ TypeClass N₂ t₂
    let emb : (Fin N₁ → Fin m₁) × (Fin N₂ → Fin m₂) → ℝ × ℝ := fun ω =>
      ((encodeBase 256 (concatDigits (fun r => (S₁ (ω.1 r)).1) (fun r => (S₂ (ω.2 r)).1)) : ℝ),
       (encodeBase 256 (concatDigits (fun r => (S₁ (ω.1 r)).2) (fun r => (S₂ (ω.2 r)).2)) : ℝ))
    (((Ω.image emb).image L_real).card : ℝ) ≤
      Real.exp ((N₁ : ℝ) * shannonEntropy (P₁.prob D_w) +
                (N₂ : ℝ) * shannonEntropy (P₂.prob D_w)) := by
  intro N₁ N₂ t₁ t₂ Ω emb
  let T₁' := TypeClass N₁ (fun j => k_mul * c₁ * P₁.weights j)
  let T₂' := TypeClass N₂ (fun j => k_mul * c₂ * P₂.weights j)
  let evalL : (Fin N₁ → Fin P₁.k) × (Fin N₂ → Fin P₂.k) → ℝ := fun q =>
    (encodeBase 256 (concatDigits (fun r => P₁.ψ (q.1 r)) (fun r => P₂.ψ (q.2 r))) : ℝ)
  have hsub : (Ω.image emb).image L_real ⊆ (T₁' ×ˢ T₂').image evalL := by
    intro y hy
    simp only [Finset.mem_image] at hy
    rcases hy with ⟨p, ⟨ω, hω, rfl⟩, rfl⟩
    simp only [Ω, Finset.mem_product] at hω
    refine Finset.mem_image.mpr ⟨(fun r => P₁.φ (ω.1 r), fun r => P₂.φ (ω.2 r)), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · have h1 := pushforward_mem_typeClass P₁.φ t₁ hω.1
        convert h1 using 2
        funext j
        simp [t₁, PushforwardSpec.weights, Finset.mul_sum]
      · have h2 := pushforward_mem_typeClass P₂.φ t₂ hω.2
        convert h2 using 2
        funext j
        simp [t₂, PushforwardSpec.weights, Finset.mul_sum]
    · simp only [evalL, emb]
      rw [hL_lin]
      congr 2
      funext r
      unfold concatDigits
      refine Fin.addCases (fun i => by simp [P₁.hcomp]) (fun j => by simp [P₂.hcomp]) r
  have hcard_le : ((Ω.image emb).image L_real).card ≤ T₁'.card * T₂'.card := by
    calc ((Ω.image emb).image L_real).card
        ≤ ((T₁' ×ˢ T₂').image evalL).card := Finset.card_le_card hsub
      _ ≤ (T₁' ×ˢ T₂').card := Finset.card_image_le
      _ = T₁'.card * T₂'.card := Finset.card_product T₁' T₂'
  have hDw_pos : (0 : ℝ) < (D_w : ℝ) := Nat.cast_pos.mpr hDw
  have h1_le : (T₁'.card : ℝ) ≤ Real.exp ((N₁ : ℝ) * shannonEntropy (P₁.prob D_w)) := by
    refine typeClass_card_le_exp_entropy
      (fun j => div_pos (Nat.cast_pos.mpr (P₁.hW_pos j)) hDw_pos) ?_ ?_ ?_
    · simp only [PushforwardSpec.prob, ← Finset.sum_div, ← Nat.cast_sum, P₁.sum_weights, hw₁_sum,
        div_self hDw_pos.ne']
    · rw [← Finset.mul_sum, P₁.sum_weights, hw₁_sum]
    · intro j
      simp only [N₁, PushforwardSpec.prob]
      push_cast
      field_simp [hDw_pos.ne']
  have h2_le : (T₂'.card : ℝ) ≤ Real.exp ((N₂ : ℝ) * shannonEntropy (P₂.prob D_w)) := by
    refine typeClass_card_le_exp_entropy
      (fun j => div_pos (Nat.cast_pos.mpr (P₂.hW_pos j)) hDw_pos) ?_ ?_ ?_
    · simp only [PushforwardSpec.prob, ← Finset.sum_div, ← Nat.cast_sum, P₂.sum_weights, hw₂_sum,
        div_self hDw_pos.ne']
    · rw [← Finset.mul_sum, P₂.sum_weights, hw₂_sum]
    · intro j
      simp only [N₂, PushforwardSpec.prob]
      push_cast
      field_simp [hDw_pos.ne']
  calc (((Ω.image emb).image L_real).card : ℝ)
      ≤ ((T₁'.card * T₂'.card : ℕ) : ℝ) := by exact_mod_cast hcard_le
    _ = (T₁'.card : ℝ) * (T₂'.card : ℝ) := by push_cast; rfl
    _ ≤ Real.exp ((N₁ : ℝ) * shannonEntropy (P₁.prob D_w)) *
          Real.exp ((N₂ : ℝ) * shannonEntropy (P₂.prob D_w)) :=
        mul_le_mul h1_le h2_le (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = Real.exp ((N₁ : ℝ) * shannonEntropy (P₁.prob D_w) +
                  (N₂ : ℝ) * shannonEntropy (P₂.prob D_w)) := (Real.exp_add _ _).symm

lemma admissible_nonneg {α : ℝ} (hα : AdmissibleC3c α) : 0 ≤ α := by
  let A0 : Finset ℝ := {0, 1}
  let G0 : Finset (ℝ × ℝ) := A0 ×ˢ A0
  set M0 : ℝ := max (max (A0.card : ℝ) (A0.card : ℝ))
    (max ((G0.image (fun p => p.1 + p.2)).card : ℝ)
         ((G0.image (fun p => p.1 + 2 * p.2)).card : ℝ))
  have h0 : ((G0.image (fun p => p.1 - p.2)).card : ℝ) ≤ M0 ^ α := hα A0 A0 G0 (Finset.Subset.refl _)
  have hA0_card : A0.card = 2 := by
    have hne01 : (0 : ℝ) ∉ ({1} : Finset ℝ) := by norm_num
    simp [A0]
  have hdiff0 : (G0.image (fun p => p.1 - p.2)).card = 3 := by
    have : G0.image (fun p => p.1 - p.2) = {-1, 0, 1} := by
      ext x; simp [G0, A0]; constructor
      · rintro ⟨a, b, ⟨rfl | rfl, rfl | rfl⟩, rfl⟩ <;> norm_num
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, 1, by simp, by norm_num⟩
        · exact ⟨0, 0, by simp, by norm_num⟩
        · exact ⟨1, 0, by simp, by norm_num⟩
    rw [this]; norm_num
  have hM0_ge : (2 : ℝ) ≤ M0 := by
    have : (2 : ℝ) = (A0.card : ℝ) := by rw [hA0_card]; norm_num
    rw [this]
    exact (le_max_left _ _).trans (le_max_left _ _)
  by_contra hneg
  push Not at hneg
  have hpow_le : M0 ^ α ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hneg.le
  rw [hdiff0] at h0
  norm_num at h0
  linarith

lemma log_le_two_sqrt {u : ℝ} (hu : 0 < u) : Real.log u ≤ 2 * Real.sqrt u := by
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have h1 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log u = 2 * Real.log (Real.sqrt u) := by
    rw [Real.log_sqrt hu.le]; ring
  linarith

theorem twoLaw_entropy_lower_bound
    {m₁ m₂ : ℕ} {S₁ : Fin m₁ → ℤ × ℤ} {S₂ : Fin m₂ → ℤ × ℤ}
    {w₁ : Fin m₁ → ℕ} {w₂ : Fin m₂ → ℕ} {D_w c₁ c₂ : ℕ}
    (hDw : 0 < D_w) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hw₁_pos : ∀ i, 0 < w₁ i) (hw₂_pos : ∀ j, 0 < w₂ j)
    (hw₁_sum : ∑ i, w₁ i = D_w) (hw₂_sum : ∑ j, w₂ j = D_w)
    (hdiff₁_inj : Function.Injective (fun i => (S₁ i).1 - (S₁ i).2))
    (hdiff₂_inj : Function.Injective (fun j => (S₂ j).1 - (S₂ j).2))
    (hdiff₁_bd : ∀ i, |(S₁ i).1 - (S₁ i).2| ≤ 127)
    (hdiff₂_bd : ∀ j, |(S₂ j).1 - (S₂ j).2| ≤ 127)
    (PX₁ : PushforwardSpec m₁ S₁ w₁ (fun p => p.1))
    (PX₂ : PushforwardSpec m₂ S₂ w₂ (fun p => p.1))
    (PY₁ : PushforwardSpec m₁ S₁ w₁ (fun p => p.2))
    (PY₂ : PushforwardSpec m₂ S₂ w₂ (fun p => p.2))
    (PS₁ : PushforwardSpec m₁ S₁ w₁ (fun p => p.1 + p.2))
    (PS₂ : PushforwardSpec m₂ S₂ w₂ (fun p => p.1 + p.2))
    (P2₁ : PushforwardSpec m₁ S₁ w₁ (fun p => p.1 + 2 * p.2))
    (P2₂ : PushforwardSpec m₂ S₂ w₂ (fun p => p.1 + 2 * p.2))
    {α : ℝ} (hα : AdmissibleC3c α) :
    let p₁ : Fin m₁ → ℝ := fun i => (w₁ i : ℝ) / (D_w : ℝ)
    let p₂ : Fin m₂ → ℝ := fun j => (w₂ j : ℝ) / (D_w : ℝ)
    let Hnum := (c₁ : ℝ) * shannonEntropy p₁ + (c₂ : ℝ) * shannonEntropy p₂
    let HX := (c₁ : ℝ) * shannonEntropy (PX₁.prob D_w) + (c₂ : ℝ) * shannonEntropy (PX₂.prob D_w)
    let HY := (c₁ : ℝ) * shannonEntropy (PY₁.prob D_w) + (c₂ : ℝ) * shannonEntropy (PY₂.prob D_w)
    let HS := (c₁ : ℝ) * shannonEntropy (PS₁.prob D_w) + (c₂ : ℝ) * shannonEntropy (PS₂.prob D_w)
    let H2 := (c₁ : ℝ) * shannonEntropy (P2₁.prob D_w) + (c₂ : ℝ) * shannonEntropy (P2₂.prob D_w)
    let Hden := max (max HX HY) (max HS H2)
    Hnum ≤ α * Hden := by
  intro p₁ p₂ Hnum HX HY HS H2 Hden
  by_contra hlt
  push Not at hlt
  set ε : ℝ := Hnum - α * Hden
  have hε : 0 < ε := by linarith
  have hDw_pos : (0 : ℝ) < (D_w : ℝ) := Nat.cast_pos.mpr hDw
  set C_lin : ℝ := (((c₁ + c₂) * D_w + 1 : ℕ) : ℝ)
  set C_top : ℝ := (2 * (m₁ + m₂ : ℝ)) * Real.sqrt C_lin / (D_w : ℝ)
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((C_top / ε) ^ 2)
  set k_mul : ℕ := max 1 k₀
  have hk_pos : 0 < k_mul := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hk_real : (C_top / ε) ^ 2 < (k_mul : ℝ) :=
    lt_of_lt_of_le hk₀ (by exact_mod_cast le_max_right 1 k₀)
  let N₁ := k_mul * c₁ * D_w
  let N₂ := k_mul * c₂ * D_w
  let t₁ : Fin m₁ → ℕ := fun i => k_mul * c₁ * w₁ i
  let t₂ : Fin m₂ → ℕ := fun j => k_mul * c₂ * w₂ j
  let Ω := TypeClass N₁ t₁ ×ˢ TypeClass N₂ t₂
  let emb : (Fin N₁ → Fin m₁) × (Fin N₂ → Fin m₂) → ℝ × ℝ := fun ω =>
    ((encodeBase 256 (concatDigits (fun r => (S₁ (ω.1 r)).1) (fun r => (S₂ (ω.2 r)).1)) : ℝ),
     (encodeBase 256 (concatDigits (fun r => (S₁ (ω.1 r)).2) (fun r => (S₂ (ω.2 r)).2)) : ℝ))
  let G := Ω.image emb
  let A := G.image Prod.fst
  let B := G.image Prod.snd
  have hGsub : G ⊆ A ×ˢ B := by
    intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_image_of_mem Prod.snd hp⟩
  have hadm := hα A B G hGsub
  have hdiff_inj_Ω : Set.InjOn (fun ω => (emb ω).1 - (emb ω).2) (Ω : Set _) := by
    intro ω₁ _ ω₂ _ heq
    simp only [emb] at heq
    have hint : encodeBase 256 (concatDigits (fun r => (S₁ (ω₁.1 r)).1) (fun r => (S₂ (ω₁.2 r)).1)) -
        encodeBase 256 (concatDigits (fun r => (S₁ (ω₁.1 r)).2) (fun r => (S₂ (ω₁.2 r)).2)) =
        encodeBase 256 (concatDigits (fun r => (S₁ (ω₂.1 r)).1) (fun r => (S₂ (ω₂.2 r)).1)) -
        encodeBase 256 (concatDigits (fun r => (S₁ (ω₂.1 r)).2) (fun r => (S₂ (ω₂.2 r)).2)) := by
      exact_mod_cast heq
    rw [← encodeBase_sub, ← encodeBase_sub, ← concatDigits_sub, ← concatDigits_sub] at hint
    have hbd : ∀ r : Fin (N₁ + N₂),
        |concatDigits (fun i => (S₁ (ω₁.1 i)).1 - (S₁ (ω₁.1 i)).2)
            (fun j => (S₂ (ω₁.2 j)).1 - (S₂ (ω₁.2 j)).2) r -
         concatDigits (fun i => (S₁ (ω₂.1 i)).1 - (S₁ (ω₂.1 i)).2)
            (fun j => (S₂ (ω₂.2 j)).1 - (S₂ (ω₂.2 j)).2) r| < (256 : ℤ) := by
      intro r
      unfold concatDigits
      refine Fin.addCases (fun i => ?_) (fun j => ?_) r
      · simp only [Fin.append_left]
        have h1 := abs_le.mp (hdiff₁_bd (ω₁.1 i))
        have h2 := abs_le.mp (hdiff₁_bd (ω₂.1 i))
        rw [abs_lt]; constructor <;> linarith
      · simp only [Fin.append_right]
        have h1 := abs_le.mp (hdiff₂_bd (ω₁.2 j))
        have h2 := abs_le.mp (hdiff₂_bd (ω₂.2 j))
        rw [abs_lt]; constructor <;> linarith
    have hvec := encodeBase_injective (by norm_num : (0 : ℤ) < 256) hbd hint
    refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
    · have := congrFun hvec (Fin.castAdd N₂ r)
      simp only [concatDigits, Fin.append_left] at this
      exact hdiff₁_inj this
    · have := congrFun hvec (Fin.natAdd N₁ r)
      simp only [concatDigits, Fin.append_right] at this
      exact hdiff₂_inj this
  have hdiff_card : (G.image (fun p => p.1 - p.2)).card = (TypeClass N₁ t₁).card * (TypeClass N₂ t₂).card := by
    have hcomp : G.image (fun p => p.1 - p.2) = Ω.image (fun ω => (emb ω).1 - (emb ω).2) := by
      simp [G, Finset.image_image, Function.comp_def]
    rw [hcomp, Finset.card_image_of_injOn hdiff_inj_Ω]
    exact Finset.card_product _ _
  have hN₁_pos : 0 < N₁ := Nat.mul_pos (Nat.mul_pos hk_pos hc₁) hDw
  have hN₂_pos : 0 < N₂ := Nat.mul_pos (Nat.mul_pos hk_pos hc₂) hDw
  have ht₁_pos : ∀ i, 0 < t₁ i := fun i => Nat.mul_pos (Nat.mul_pos hk_pos hc₁) (hw₁_pos i)
  have ht₂_pos : ∀ j, 0 < t₂ j := fun j => Nat.mul_pos (Nat.mul_pos hk_pos hc₂) (hw₂_pos j)
  have ht₁_sum : ∑ i, t₁ i = N₁ := by simp [t₁, N₁, ← Finset.mul_sum, hw₁_sum]
  have ht₂_sum : ∑ j, t₂ j = N₂ := by simp [t₂, N₂, ← Finset.mul_sum, hw₂_sum]
  have hp₁_eq : (fun i : Fin m₁ => (t₁ i : ℝ) / (N₁ : ℝ)) = p₁ := by
    funext i
    simp only [t₁, N₁, p₁]
    push_cast
    have hk' : ((k_mul : ℝ) * (c₁ : ℝ)) ≠ 0 := by positivity
    field_simp [hk', hDw_pos.ne']
  have hp₂_eq : (fun j : Fin m₂ => (t₂ j : ℝ) / (N₂ : ℝ)) = p₂ := by
    funext j
    simp only [t₂, N₂, p₂]
    push_cast
    have hk' : ((k_mul : ℝ) * (c₂ : ℝ)) ≠ 0 := by positivity
    field_simp [hk', hDw_pos.ne']
  have hlow₁ := typeClass_card_ge_exp_entropy hN₁_pos ht₁_pos ht₁_sum
  have hlow₂ := typeClass_card_ge_exp_entropy hN₂_pos ht₂_pos ht₂_sum
  rw [hp₁_eq] at hlow₁
  rw [hp₂_eq] at hlow₂
  have hnum_low :
      ((((N₁ + 1 : ℝ) ^ m₁)⁻¹ * ((N₂ + 1 : ℝ) ^ m₂)⁻¹) *
        Real.exp ((N₁ : ℝ) * shannonEntropy p₁ + (N₂ : ℝ) * shannonEntropy p₂)) ≤
      ((G.image (fun p => p.1 - p.2)).card : ℝ) := by
    have hcast : (((TypeClass N₁ t₁).card * (TypeClass N₂ t₂).card : ℕ) : ℝ) =
        ((TypeClass N₁ t₁).card : ℝ) * ((TypeClass N₂ t₂).card : ℝ) := Nat.cast_mul _ _
    rw [hdiff_card, hcast, Real.exp_add]
    calc ((((N₁ + 1 : ℝ) ^ m₁)⁻¹ * ((N₂ + 1 : ℝ) ^ m₂)⁻¹) *
            (Real.exp ((N₁ : ℝ) * shannonEntropy p₁) * Real.exp ((N₂ : ℝ) * shannonEntropy p₂)))
        = (((N₁ + 1 : ℝ) ^ m₁)⁻¹ * Real.exp ((N₁ : ℝ) * shannonEntropy p₁)) *
          (((N₂ + 1 : ℝ) ^ m₂)⁻¹ * Real.exp ((N₂ : ℝ) * shannonEntropy p₂)) := by ring
      _ ≤ ((TypeClass N₁ t₁).card : ℝ) * ((TypeClass N₂ t₂).card : ℝ) :=
          mul_le_mul hlow₁ hlow₂ (by positivity) (Nat.cast_nonneg _)
  have hA_le : (A.card : ℝ) ≤ Real.exp ((k_mul : ℝ) * (D_w : ℝ) * HX) := by
    have h := twoLaw_linear_image_card_le hDw hc₁ hc₂ hk_pos hw₁_sum hw₂_sum
      (fun p => p.1) PX₁ PX₂ Prod.fst (fun _ _ => rfl)
    have heq : (N₁ : ℝ) * shannonEntropy (PX₁.prob D_w) + (N₂ : ℝ) * shannonEntropy (PX₂.prob D_w) =
        (k_mul : ℝ) * (D_w : ℝ) * HX := by
      simp only [N₁, N₂, HX]; push_cast; ring
    have h' : (A.card : ℝ) ≤ Real.exp ((N₁ : ℝ) * shannonEntropy (PX₁.prob D_w) +
        (N₂ : ℝ) * shannonEntropy (PX₂.prob D_w)) := h
    rwa [heq] at h'
  have hB_le : (B.card : ℝ) ≤ Real.exp ((k_mul : ℝ) * (D_w : ℝ) * HY) := by
    have h := twoLaw_linear_image_card_le hDw hc₁ hc₂ hk_pos hw₁_sum hw₂_sum
      (fun p => p.2) PY₁ PY₂ Prod.snd (fun _ _ => rfl)
    have heq : (N₁ : ℝ) * shannonEntropy (PY₁.prob D_w) + (N₂ : ℝ) * shannonEntropy (PY₂.prob D_w) =
        (k_mul : ℝ) * (D_w : ℝ) * HY := by
      simp only [N₁, N₂, HY]; push_cast; ring
    have h' : (B.card : ℝ) ≤ Real.exp ((N₁ : ℝ) * shannonEntropy (PY₁.prob D_w) +
        (N₂ : ℝ) * shannonEntropy (PY₂.prob D_w)) := h
    rwa [heq] at h'
  have hS_le : ((G.image (fun p => p.1 + p.2)).card : ℝ) ≤ Real.exp ((k_mul : ℝ) * (D_w : ℝ) * HS) := by
    have h := twoLaw_linear_image_card_le hDw hc₁ hc₂ hk_pos hw₁_sum hw₂_sum
      (fun p => p.1 + p.2) PS₁ PS₂ (fun p => p.1 + p.2)
      (fun x y => by rw [← Int.cast_add, ← encodeBase_add])
    have heq : (N₁ : ℝ) * shannonEntropy (PS₁.prob D_w) + (N₂ : ℝ) * shannonEntropy (PS₂.prob D_w) =
        (k_mul : ℝ) * (D_w : ℝ) * HS := by
      simp only [N₁, N₂, HS]; push_cast; ring
    have h' : ((G.image (fun p => p.1 + p.2)).card : ℝ) ≤
        Real.exp ((N₁ : ℝ) * shannonEntropy (PS₁.prob D_w) +
          (N₂ : ℝ) * shannonEntropy (PS₂.prob D_w)) := h
    rwa [heq] at h'
  have h2_le : ((G.image (fun p => p.1 + 2 * p.2)).card : ℝ) ≤ Real.exp ((k_mul : ℝ) * (D_w : ℝ) * H2) := by
    have h := twoLaw_linear_image_card_le hDw hc₁ hc₂ hk_pos hw₁_sum hw₂_sum
      (fun p => p.1 + 2 * p.2) P2₁ P2₂ (fun p => p.1 + 2 * p.2)
      (fun x y => by
        have h2y : (2 : ℝ) * (encodeBase 256 y : ℝ) = (encodeBase 256 (fun r => 2 * y r) : ℝ) := by
          rw [encodeBase_smul]; push_cast; rfl
        rw [h2y, ← Int.cast_add, ← encodeBase_add])
    have heq : (N₁ : ℝ) * shannonEntropy (P2₁.prob D_w) + (N₂ : ℝ) * shannonEntropy (P2₂.prob D_w) =
        (k_mul : ℝ) * (D_w : ℝ) * H2 := by
      simp only [N₁, N₂, H2]; push_cast; ring
    have h' : ((G.image (fun p => p.1 + 2 * p.2)).card : ℝ) ≤
        Real.exp ((N₁ : ℝ) * shannonEntropy (P2₁.prob D_w) +
          (N₂ : ℝ) * shannonEntropy (P2₂.prob D_w)) := h
    rwa [heq] at h'
  set M : ℝ :=
    max (max (A.card : ℝ) (B.card : ℝ))
      (max ((G.image (fun p => p.1 + p.2)).card : ℝ)
           ((G.image (fun p => p.1 + 2 * p.2)).card : ℝ))
  have hkDw_pos : (0 : ℝ) < (k_mul : ℝ) * (D_w : ℝ) := by positivity
  have hM_le : M ≤ Real.exp ((k_mul : ℝ) * (D_w : ℝ) * Hden) := by
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · exact hA_le.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_left _ _)) hkDw_pos.le))
    · exact hB_le.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_left _ _)) hkDw_pos.le))
    · exact hS_le.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hkDw_pos.le))
    · exact h2_le.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) hkDw_pos.le))
  have hnum_pos : (0 : ℝ) < ((G.image (fun p => p.1 - p.2)).card : ℝ) :=
    lt_of_lt_of_le (by positivity) hnum_low
  have hG_ne : G.Nonempty := by
    have hpos_nat : 0 < (G.image (fun p => p.1 - p.2)).card := by exact_mod_cast hnum_pos
    rcases Finset.card_pos.mp hpos_nat with ⟨_, hy⟩
    rcases Finset.mem_image.mp hy with ⟨p, hp, _⟩
    exact ⟨p, hp⟩
  have hA_pos : (1 : ℝ) ≤ (A.card : ℝ) := by
    have : 1 ≤ A.card := Finset.one_le_card.mpr (hG_ne.image Prod.fst)
    exact_mod_cast this
  have hM_ge1 : (1 : ℝ) ≤ M := hA_pos.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hlog_lhs : Real.log ((((N₁ + 1 : ℝ) ^ m₁)⁻¹ * ((N₂ + 1 : ℝ) ^ m₂)⁻¹) *
        Real.exp ((N₁ : ℝ) * shannonEntropy p₁ + (N₂ : ℝ) * shannonEntropy p₂)) ≤
      Real.log (M ^ α) := by
    exact Real.log_le_log (by positivity) (hnum_low.trans hadm)
  rw [Real.log_rpow (lt_of_lt_of_le zero_lt_one hM_ge1)] at hlog_lhs
  have hHden_nonneg : 0 ≤ Hden := by
    have hHX : 0 ≤ HX := by
      have h1 : 0 ≤ shannonEntropy (PX₁.prob D_w) := by
        unfold shannonEntropy
        rw [neg_nonneg]
        refine Finset.sum_nonpos fun j _ => ?_
        have hp_le1 : PX₁.prob D_w j ≤ 1 := by
          unfold PushforwardSpec.prob
          rw [div_le_one hDw_pos]
          have hle : PX₁.weights j ≤ ∑ j', PX₁.weights j' :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          rw [PX₁.sum_weights, hw₁_sum] at hle
          exact_mod_cast hle
        exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Nat.cast_nonneg _) hDw_pos.le)
          (Real.log_nonpos (div_nonneg (Nat.cast_nonneg _) hDw_pos.le) hp_le1)
      have h2 : 0 ≤ shannonEntropy (PX₂.prob D_w) := by
        unfold shannonEntropy
        rw [neg_nonneg]
        refine Finset.sum_nonpos fun j _ => ?_
        have hp_le1 : PX₂.prob D_w j ≤ 1 := by
          unfold PushforwardSpec.prob
          rw [div_le_one hDw_pos]
          have hle : PX₂.weights j ≤ ∑ j', PX₂.weights j' :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          rw [PX₂.sum_weights, hw₂_sum] at hle
          exact_mod_cast hle
        exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Nat.cast_nonneg _) hDw_pos.le)
          (Real.log_nonpos (div_nonneg (Nat.cast_nonneg _) hDw_pos.le) hp_le1)
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) h1) (mul_nonneg (Nat.cast_nonneg _) h2)
    exact hHX.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hlogM_nonneg : 0 ≤ Real.log M := Real.log_nonneg hM_ge1
  have hlogM_le : Real.log M ≤ (k_mul : ℝ) * (D_w : ℝ) * Hden := by
    rw [← Real.log_exp ((k_mul : ℝ) * (D_w : ℝ) * Hden)]
    exact Real.log_le_log (lt_of_lt_of_le zero_lt_one hM_ge1) hM_le
  have hα_nonneg : 0 ≤ α := admissible_nonneg hα
  have hrhs_le : α * Real.log M ≤ α * ((k_mul : ℝ) * (D_w : ℝ) * Hden) :=
    mul_le_mul_of_nonneg_left hlogM_le hα_nonneg
  have hlog_combined :
      Real.log ((((N₁ + 1 : ℝ) ^ m₁)⁻¹ * ((N₂ + 1 : ℝ) ^ m₂)⁻¹) *
        Real.exp ((N₁ : ℝ) * shannonEntropy p₁ + (N₂ : ℝ) * shannonEntropy p₂)) ≤
      α * ((k_mul : ℝ) * (D_w : ℝ) * Hden) :=
    hlog_lhs.trans hrhs_le
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_inv, Real.log_inv, Real.log_pow, Real.log_pow, Real.log_exp] at hlog_combined
  have hN_sum_eq : (N₁ : ℝ) * shannonEntropy p₁ + (N₂ : ℝ) * shannonEntropy p₂ =
      (k_mul : ℝ) * (D_w : ℝ) * Hnum := by
    simp only [N₁, N₂, Hnum]; push_cast; ring
  rw [hN_sum_eq] at hlog_combined
  have hN₁_le : (N₁ + 1 : ℝ) ≤ (k_mul : ℝ) * C_lin := by
    have h1 : N₁ + 1 ≤ k_mul * ((c₁ + c₂) * D_w + 1) := by
      calc N₁ + 1 = k_mul * (c₁ * D_w) + 1 := by simp only [N₁]; ring
        _ ≤ k_mul * ((c₁ + c₂) * D_w) + k_mul :=
            Nat.add_le_add (Nat.mul_le_mul_left k_mul (Nat.mul_le_mul_right D_w (Nat.le_add_right c₁ c₂))) hk_pos
        _ = k_mul * ((c₁ + c₂) * D_w + 1) := by ring
    have h1r : ((N₁ + 1 : ℕ) : ℝ) ≤ ((k_mul * ((c₁ + c₂) * D_w + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    simpa [C_lin, Nat.cast_add, Nat.cast_mul] using h1r
  have hN₂_le : (N₂ + 1 : ℝ) ≤ (k_mul : ℝ) * C_lin := by
    have h2 : N₂ + 1 ≤ k_mul * ((c₁ + c₂) * D_w + 1) := by
      calc N₂ + 1 = k_mul * (c₂ * D_w) + 1 := by simp only [N₂]; ring
        _ ≤ k_mul * ((c₁ + c₂) * D_w) + k_mul :=
            Nat.add_le_add (Nat.mul_le_mul_left k_mul (Nat.mul_le_mul_right D_w (Nat.le_add_left c₂ c₁))) hk_pos
        _ = k_mul * ((c₁ + c₂) * D_w + 1) := by ring
    have h2r : ((N₂ + 1 : ℕ) : ℝ) ≤ ((k_mul * ((c₁ + c₂) * D_w + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    simpa [C_lin, Nat.cast_add, Nat.cast_mul] using h2r
  have hlogN₁ : Real.log (N₁ + 1 : ℝ) ≤ 2 * Real.sqrt ((k_mul : ℝ) * C_lin) :=
    (Real.log_le_log (by positivity) hN₁_le).trans (log_le_two_sqrt (by positivity))
  have hlogN₂ : Real.log (N₂ + 1 : ℝ) ≤ 2 * Real.sqrt ((k_mul : ℝ) * C_lin) :=
    (Real.log_le_log (by positivity) hN₂_le).trans (log_le_two_sqrt (by positivity))
  have hslack_le : (m₁ : ℝ) * Real.log (N₁ + 1 : ℝ) + (m₂ : ℝ) * Real.log (N₂ + 1 : ℝ) ≤
      (2 * (m₁ + m₂ : ℝ)) * Real.sqrt ((k_mul : ℝ) * C_lin) := by
    have h1 := mul_le_mul_of_nonneg_left hlogN₁ (Nat.cast_nonneg m₁)
    have h2 := mul_le_mul_of_nonneg_left hlogN₂ (Nat.cast_nonneg m₂)
    linarith
  have hε_bound : (k_mul : ℝ) * (D_w : ℝ) * ε ≤
      (2 * (m₁ + m₂ : ℝ)) * Real.sqrt ((k_mul : ℝ) * C_lin) := by
    have : (k_mul : ℝ) * (D_w : ℝ) * ε =
        (k_mul : ℝ) * (D_w : ℝ) * Hnum - α * ((k_mul : ℝ) * (D_w : ℝ) * Hden) := by
      simp only [ε]; ring
    linarith
  have hsqrt_k_pos : 0 < Real.sqrt (k_mul : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk_pos)
  have hsqrt_mul : Real.sqrt ((k_mul : ℝ) * C_lin) = Real.sqrt (k_mul : ℝ) * Real.sqrt C_lin :=
    Real.sqrt_mul (Nat.cast_nonneg _) _
  rw [hsqrt_mul] at hε_bound
  have hCtop_ge : Real.sqrt (k_mul : ℝ) ≤ C_top / ε := by
    rw [le_div_iff₀ hε]
    have hmul : (Real.sqrt (k_mul : ℝ) * ε) * (Real.sqrt (k_mul : ℝ) * (D_w : ℝ)) ≤
        C_top * (Real.sqrt (k_mul : ℝ) * (D_w : ℝ)) := by
      have hlhs : (Real.sqrt (k_mul : ℝ) * ε) * (Real.sqrt (k_mul : ℝ) * (D_w : ℝ)) =
          (k_mul : ℝ) * (D_w : ℝ) * ε := by
        calc (Real.sqrt (k_mul : ℝ) * ε) * (Real.sqrt (k_mul : ℝ) * (D_w : ℝ))
            = (Real.sqrt (k_mul : ℝ) * Real.sqrt (k_mul : ℝ)) * (D_w : ℝ) * ε := by ring
          _ = (k_mul : ℝ) * (D_w : ℝ) * ε := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
      have hrhs : C_top * (Real.sqrt (k_mul : ℝ) * (D_w : ℝ)) =
          (2 * (m₁ + m₂ : ℝ)) * (Real.sqrt (k_mul : ℝ) * Real.sqrt C_lin) := by
        simp only [C_top]; field_simp [hDw_pos.ne']
      rw [hlhs, hrhs]
      exact hε_bound
    exact le_of_mul_le_mul_right hmul (mul_pos hsqrt_k_pos hDw_pos)
  have hsq : (k_mul : ℝ) ≤ (C_top / ε) ^ 2 := by
    have := mul_self_le_mul_self hsqrt_k_pos.le hCtop_ge
    rwa [Real.mul_self_sqrt (Nat.cast_nonneg _), ← sq] at this
  linarith

end C3c
