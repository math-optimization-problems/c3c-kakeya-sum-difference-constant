module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Prod

@[expose] public section

namespace C3c

def AdmissibleC3c (α : ℝ) : Prop :=
  ∀ (A B : Finset ℝ) (G : Finset (ℝ × ℝ)), G ⊆ A ×ˢ B →
    ((G.image (fun p => p.1 - p.2)).card : ℝ) ≤
      (max (max (A.card : ℝ) (B.card : ℝ))
        (max ((G.image (fun p => p.1 + p.2)).card : ℝ)
             ((G.image (fun p => p.1 + 2 * p.2)).card : ℝ))) ^ α

noncomputable def C_3c : ℝ :=
  sInf {α : ℝ | AdmissibleC3c α}

theorem admissible_two : AdmissibleC3c 2 := by
  intro A B G hG
  set M : ℝ :=
    max (max (A.card : ℝ) (B.card : ℝ))
      (max ((G.image (fun p => p.1 + p.2)).card : ℝ)
           ((G.image (fun p => p.1 + 2 * p.2)).card : ℝ))
  have hA : (A.card : ℝ) ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hB : (B.card : ℝ) ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_trans (Nat.cast_nonneg _) hA
  have hcard : (G.image (fun p => p.1 - p.2)).card ≤ A.card * B.card := by
    calc (G.image (fun p => p.1 - p.2)).card
        ≤ G.card := Finset.card_image_le
      _ ≤ (A ×ˢ B).card := Finset.card_le_card hG
      _ = A.card * B.card := Finset.card_product A B
  calc ((G.image (fun p => p.1 - p.2)).card : ℝ)
      ≤ ((A.card * B.card : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (A.card : ℝ) * (B.card : ℝ) := by push_cast; rfl
    _ ≤ M * M := mul_le_mul hA hB (Nat.cast_nonneg _) hM0
    _ = M ^ (2 : ℕ) := (sq M).symm
    _ = M ^ (2 : ℝ) := (Real.rpow_two M).symm

theorem admissible_nonempty : {α : ℝ | AdmissibleC3c α}.Nonempty :=
  ⟨2, admissible_two⟩

end C3c
