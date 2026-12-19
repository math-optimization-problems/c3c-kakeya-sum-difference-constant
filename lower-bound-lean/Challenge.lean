module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Prod

/-!
# Certified Lower Bound for the 4-Slope Kakeya-Type Sum-Difference Constant (`C_3c`)

States the combinatorial admissibility predicate `C3c.AdmissibleC3c`, the constant
`C3c.C_3c = SD({0, 1, 2, infinity}; -1)` (`teorth/optimizationproblems` constant `3c`),
and the target lower bound theorem `C3c.c3c_kakeya_sum_difference_lower_bound`.
-/

@[expose] public section

namespace C3c

/-- `AdmissibleC3c α` holds iff for all finite subsets `A, B ⊆ ℝ` and every `G ⊆ A × B`,
`|A -_G B| ≤ max(|A|, |B|, |A +_G B|, |A +_G 2B|)^α`. -/
def AdmissibleC3c (α : ℝ) : Prop :=
  ∀ (A B : Finset ℝ) (G : Finset (ℝ × ℝ)), G ⊆ A ×ˢ B →
    ((G.image (fun p => p.1 - p.2)).card : ℝ) ≤
      (max (max (A.card : ℝ) (B.card : ℝ))
        (max ((G.image (fun p => p.1 + p.2)).card : ℝ)
             ((G.image (fun p => p.1 + 2 * p.2)).card : ℝ))) ^ α

/-- The 4-slope Kakeya-type sum-difference constant `C_{3c} = SD({0, 1, 2, ∞}; -1)`:
the least exponent `α` satisfying `AdmissibleC3c α`. -/
noncomputable def C_3c : ℝ :=
  sInf {α : ℝ | AdmissibleC3c α}

/-- Certified lower bound for the 4-slope Kakeya-type sum-difference constant:
`C_{3c} ≥ 1674894211307116230216890805426777323506003416731903160369684874963856306055094114 / 10^81 > 1674894211307116230216890805426777323506003416731903160369684874963856306055094113 / 10^81`. -/
theorem c3c_kakeya_sum_difference_lower_bound :
    BddBelow {α : ℝ | AdmissibleC3c α} ∧
    {α : ℝ | AdmissibleC3c α}.Nonempty ∧
    (1674894211307116230216890805426777323506003416731903160369684874963856306055094114 : ℝ) / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000 ≤ C_3c ∧
    (1674894211307116230216890805426777323506003416731903160369684874963856306055094113 : ℝ) / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000 < C_3c := by
  sorry

end C3c
