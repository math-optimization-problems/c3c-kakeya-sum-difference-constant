# Certified Lower Bound for the 4-Slope Kakeya-Type Sum-Difference Constant (`C_3c`)

This repository contains a self-contained Lean 4.36.0 (`Mathlib v4.36.0`) formalization using only the three standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`), establishing the lower bound:

$$C_{3c} \ge \frac{1674894211307116230216890805426777323506003416731903160369684874963856306055094114}{10^{81}} = 1.674894211307116230216890805426777323506003416731903160369684874963856306055094114$$

for the 4-slope Kakeya-type sum-difference constant `C_3c = SD({0, 1, 2, infinity}; -1)` (`teorth/optimizationproblems` constant `3c`). This certified lower bound strictly exceeds the prior published 64-digit base-256 two-law lower bound by Manvir Jaswal / Nakul Tiruviluamala (`1.6748942113071162302168908054267773235060034167319031603696848749*`) by at least `8.0680e-66` (that prior figure is cited strictly as a published lower bound, not as a support-restricted optimality ceiling).

## Relationship to Prior Work

- **Carried forward / adapted:** The two-law entropy construction framework introduced by Manvir Jaswal (`teorth/optimizationproblems` PR #221, base-55) and extended to the base-256 signed-digit (`|x - y| <= 127`) two-law reduction by Nakul Tiruviluamala (`theslyprofessor/kakeya-4slope-c3c`, `81x79` support).
- **Developed independently here:** A new, larger `85 + 89`-point centrally symmetric exact rational witness over denominator `10^110` (`WitnessCert.lean`, `max|L| = 45 <= 127`), together with a self-contained Lean 4.36.0 formalization comprising Stirling-free finite multinomial typicality bounds (`MultinomialTypicality.lean`), the base-256 signed-digit injectivity and product type-class theorem (`Base256Construction.lean`), and a 288-bit fixed-point 54-term Taylor Horner certifier backed by Mathlib's `Real.exp_bound` (`ExpHorner.lean`). No prior Lean code or rational witness vector is copied.

## Package Layout

- `lower-bound-lean/Challenge.lean`: Exact combinatorial definition of `AdmissibleC3c` and `C_3c`, plus the target theorem statement `C3c.c3c_kakeya_sum_difference_lower_bound`.
- `lower-bound-lean/C3c/Defs.lean`: Admissibility definition and trivial upper bound `AdmissibleC3c 2`.
- `lower-bound-lean/C3c/MultinomialTypicality.lean`: Stirling-free finite multinomial upper and lower cardinality bounds for type classes.
- `lower-bound-lean/C3c/Base256Construction.lean`: Base-256 signed-digit injectivity (`|x - y| <= 127`) and the two-law product type-class entropy lower bound theorem.
- `lower-bound-lean/C3c/ExpHorner.lean`: 288-bit fixed-point 54-term Taylor Horner certifier for `Real.exp` and `Real.log`, proved sound via `Real.exp_bound`.
- `lower-bound-lean/C3c/WitnessCert.lean`: Centrally symmetric, `x - y`-injective `85 + 89`-point exact rational two-law witness over denominator `10^110` (`max|L| = 45 <= 127`) verified directly in the Lean kernel.
- `lower-bound-lean/C3c/MainProof.lean` & `lower-bound-lean/Solution.lean`: Final theorem assembly.
- `lower-bound-lean/AxiomAudit.lean`: Axiom audit (`[propext, Classical.choice, Quot.sound]` only).

## Build

```bash
cd lower-bound-lean
lake build
```
