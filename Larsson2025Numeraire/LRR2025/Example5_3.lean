/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Larsson2025Numeraire.ForLMLExplore.EValues.SubGaussian.Numeraire

/-!
# §5.3: sub-Gaussian with nonpositive mean

The null is the set of the `1`-sub-Gaussian laws on the line with nonpositive mean, the
probability measures `P` with `E_P[exp (λ Z - λ ^ 2 / 2)] ≤ 1` for every `λ ≥ 0`, LMLExplore's
`oneSidedSubgaussianNull 1`; the alternative is `𝒩(μ, 1)` with `μ > 0`. The numeraire is
`exp (μ Z - μ ^ 2 / 2)` and the reverse information projection is `𝒩(0, 1)` [LRR25, §5.3]. The
library statements `ProbabilityTheory.isNumeraire_oneSidedSubgaussianNull_gaussianReal` and
`ProbabilityTheory.ripr_oneSidedSubgaussianNull_gaussianReal` hold for every variance proxy
`σ2 ≠ 0` and `μ ≥ 0`, the generalization that the paper mentions.

## Main statements

* `Larsson2025Numeraire.example_5_3`: [LRR25, §5.3].

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace Larsson2025Numeraire

/-- **§5.3** [LRR25, §5.3]. For `μ > 0`, the numeraire of the `1`-sub-Gaussian laws with
nonpositive mean under `𝒩(μ, 1)` is `x ↦ exp (μ x - μ ^ 2 / 2)`, and the reverse information
projection is `𝒩(0, 1)`. The proof does not use `μ ≠ 0`. -/
lemma example_5_3 {μ : ℝ} (hμ : 0 ≤ μ) :
    IsNumeraire (fun x ↦ ENNReal.ofReal (exp (μ * x - μ ^ 2 / 2))) (oneSidedSubgaussianNull 1)
        (gaussianReal μ 1) ∧
      ripr (gaussianReal μ 1) (oneSidedSubgaussianNull 1) = gaussianReal 0 1 := by
  have h := isNumeraire_oneSidedSubgaussianNull_gaussianReal one_ne_zero hμ
  simp only [NNReal.coe_one, div_one, mul_one] at h
  exact ⟨h, ripr_oneSidedSubgaussianNull_gaussianReal one_ne_zero hμ⟩

end Larsson2025Numeraire
