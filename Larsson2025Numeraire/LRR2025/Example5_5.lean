/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Larsson2025Numeraire.ForLMLExplore.EValues.Numeraire.ExponentialFamily

/-!
# §5.5: an exponential family with a one-dimensional sufficient statistic

The laws `p_θ = exp (θ T - A(θ))` of a one-parameter exponential family with respect to a
reference measure `μ` are LMLExplore's `μ.expFamily T θ`, with log-partition function
`A = cgf T μ` and natural parameters `θ ∈ integrableExpSet T μ`. For a null
`{p_θ : θ ∈ Θ₀}` whose set of parameters `Θ₀` has a least element `θ*`, and the alternative
`p_θ₁` with `θ₁ < θ*`, the reverse information projection is `p_θ*` and the numeraire is the
likelihood ratio `p_θ₁ / p_θ* = exp ((θ₁ - θ*) T - A(θ₁) + A(θ*))` [LRR25, §5.5]. The paper
assumes `A` convex and differentiable and `Θ₀` closed: `A` is always convex
(`ProbabilityTheory.convexOn_cgf`), and neither the differentiability nor the closedness is used.

## Main statements

* `Larsson2025Numeraire.example_5_5`: [LRR25, §5.5].

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace Larsson2025Numeraire

/-- **§5.5** [LRR25, §5.5]. Let `μ` be a nonzero s-finite measure, `T` a measurable statistic,
`Θ₀` a set of natural parameters of the exponential family of `μ` and `T` with least element
`θ*`, and `θ₁ < θ*` a natural parameter. The reverse information projection of `p_θ₁` on
`{p_θ : θ ∈ Θ₀}` is `p_θ*`, and the numeraire is `exp ((θ₁ - θ*) T - A(θ₁) + A(θ*))`, with
`A = cgf T μ` the log-partition function. The proof does not use `θ₁ ≠ θ*`. -/
lemma example_5_5 {Z : Type*} {mZ : MeasurableSpace Z} {μ : Measure Z} [SFinite μ] [NeZero μ]
    {T : Z → ℝ} (hT : Measurable T) {Θ₀ : Set ℝ} (hΘ₀ : Θ₀ ⊆ integrableExpSet T μ) {θstar θ₁ : ℝ}
    (hθ : IsLeast Θ₀ θstar) (hθ₁ : θ₁ ∈ integrableExpSet T μ) (hθ₁θ : θ₁ ≤ θstar) :
    ripr (μ.expFamily T θ₁) (μ.expFamily T '' Θ₀) = μ.expFamily T θstar ∧
      IsNumeraire (fun z ↦ ENNReal.ofReal (exp ((θ₁ - θstar) * T z - cgf T μ θ₁ + cgf T μ θstar)))
        (μ.expFamily T '' Θ₀) (μ.expFamily T θ₁) :=
  ⟨ripr_expFamily_image hT hΘ₀ hθ hθ₁ hθ₁θ, isNumeraire_expFamily_image hT hΘ₀ hθ hθ₁ hθ₁θ⟩

end Larsson2025Numeraire
