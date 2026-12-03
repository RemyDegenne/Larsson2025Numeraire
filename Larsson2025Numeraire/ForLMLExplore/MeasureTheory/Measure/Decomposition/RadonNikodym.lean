/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Statlib.ForMathlib.MeasureTheory.Measure.Decomposition.IntegralRPowRNDeriv

/-!
# Symmetry of the affinity of order `a`

For σ-finite measures `μ` and `ν` and `a ∈ (0, 1)`, the affinity of order `a` between `μ` and
`ν`, `∫⁻ (dμ/dν) ^ a dν`, is also `∫⁻ (dν/dμ) ^ (1 - a) dμ`: both are the integral of
`p ^ a q ^ (1 - a)` with respect to `μ + ν`, for the densities `p` and `q` of `μ` and `ν` with
respect to `μ + ν`. This is the `ℝ≥0∞`-valued form of Statlib's
`MeasureTheory.integral_rpow_rnDeriv_symm`, with no integrability condition.

## Main statements

* `MeasureTheory.Measure.lintegral_rpow_rnDeriv_symm`: for `a ∈ (0, 1)`,
  `∫⁻ (dμ/dν) ^ a dν = ∫⁻ (dν/dμ) ^ (1 - a) dμ`.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} {mα : MeasurableSpace α} {μ ν : Measure α}

/-- **Symmetry of the affinity**: for σ-finite measures `μ` and `ν` and `a ∈ (0, 1)`,
`∫⁻ (dμ/dν) ^ a dν = ∫⁻ (dν/dμ) ^ (1 - a) dμ`. -/
lemma lintegral_rpow_rnDeriv_symm [SigmaFinite μ] [SigmaFinite ν] {a : ℝ} (ha₀ : 0 < a)
    (ha₁ : a < 1) :
    ∫⁻ x, μ.rnDeriv ν x ^ a ∂ν = ∫⁻ x, ν.rnDeriv μ x ^ (1 - a) ∂μ := by
  rw [← lintegral_rpow_rnDeriv_add_mul_rpow_rnDeriv_add ha₀.le ha₁,
    ← lintegral_rpow_rnDeriv_add_mul_rpow_rnDeriv_add (μ := ν) (ν := μ) (by linarith)
      (by linarith), sub_sub_cancel, add_comm ν μ]
  simp_rw [mul_comm]

end MeasureTheory.Measure
