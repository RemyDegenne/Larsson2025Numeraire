/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.Numeraire

/-!
# The numeraire as a ratio of densities

Let `Q` be a probability measure with density `q` with respect to a measure `ν`, and let
`ν.withDensity r` be a member of the effective null of a null `S` of measures of mass at most `1`,
with `r` positive `Q`-almost surely. If the ratio `q / r` is an e-variable for `S`, then it is the
numeraire of `S` under `Q`, and the reverse information projection of `Q` on `S` has density `r`
on `{q ≠ 0}` and `0` elsewhere. This is the form in which [LRR25] identifies the numeraire in the
examples of its §5: a candidate reverse information projection `p*` is guessed, and the numeraire
`q / p*` is checked to be an e-variable. Unlike the dominated criterion
`ProbabilityTheory.isNumeraire_div_rnDeriv_iff` [LRR25, Theorem 4.7], the members of `S` need not
have densities with respect to `ν`, and `q / r` is a given function rather than a ratio of
Radon-Nikodym derivatives.

## Main statements

* `ProbabilityTheory.isNumeraire_div_of_withDensity_mem_effectiveSet`: `q / r` is the numeraire.
* `ProbabilityTheory.ripr_eq_withDensity_indicator`: the reverse information projection has
  density `r` on `{q ≠ 0}`.

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4, Theorem 4.1 and §5.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Set (Measure Ω)} {Q ν : Measure Ω}
  {q r : Ω → ℝ≥0∞}

/-- Under a probability measure `Q = ν.withDensity q`, the density `q` is almost surely positive
and finite. -/
lemma ae_ne_zero_ne_top_of_eq_withDensity [IsProbabilityMeasure Q] (hq : Measurable q)
    (hQ : Q = ν.withDensity q) : ∀ᵐ ω ∂Q, q ω ≠ 0 ∧ q ω ≠ ∞ := by
  have h_top : ∀ᵐ ω ∂ν, q ω ≠ ∞ := by
    refine ae_lt_top hq ?_ |>.mono fun ω hω ↦ hω.ne
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hQ, measure_univ]
    exact ENNReal.one_ne_top
  have h_zero : ∀ᵐ ω ∂Q, q ω ≠ 0 := by
    rw [hQ, ae_withDensity_iff hq]
    exact ae_of_all _ fun ω h h₀ ↦ h h₀
  filter_upwards [h_zero, (hQ ▸ withDensity_absolutelyContinuous ν q).ae_le h_top] with ω h₀ h₁
  exact ⟨h₀, h₁⟩

/-- Pointwise bound behind the criterion for densities: `q * (q / r)⁻¹ ≤ r` for a finite `q`. -/
lemma mul_inv_div_le {a b : ℝ≥0∞} (ha : a ≠ ∞) : a * (a / b)⁻¹ ≤ b := by
  rcases eq_or_ne a 0 with rfl | ha₀
  · simp
  rw [ENNReal.inv_div (Or.inr ha) (Or.inr ha₀)]
  exact ENNReal.mul_div_le

/-- **A ratio of densities against a member of the effective null is the numeraire.** Let `Q` be
a probability measure with density `q` with respect to `ν`, and `ν.withDensity r` a member of the
effective null of a null `S` of measures of mass at most `1`, with `r` positive `Q`-almost surely.
If `q / r` is an e-variable for `S`, it is the numeraire of `S` under `Q`. -/
lemma isNumeraire_div_of_withDensity_mem_effectiveSet [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hq : Measurable q) (hr : Measurable r)
    (hQ : Q = ν.withDensity q) (hR : ν.withDensity r ∈ effectiveSet S)
    (hr_pos : ∀ᵐ ω ∂Q, r ω ≠ 0) (hX : IsEVar (fun ω ↦ q ω / r ω) S) :
    IsNumeraire (fun ω ↦ q ω / r ω) S Q := by
  have : IsFiniteMeasure (ν.withDensity r) := isFiniteMeasure_of_mem_effectiveSet hS hR
  have hQν : Q ≪ ν := hQ ▸ withDensity_absolutelyContinuous ν q
  -- `r` is finite `ν`-almost everywhere, since `ν.withDensity r` is a finite measure
  have hr_top : ∀ᵐ ω ∂ν, r ω ≠ ∞ := by
    refine ae_lt_top hr ?_ |>.mono fun ω hω ↦ hω.ne
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
    exact measure_ne_top _ _
  have hq_top : ∀ᵐ ω ∂ν, q ω ≠ ∞ := by
    refine ae_lt_top hq ?_ |>.mono fun ω hω ↦ hω.ne
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hQ, measure_univ]
    exact ENNReal.one_ne_top
  have h_fsupport : Q (fun ω ↦ q ω / r ω).fsupport = 1 := by
    rw [← measure_univ (μ := Q)]
    refine measure_fsupport_eq_measure_univ ?_ ?_
    · filter_upwards [ae_ne_zero_ne_top_of_eq_withDensity hq hQ, hr_pos] with ω hω hr₀
      exact ENNReal.div_ne_top hω.2 hr₀
    · filter_upwards [ae_ne_zero_ne_top_of_eq_withDensity hq hQ, hQν.ae_le hr_top] with ω hω hrω
      exact ENNReal.div_ne_zero.mpr ⟨hω.1, hrω⟩
  refine isNumeraire_of_smul_withDensity_inv_le hX hR ?_
  rw [h_fsupport, inv_one, one_smul, hQ, ← withDensity_mul _ hq (by fun_prop)]
  refine withDensity_mono ?_
  filter_upwards [hq_top] with ω hω
  exact mul_inv_div_le hω

/-- **The reverse information projection of a ratio of densities.** Under the hypotheses of
`isNumeraire_div_of_withDensity_mem_effectiveSet`, the reverse information projection of `Q` on
`S` has density `r` on `{q ≠ 0}` and `0` elsewhere with respect to `ν`. -/
lemma ripr_eq_withDensity_indicator [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hq : Measurable q) (hr : Measurable r)
    (hQ : Q = ν.withDensity q) (hR : ν.withDensity r ∈ effectiveSet S)
    (hr_pos : ∀ᵐ ω ∂Q, r ω ≠ 0) (hX : IsEVar (fun ω ↦ q ω / r ω) S) :
    ripr Q S = ν.withDensity ({ω | q ω ≠ 0}.indicator r) := by
  rw [(isNumeraire_div_of_withDensity_mem_effectiveSet hS hq hr hQ hR hr_pos hX).ripr_eq hS,
    hQ, ← withDensity_mul _ hq (by fun_prop)]
  refine withDensity_congr_ae ?_
  have hq_top : ∀ᵐ ω ∂ν, q ω ≠ ∞ := by
    refine ae_lt_top hq ?_ |>.mono fun ω hω ↦ hω.ne
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hQ, measure_univ]
    exact ENNReal.one_ne_top
  filter_upwards [hq_top] with ω hω
  rcases eq_or_ne (q ω) 0 with h₀ | h₀
  · simp [h₀]
  rw [indicator_of_mem (by exact h₀), Pi.mul_apply, ENNReal.inv_div (Or.inr hω) (Or.inr h₀),
    ENNReal.mul_div_cancel h₀ hω]

end ProbabilityTheory
