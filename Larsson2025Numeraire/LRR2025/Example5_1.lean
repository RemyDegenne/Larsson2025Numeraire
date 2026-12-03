/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Larsson2025Numeraire.ForLMLExplore.EValues.Numeraire.Involution
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# §5.1: a parametric null

The null is the pair of Gaussian laws `𝒩(1, 1)` and `𝒩(-1, 1)`, with densities `p₁` and `p₂`, and
the alternative `Q` is symmetric with a Lebesgue density `q`. The numeraire is
`2 q / (p₁ + p₂)`, and the reverse information projection has density `(p₁ + p₂) / 2` on
`{q > 0}`; for the standard Cauchy alternative of [LRR25, §5.1], whose density is positive, the
reverse information projection is the mixture `(𝒩(1, 1) + 𝒩(-1, 1)) / 2` [LRR25, §5.1]. Since
`p₂(z) = p₁(-z)`, this is the numeraire of a pair of laws exchanged by the reflection `z ↦ -z`
(`ProbabilityTheory.isNumeraire_pair_map`).

## Main statements

* `Larsson2025Numeraire.example_5_1`: [LRR25, §5.1], for a symmetric alternative with a density.
* `Larsson2025Numeraire.example_5_1_cauchy`: [LRR25, (5.1)], for the standard Cauchy alternative.

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Larsson2025Numeraire

/-- The Gaussian density reflected: `p_μ(-x) = p_{-μ}(x)`. -/
lemma gaussianPDF_neg (μ : ℝ) (v : NNReal) (x : ℝ) :
    gaussianPDF μ v (-x) = gaussianPDF (-μ) v x := by
  simp only [gaussianPDF, gaussianPDFReal]
  ring_nf

/-- The image of the Lebesgue measure under `x ↦ -x` is the Lebesgue measure. -/
lemma map_neg_volume : (volume : Measure ℝ).map (fun x ↦ -x) = volume :=
  Measure.map_neg_eq_self _

/-- The pair of laws of §5.1 of [LRR25] is a pair of laws exchanged by `x ↦ -x`, with densities
`gaussianPDF 1 1` and its reflection. -/
lemma gaussianReal_pair_eq :
    ({gaussianReal 1 1, (gaussianReal 1 1).map fun x ↦ -x} : Set (Measure ℝ)) =
      {gaussianReal 1 1, gaussianReal (-1) 1} := by
  rw [gaussianReal_map_neg]

/-- **§5.1, a symmetric alternative** [LRR25, §5.1]. For the null `{𝒩(1, 1), 𝒩(-1, 1)}`, with
densities `p₁` and `p₂`, and a probability measure `Q` invariant under `x ↦ -x` and absolutely
continuous with respect to the Lebesgue measure, with density `q`, the numeraire is
`2 q / (p₁ + p₂)` and the reverse information projection has density `(p₁ + p₂) / 2` on
`{q ≠ 0}`. -/
lemma example_5_1 {Q : Measure ℝ} [IsProbabilityMeasure Q] (hQ : Q ≪ volume)
    (hQT : Q.map (fun x ↦ -x) = Q) :
    IsNumeraire (fun x ↦ 2 * Q.rnDeriv volume x / (gaussianPDF 1 1 x + gaussianPDF (-1) 1 x))
        {gaussianReal 1 1, gaussianReal (-1) 1} Q ∧
      ripr Q {gaussianReal 1 1, gaussianReal (-1) 1} =
        volume.withDensity ({x | Q.rnDeriv volume x ≠ 0}.indicator
          fun x ↦ (gaussianPDF 1 1 x + gaussianPDF (-1) 1 x) / 2) := by
  have hQ' : Q = volume.withDensity (Q.rnDeriv volume) :=
    (Measure.withDensity_rnDeriv_eq Q volume hQ).symm
  have hP : gaussianReal 1 1 = volume.withDensity (gaussianPDF 1 1) :=
    gaussianReal_of_var_ne_zero _ one_ne_zero
  have hpQ : ∀ᵐ x ∂Q, gaussianPDF 1 1 x + gaussianPDF 1 1 (-x) ≠ 0 :=
    ae_of_all _ fun x ↦ (add_pos_of_pos_of_nonneg (gaussianPDF_pos _ one_ne_zero x) zero_le).ne'
  have h₁ := isNumeraire_pair_map measurable_neg neg_involutive map_neg_volume
    (measurable_gaussianPDF 1 1) hP (Measure.measurable_rnDeriv _ _) hQ' hQT hpQ
  have h₂ := ripr_pair_map measurable_neg neg_involutive map_neg_volume
    (measurable_gaussianPDF 1 1) hP (Measure.measurable_rnDeriv _ _) hQ' hQT hpQ
  simp_rw [gaussianPDF_neg, gaussianReal_pair_eq] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The standard Cauchy density is even. -/
lemma cauchyPDF_neg (x : ℝ) : cauchyPDF 0 1 (-x) = cauchyPDF 0 1 x := by
  simp [cauchyPDF, cauchyPDFReal_def']

/-- **§5.1, the Cauchy alternative** [LRR25, (5.1)]. For the null `{𝒩(1, 1), 𝒩(-1, 1)}`, with
densities `p₁` and `p₂`, and the standard Cauchy alternative, with density `q`, the reverse
information projection is the mixture `(𝒩(1, 1) + 𝒩(-1, 1)) / 2` and the numeraire is
`2 q / (p₁ + p₂)`. -/
lemma example_5_1_cauchy :
    IsNumeraire (fun x ↦ 2 * cauchyPDF 0 1 x / (gaussianPDF 1 1 x + gaussianPDF (-1) 1 x))
        {gaussianReal 1 1, gaussianReal (-1) 1} (cauchyMeasure 0 1) ∧
      ripr (cauchyMeasure 0 1) {gaussianReal 1 1, gaussianReal (-1) 1} =
        (2⁻¹ : ℝ≥0∞) • (gaussianReal 1 1 + gaussianReal (-1) 1) := by
  have hQ : cauchyMeasure 0 1 = volume.withDensity (cauchyPDF 0 1) :=
    cauchyMeasure_of_scale_ne_zero _ one_ne_zero
  have hP : gaussianReal 1 1 = volume.withDensity (gaussianPDF 1 1) :=
    gaussianReal_of_var_ne_zero _ one_ne_zero
  have hQT : (cauchyMeasure 0 1).map (fun x ↦ -x) = cauchyMeasure 0 1 := by
    rw [hQ, map_withDensity_eq_withDensity_comp measurable_neg neg_involutive map_neg_volume
      (measurable_cauchyPDF 0 1)]
    simp_rw [cauchyPDF_neg]
  have hpQ : ∀ᵐ x ∂cauchyMeasure 0 1, gaussianPDF 1 1 x + gaussianPDF 1 1 (-x) ≠ 0 :=
    ae_of_all _ fun x ↦ (add_pos_of_pos_of_nonneg (gaussianPDF_pos _ one_ne_zero x) zero_le).ne'
  have h₁ := isNumeraire_pair_map measurable_neg neg_involutive map_neg_volume
    (measurable_gaussianPDF 1 1) hP (measurable_cauchyPDF 0 1) hQ hQT hpQ
  have h₂ := ripr_pair_map measurable_neg neg_involutive map_neg_volume
    (measurable_gaussianPDF 1 1) hP (measurable_cauchyPDF 0 1) hQ hQT hpQ
  -- the Cauchy density is positive, so that the indicator is the whole density
  have h_ind : {x | cauchyPDF 0 1 x ≠ 0}.indicator
      (fun x ↦ (gaussianPDF 1 1 x + gaussianPDF 1 1 (-x)) / 2) =
        fun x ↦ (gaussianPDF 1 1 x + gaussianPDF 1 1 (-x)) / 2 := by
    refine indicator_eq_self.2 fun x _ ↦ ?_
    simpa [cauchyPDF] using cauchyPDF_pos 0 one_ne_zero x
  rw [h_ind, withDensity_add_comp_div_two_eq measurable_neg neg_involutive map_neg_volume
    (measurable_gaussianPDF 1 1) hP] at h₂
  simp_rw [gaussianPDF_neg, gaussianReal_pair_eq] at h₁ h₂
  rw [show (gaussianReal 1 1).map Neg.neg = gaussianReal (-1) 1 from gaussianReal_map_neg] at h₂
  exact ⟨h₁, h₂⟩

end Larsson2025Numeraire
