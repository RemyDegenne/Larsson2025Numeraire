/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The Cauchy law as a scale mixture of Gaussian laws

The Cauchy law with location `x₀` and scale `γ > 0` is the law of `x₀ + Z / √T`, where `Z` is a
standard Gaussian variable independent of `T`, which has the Gamma law of shape `1/2` and rate
`γ² / 2`: it is the mixture of the Gaussian laws `𝒩(x₀, 1 / τ)` over the Gamma law of the precision
`τ`. At the level of densities, for `τ > 0`,
`gammaPDF (1/2) (γ²/2) τ * gaussianPDF x₀ τ⁻¹ x = γ / (2π) * exp (-((x - x₀)² + γ²) τ / 2)`, whose
integral over `τ` is the Cauchy density `γ / (π ((x - x₀)² + γ²))`.

[LRR25, Example 4.9] obtains the standard Cauchy law as a limit of finite mixtures of Gaussian laws
to show that it belongs to the effective null of the finite Gaussian mixtures; the mixture
representation gives it directly, since the effective null is closed under mixtures
(`ProbabilityTheory.comp_mem_effectiveSet`).

## Main statements

* `ProbabilityTheory.lintegral_gammaPDF_mul_gaussianPDF`: the Cauchy density is the mixture of the
  Gaussian densities of variance `1 / τ` over the Gamma law of shape `1/2` and rate `γ² / 2`.
* `ProbabilityTheory.cauchyMeasure_eq_comp_gaussianReal`: the Cauchy law is the corresponding
  mixture of Gaussian laws.

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

public section

open MeasureTheory Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- For `τ > 0`, the product of the Gamma density of shape `1/2` and rate `γ² / 2` at `τ` and of the
Gaussian density of variance `1 / τ` at `x` is `γ / (2π) * exp (-((x - x₀)² + γ²) τ / 2)`. -/
lemma gammaPDFReal_mul_gaussianPDFReal (x₀ : ℝ) (γ : ℝ≥0) (x : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    gammaPDFReal (1 / 2) ((γ : ℝ) ^ 2 / 2) τ * gaussianPDFReal x₀ τ⁻¹.toNNReal x =
      γ / (2 * π) * rexp (-(((x - x₀) ^ 2 + (γ : ℝ) ^ 2) / 2 * τ)) := by
  have hv : ((τ⁻¹.toNNReal : ℝ≥0) : ℝ) = τ⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 hτ.le)
  rw [gammaPDFReal, ite_eq_left hτ.le, gaussianPDFReal, hv, Real.Gamma_one_half_eq]
  have hs : τ ^ (1 / 2 - 1 : ℝ) = (√τ)⁻¹ := by
    rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hτ.le, ← Real.sqrt_eq_rpow]
  have hr : ((γ : ℝ) ^ 2 / 2) ^ (1 / 2 : ℝ) = γ / √2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2),
      Real.sqrt_sq γ.coe_nonneg]
  have h2π : √(2 * π * τ⁻¹) = √2 * √π / √τ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_inv, div_eq_mul_inv]
  rw [hs, hr, h2π]
  have hexp : rexp (-((γ : ℝ) ^ 2 / 2 * τ)) * rexp (-(x - x₀) ^ 2 / (2 * τ⁻¹)) =
      rexp (-(((x - x₀) ^ 2 + (γ : ℝ) ^ 2) / 2 * τ)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hsτ : 0 < √τ := Real.sqrt_pos.2 hτ
  have hs2 : 0 < √2 := by positivity
  have hsπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hππ : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
  calc γ / √2 / √π * (√τ)⁻¹ * rexp (-((γ : ℝ) ^ 2 / 2 * τ)) *
        ((√2 * √π / √τ)⁻¹ * rexp (-(x - x₀) ^ 2 / (2 * τ⁻¹)))
  _ = γ / (√2 * √π * (√2 * √π)) * (rexp (-((γ : ℝ) ^ 2 / 2 * τ)) *
        rexp (-(x - x₀) ^ 2 / (2 * τ⁻¹))) := by
    field_simp
  _ = γ / (2 * π) * rexp (-(((x - x₀) ^ 2 + (γ : ℝ) ^ 2) / 2 * τ)) := by
    rw [hexp]
    congr 2
    linear_combination (√π * √π) * h22 + 2 * hππ

/-- The Gamma density of shape `1/2` vanishes on `(-∞, 0]`, including at `0`, where `0 ^ (-1/2)`
is `0` in Mathlib's convention. -/
lemma gammaPDF_one_half_of_nonpos (r : ℝ) {τ : ℝ} (hτ : τ ≤ 0) : gammaPDF (1 / 2) r τ = 0 := by
  rcases hτ.lt_or_eq with hτ | rfl
  · exact gammaPDF_of_neg hτ
  · rw [gammaPDF_of_nonneg le_rfl, Real.zero_rpow (by norm_num)]
    simp

/-- Almost everywhere in `τ`, the product of the Gamma density of shape `1/2` and rate `γ² / 2` at
`τ` and of the Gaussian density of variance `1 / τ` at `x` is a multiple of the exponential density
of rate `((x - x₀)² + γ²) / 2`. -/
lemma gammaPDF_mul_gaussianPDF_ae (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) (x : ℝ) :
    (fun τ ↦ gammaPDF (1 / 2) ((γ : ℝ) ^ 2 / 2) τ * gaussianPDF x₀ τ⁻¹.toNNReal x) =ᵐ[volume]
      fun τ ↦ ENNReal.ofReal (γ / (π * ((x - x₀) ^ 2 + (γ : ℝ) ^ 2))) *
        exponentialPDF (((x - x₀) ^ 2 + (γ : ℝ) ^ 2) / 2) τ := by
  have hA : 0 < (x - x₀) ^ 2 + (γ : ℝ) ^ 2 := by
    have : 0 < (γ : ℝ) := by positivity
    positivity
  filter_upwards [Measure.ae_ne volume 0] with τ hτ0
  rcases hτ0.lt_or_gt with hτ | hτ
  · rw [gammaPDF_one_half_of_nonpos _ hτ.le, exponentialPDF_eq, ite_eq_right (not_le.2 hτ)]
    simp
  rw [gammaPDF, gaussianPDF, ← ENNReal.ofReal_mul (by unfold gammaPDFReal; positivity),
    gammaPDFReal_mul_gaussianPDFReal x₀ γ x hτ, exponentialPDF_eq, ite_eq_left hτ.le,
    ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
  congr 3
  field_simp

/-- **The Cauchy density is a mixture of Gaussian densities**: the Cauchy density of location `x₀`
and scale `γ > 0` is the mixture of the Gaussian densities of mean `x₀` and variance `1 / τ` over
the Gamma law of shape `1/2` and rate `γ² / 2` of `τ`. -/
lemma lintegral_gammaPDF_mul_gaussianPDF (x₀ : ℝ) (γ : ℝ≥0) (x : ℝ) (hγ : γ ≠ 0) :
    ∫⁻ τ, gammaPDF (1 / 2) ((γ : ℝ) ^ 2 / 2) τ * gaussianPDF x₀ τ⁻¹.toNNReal x =
      cauchyPDF x₀ γ x := by
  have hc : 0 < ((x - x₀) ^ 2 + (γ : ℝ) ^ 2) / 2 := by
    have : 0 < (γ : ℝ) := by positivity
    positivity
  rw [lintegral_congr_ae (gammaPDF_mul_gaussianPDF_ae x₀ hγ x), lintegral_const_mul _
    (by unfold exponentialPDF; fun_prop), lintegral_exponentialPDF_eq_one hc, mul_one, cauchyPDF,
    cauchyPDFReal]
  congr 1
  field_simp

/-- The Gamma density, as a function valued in `ℝ≥0∞`, is measurable. -/
lemma measurable_gammaPDF (a r : ℝ) : Measurable (gammaPDF a r) :=
  (measurable_gammaPDFReal a r).ennreal_ofReal

/-- The Gaussian law of mean `x₀` and variance `1 / τ` (the Dirac mass at `x₀` for `τ ≤ 0`) is
measurable in `τ`. -/
lemma measurable_gaussianReal_inv (x₀ : ℝ) :
    Measurable fun τ : ℝ ↦ gaussianReal x₀ τ⁻¹.toNNReal :=
  measurable_gaussianReal.comp (measurable_const.prodMk measurable_inv.real_toNNReal)

/-- **The Cauchy law is a scale mixture of Gaussian laws**: the Cauchy law of location `x₀` and
scale `γ > 0` is the mixture of the Gaussian laws `𝒩(x₀, 1 / τ)` over the Gamma law of shape `1/2`
and rate `γ² / 2` of the precision `τ`. -/
lemma cauchyMeasure_eq_comp_gaussianReal (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    cauchyMeasure x₀ γ =
      (fun τ ↦ gaussianReal x₀ τ⁻¹.toNNReal) ∘ₘ gammaMeasure (1 / 2) ((γ : ℝ) ^ 2 / 2) := by
  have hmeas := measurable_gaussianReal_inv x₀
  have hF : Measurable (Function.uncurry fun τ x ↦
      gammaPDF (1 / 2) ((γ : ℝ) ^ 2 / 2) τ * gaussianPDF x₀ τ⁻¹.toNNReal x) := by
    have h := measurable_uncurry_gaussianPDF.comp
      ((measurable_const (a := x₀)).prodMk (measurable_fst.inv.real_toNNReal.prodMk measurable_snd))
    exact ((measurable_gammaPDFReal _ _).ennreal_ofReal.comp measurable_fst).mul h
  ext s hs
  rw [Measure.bind_apply hs hmeas.aemeasurable, gammaMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaPDF _ _)
      (show Measurable fun τ : ℝ ↦ gaussianReal x₀ τ⁻¹.toNNReal s from
        (Measure.measurable_coe hs).comp hmeas), cauchyMeasure_of_scale_ne_zero x₀ hγ,
    withDensity_apply _ hs]
  calc ∫⁻ x in s, cauchyPDF x₀ γ x
  _ = ∫⁻ x in s, ∫⁻ τ, gammaPDF (1 / 2) ((γ : ℝ) ^ 2 / 2) τ * gaussianPDF x₀ τ⁻¹.toNNReal x := by
    simp_rw [lintegral_gammaPDF_mul_gaussianPDF x₀ γ _ hγ]
  _ = ∫⁻ τ, ∫⁻ x in s, gammaPDF (1 / 2) ((γ : ℝ) ^ 2 / 2) τ * gaussianPDF x₀ τ⁻¹.toNNReal x :=
    (lintegral_lintegral_swap hF.aemeasurable).symm
  _ = _ := by
    refine lintegral_congr fun τ ↦ ?_
    rw [lintegral_const_mul _ (measurable_gaussianPDF _ _), Pi.mul_apply]
    rcases le_or_gt τ 0 with hτ | hτ
    · rw [gammaPDF_one_half_of_nonpos _ hτ, zero_mul, zero_mul]
    rw [gaussianReal_apply x₀ (by simpa using hτ)]

end ProbabilityTheory
