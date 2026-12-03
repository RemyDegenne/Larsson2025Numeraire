/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Larsson2025Numeraire.ForLMLExplore.EValues.Numeraire.Density
public import LMLExplore.Probability.Distributions.ExponentialFamily.Basic
import LMLExplore.MeasureTheory.Integral.MeanInequalities

/-!
# The reverse information projection on a one-parameter exponential family

Let `ρ_η = ρ.expFamily T η` be the members of the exponential family of a measure `ρ` and a real
statistic `T`, with densities `x ↦ exp (η T(x) - ψ(η))` with respect to `ρ`, where `ψ = cgf T ρ`
is the log-partition function. For a set `Θ₀` of natural parameters with a least element `θ`, and
a natural parameter `θ₁ ≤ θ`, the reverse information projection of `ρ_θ₁` on the null
`{ρ_η : η ∈ Θ₀}` is `ρ_θ`, and the numeraire is the likelihood ratio
`x ↦ exp ((θ₁ - θ) T(x) - ψ(θ₁) + ψ(θ))` [LRR25, §5.5]. The ratio has mean
`exp (ψ(θ₁ + η - θ) + ψ(θ) - ψ(θ₁) - ψ(η))` under `ρ_η`, which is at most `1` by the convexity of
`ψ`, since `θ₁ ≤ θ ≤ η`. The paper assumes `ψ` differentiable and `Θ₀` closed, which is not
needed; this is [GHK23, Example 4].

## Main statements

* `ProbabilityTheory.convexOn_cgf`: the cumulant generating function is convex on the set of the
  parameters with an integrable exponential moment.
* `ConvexOn.map_add_sub_add_map_le`: for a convex `f` and `x ≤ w ≤ y`,
  `f (x + y - w) + f w ≤ f x + f y`.
* `ProbabilityTheory.isNumeraire_expFamily_image`: the numeraire [LRR25, §5.5].
* `ProbabilityTheory.ripr_expFamily_image`: the reverse information projection is the member of
  the least natural parameter [LRR25, §5.5].

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4, §5.5.
* [GHK23] P. Grünwald, R. de Heide and W. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801, Example 4.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal

/-- For a convex function `f` and `x ≤ w ≤ y` in its domain, `f (x + y - w) + f w ≤ f x + f y`:
the points `x + y - w` and `w` of `[x, y]` have the same sum as its endpoints. -/
lemma ConvexOn.map_add_sub_add_map_le {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f) {x y w : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) (hxw : x ≤ w) (hwy : w ≤ y) :
    f (x + y - w) + f w ≤ f x + f y := by
  rcases eq_or_lt_of_le (hxw.trans hwy) with rfl | hxy
  · obtain rfl : w = x := le_antisymm hwy hxw
    simp
  have hyx : 0 < y - x := sub_pos.mpr hxy
  set a := (w - x) / (y - x) with ha_def
  set b := (y - w) / (y - x) with hb_def
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hxw) hyx.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hwy) hyx.le
  have hab : a + b = 1 := by
    rw [ha_def, hb_def]
    field_simp
    ring
  have h₁ := hf.2 hx hy ha hb hab
  have h₂ := hf.2 hx hy hb ha (by rw [add_comm, hab])
  have hu : a • x + b • y = x + y - w := by
    rw [ha_def, hb_def, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hw : b • x + a • y = w := by
    rw [ha_def, hb_def, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [hu] at h₁
  rw [hw] at h₂
  simp only [smul_eq_mul] at h₁ h₂
  linear_combination h₁ + h₂ + (f x + f y) * hab

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {X : Ω → ℝ} {μ : Measure Ω}

/-- **Convexity of the cumulant generating function**: `cgf X μ` is convex on the convex set
`integrableExpSet X μ`, by Hölder's inequality. -/
lemma convexOn_cgf : ConvexOn ℝ (integrableExpSet X μ) (cgf X μ) := by
  refine ⟨convex_integrableExpSet, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp [cgf]
  have hZ₁ : 0 < mgf X μ t₁ := mgf_pos' hμ.out ht₁
  have hZ₂ : 0 < mgf X μ t₂ := mgf_pos' hμ.out ht₂
  -- Hölder's inequality `∫ f ^ a g ^ b ≤ (∫ f) ^ a (∫ g) ^ b`, for `f = exp (t₁ X)` and
  -- `g = exp (t₂ X)`
  have h_holder := integral_rpow_mul_rpow_le (ae_of_all _ fun x ↦ (exp_pos (t₁ * X x)).le)
    (ae_of_all _ fun x ↦ (exp_pos (t₂ * X x)).le) ht₁ ht₂ ha hb hab
  have h_eq : ∀ x, exp (t₁ * X x) ^ a * exp (t₂ * X x) ^ b = exp ((a • t₁ + b • t₂) * X x) := by
    intro x
    rw [← exp_mul, ← exp_mul, ← exp_add, smul_eq_mul, smul_eq_mul]
    ring_nf
  simp_rw [h_eq] at h_holder
  simp only [cgf, smul_eq_mul]
  calc log (mgf X μ (a * t₁ + b * t₂))
  _ ≤ log (mgf X μ t₁ ^ a * mgf X μ t₂ ^ b) :=
    log_le_log (mgf_pos' hμ.out (convex_integrableExpSet ht₁ ht₂ ha hb hab)) h_holder
  _ = a * log (mgf X μ t₁) + b * log (mgf X μ t₂) := by
    rw [log_mul (by positivity) (by positivity), log_rpow hZ₁, log_rpow hZ₂]

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {ρ : Measure 𝓧} {T : 𝓧 → ℝ} {Θ₀ : Set ℝ}
  {θ θ₁ : ℝ}

/-- The member `ρ_θ` of the exponential family of `ρ` and `T` has density
`x ↦ exp (θ T(x) - ψ(θ))` with respect to `ρ`. -/
lemma expFamily_eq_withDensity [SFinite ρ] (hθ : θ ∈ integrableExpSet T ρ) :
    ρ.expFamily T θ = ρ.withDensity fun x ↦ ENNReal.ofReal (exp (θ * T x - cgf T ρ θ)) := by
  ext s hs
  rw [Measure.expFamily_apply hθ, withDensity_apply _ hs]

/-- The likelihood ratio of `ρ_θ₁` to `ρ_θ` is an e-variable for `{ρ_η : η ∈ Θ₀}` when `θ` is
the least element of `Θ₀` and `θ₁ ≤ θ`. -/
lemma isEVar_expFamily_image [NeZero ρ] (hT : Measurable T) (hΘ₀ : Θ₀ ⊆ integrableExpSet T ρ)
    (hθ : IsLeast Θ₀ θ) (hθ₁ : θ₁ ∈ integrableExpSet T ρ) (hθ₁θ : θ₁ ≤ θ) :
    IsEVar (fun x ↦ ENNReal.ofReal (exp ((θ₁ - θ) * T x - cgf T ρ θ₁ + cgf T ρ θ)))
      (ρ.expFamily T '' Θ₀) := by
  refine ⟨by fun_prop, ?_⟩
  rintro _ ⟨η, hη, rfl⟩
  have hηΘ := hΘ₀ hη
  have hθη : θ ≤ η := hθ.2 hη
  -- `η + (θ₁ - θ)` lies between `θ₁` and `η`, hence is a natural parameter
  have hmem : η + (θ₁ - θ) ∈ integrableExpSet T ρ :=
    convex_integrableExpSet.ordConnected.out hθ₁ hηΘ ⟨by linarith, by linarith⟩
  have h_int : Integrable (fun x ↦ exp ((θ₁ - θ) * T x)) (ρ.expFamily T η) :=
    (Measure.integrable_exp_mul_expFamily_iff hηΘ).2 hmem
  simp_rw [sub_eq_add_neg _ (cgf T ρ θ₁), add_assoc, exp_add _ (-cgf T ρ θ₁ + cgf T ρ θ),
    ENNReal.ofReal_mul (exp_pos _).le]
  rw [lintegral_mul_const _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal h_int
    (ae_of_all _ fun _ ↦ (exp_pos _).le), ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦
      (exp_pos _).le), ENNReal.ofReal_le_one]
  -- the mean of the ratio is `exp (ψ(η + θ₁ - θ) - ψ(η) + ψ(θ) - ψ(θ₁))`
  change mgf T (ρ.expFamily T η) (θ₁ - θ) * _ ≤ 1
  rw [Measure.mgf_expFamily, ← exp_cgf hmem, ← exp_cgf hηΘ, ← exp_sub, ← exp_add, exp_le_one_iff]
  have h := convexOn_cgf.map_add_sub_add_map_le hθ₁ hηΘ hθ₁θ hθη
  rw [show θ₁ + η - θ = η + (θ₁ - θ) by ring] at h
  linarith

/-- **The numeraire of an exponential family against a member below it** [LRR25, §5.5]. Let `Θ₀`
be a set of natural parameters of the exponential family of `ρ` and a measurable statistic `T`,
with least element `θ`, and `θ₁ ≤ θ` a natural parameter. The numeraire of the null
`{ρ_η : η ∈ Θ₀}` under `ρ_θ₁` is the likelihood ratio `x ↦ exp ((θ₁ - θ) T(x) - ψ(θ₁) + ψ(θ))`,
where `ψ = cgf T ρ` is the log-partition function. -/
lemma isNumeraire_expFamily_image [SFinite ρ] [NeZero ρ] (hT : Measurable T)
    (hΘ₀ : Θ₀ ⊆ integrableExpSet T ρ) (hθ : IsLeast Θ₀ θ) (hθ₁ : θ₁ ∈ integrableExpSet T ρ)
    (hθ₁θ : θ₁ ≤ θ) :
    IsNumeraire (fun x ↦ ENNReal.ofReal (exp ((θ₁ - θ) * T x - cgf T ρ θ₁ + cgf T ρ θ)))
      (ρ.expFamily T '' Θ₀) (ρ.expFamily T θ₁) := by
  have := Measure.isProbabilityMeasure_expFamily hθ₁
  have h_eq : (fun x ↦ ENNReal.ofReal (exp ((θ₁ - θ) * T x - cgf T ρ θ₁ + cgf T ρ θ))) =
      fun x ↦ ENNReal.ofReal (exp (θ₁ * T x - cgf T ρ θ₁)) /
        ENNReal.ofReal (exp (θ * T x - cgf T ρ θ)) := by
    ext x
    rw [← ENNReal.ofReal_div_of_pos (exp_pos _), ← exp_sub]
    ring_nf
  have hX := isEVar_expFamily_image hT hΘ₀ hθ hθ₁ hθ₁θ
  rw [h_eq] at hX ⊢
  refine isNumeraire_div_of_withDensity_mem_effectiveSet (ν := ρ)
    (by rintro _ ⟨η, -, rfl⟩; exact prob_le_one) (by fun_prop) (by fun_prop)
    (expFamily_eq_withDensity hθ₁) ?_ (ae_of_all _ fun x ↦ by simp [exp_pos]) hX
  rw [← expFamily_eq_withDensity (hΘ₀ hθ.1)]
  exact subset_effectiveSet ⟨θ, hθ.1, rfl⟩

/-- **The reverse information projection on an exponential family** [LRR25, §5.5]. Under the
hypotheses of `isNumeraire_expFamily_image`, the reverse information projection of `ρ_θ₁` on
`{ρ_η : η ∈ Θ₀}` is `ρ_θ`, the member of the least natural parameter of `Θ₀`. -/
lemma ripr_expFamily_image [SFinite ρ] [NeZero ρ] (hT : Measurable T)
    (hΘ₀ : Θ₀ ⊆ integrableExpSet T ρ) (hθ : IsLeast Θ₀ θ) (hθ₁ : θ₁ ∈ integrableExpSet T ρ)
    (hθ₁θ : θ₁ ≤ θ) :
    ripr (ρ.expFamily T θ₁) (ρ.expFamily T '' Θ₀) = ρ.expFamily T θ := by
  have := Measure.isProbabilityMeasure_expFamily hθ₁
  rw [(isNumeraire_expFamily_image hT hΘ₀ hθ hθ₁ hθ₁θ).ripr_eq
    (by rintro _ ⟨η, -, rfl⟩; exact prob_le_one), expFamily_eq_withDensity hθ₁,
    expFamily_eq_withDensity (hΘ₀ hθ.1), ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_inv_of_pos (exp_pos _), ← exp_neg,
    ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  ring_nf

end ProbabilityTheory
