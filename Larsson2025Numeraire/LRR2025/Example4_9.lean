/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Larsson2025Numeraire.ForLMLExplore.EValues.Numeraire.EffectiveSet
public import Larsson2025Numeraire.ForLMLExplore.Probability.Distributions.Cauchy

/-!
# Example 4.9: the Cauchy alternative and the finite Gaussian mixtures

Let the null be the finite mixtures of Gaussian laws on `ℝ` and the alternative `Q` the standard
Cauchy law. The relative entropy `H(Q ∣ P)` is infinite for every member `P` of the null, while
`Q` belongs to the effective null, so that `Q` is its own reverse information projection and
`H(Q ∣ P*) = 0` [LRR25, Example 4.9]: the relative entropy from the null can be infinite while it is
finite from the effective null, even with a reference measure.

The paper takes the reference measure `μ = Q` and obtains `Q ∈ Peff` from Lemma 4.5 of [LRR25]
and a uniform approximation of the Cauchy density by finite Gaussian mixtures. The proof here uses
instead that the Cauchy law is a scale mixture of Gaussian laws
(`ProbabilityTheory.cauchyMeasure_eq_comp_gaussianReal`), and that the effective null contains the
mixtures of its members. For the relative entropy, a finite Gaussian mixture has a density at most
`C e^{-a x²}` for some `a > 0`, so that the log-likelihood ratio of `Q` to it is at least
`(a / 2) (1 + x²) - K`, which has infinite mean under `Q`.

## Main definitions

* `Larsson2025Numeraire.gaussianMixtures`: the finite mixtures of Gaussian laws of positive
  variance.

## Main statements

* `Larsson2025Numeraire.example_4_9_klIntegral`,
  `Larsson2025Numeraire.example_4_9_mem_effectiveSet`,
  `Larsson2025Numeraire.example_4_9_absolutelyContinuousSet`,
  `Larsson2025Numeraire.example_4_9_ripr`, `Larsson2025Numeraire.example_4_9_klIntegral_ripr`:
  [LRR25, Example 4.9].

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace Larsson2025Numeraire


/-- The finite mixtures of Gaussian laws of positive variance, the null of [LRR25, Example 4.9]:
the convex hull, with weights in `ℝ≥0∞`, of the laws `𝒩(m, v)` with `v ≠ 0`. -/
noncomputable def gaussianMixtures : Set (Measure ℝ) :=
  convexHull ℝ≥0∞ {P | ∃ (m : ℝ) (v : ℝ≥0), v ≠ 0 ∧ P = gaussianReal m v}

/-- The measures on `ℝ` setwise below a Gaussian bound `C * exp (-a x²)`, with `a > 0`, on their
density. -/
private def HasGaussianTail (P : Measure ℝ) : Prop :=
  ∃ C : ℝ≥0, ∃ a : ℝ, 0 < a ∧
    P ≤ volume.withDensity fun x ↦ C * ENNReal.ofReal (rexp (-(a * x ^ 2)))

/-- A Gaussian law of positive variance has a Gaussian tail: `(x - m)² ≥ x² / 2 - m²`. -/
private lemma hasGaussianTail_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    HasGaussianTail (gaussianReal m v) := by
  have hv' : (0 : ℝ) < v := by positivity
  refine ⟨((√(2 * π * v))⁻¹ * rexp (m ^ 2 / (2 * v))).toNNReal, (4 * v)⁻¹, by positivity, ?_⟩
  rw [gaussianReal_of_var_ne_zero m hv]
  refine withDensity_mono (ae_of_all _ fun x ↦ ?_)
  simp only [gaussianPDF, gaussianPDFReal]
  rw [ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc _ (rexp _), ← Real.exp_add]
  gcongr
  rw [show -((4 * (v : ℝ))⁻¹ * x ^ 2) = -x ^ 2 / (4 * v) by ring,
    div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (x - 2 * m)) (sq_nonneg (v : ℝ))]

/-- The measures with a Gaussian tail form a convex set. -/
private lemma convex_hasGaussianTail : Convex ℝ≥0∞ {P : Measure ℝ | HasGaussianTail P} := by
  rintro P₁ ⟨C₁, a₁, ha₁, hP₁⟩ P₂ ⟨C₂, a₂, ha₂, hP₂⟩ α β - - hαβ
  refine ⟨C₁ + C₂, min a₁ a₂, lt_min ha₁ ha₂, ?_⟩
  have hα : α ≤ 1 := hαβ ▸ le_self_add
  have hβ : β ≤ 1 := hαβ ▸ le_add_self
  have hsmul : ∀ (c : ℝ≥0∞) (μ : Measure ℝ), c ≤ 1 → c • μ ≤ μ := fun c μ hc ↦
    Measure.le_iff'.2 fun s ↦ by simpa using mul_le_of_le_one_left zero_le hc
  calc α • P₁ + β • P₂ ≤ P₁ + P₂ := add_le_add (hsmul α P₁ hα) (hsmul β P₂ hβ)
  _ ≤ _ + _ := add_le_add hP₁ hP₂
  _ = volume.withDensity ((fun x ↦ (C₁ : ℝ≥0∞) * ENNReal.ofReal (rexp (-(a₁ * x ^ 2)))) +
      fun x ↦ (C₂ : ℝ≥0∞) * ENNReal.ofReal (rexp (-(a₂ * x ^ 2)))) :=
    (withDensity_add_left (by fun_prop) _).symm
  _ ≤ _ := by
    refine withDensity_mono (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, ENNReal.coe_add, add_mul]
    gcongr <;> simp

/-- The finite mixtures of Gaussian laws have Gaussian tails. -/
private lemma hasGaussianTail_of_mem_gaussianMixtures {P : Measure ℝ}
    (hP : P ∈ gaussianMixtures) : HasGaussianTail P :=
  convexHull_min (fun _ hP ↦ by
      obtain ⟨m, v, hv, rfl⟩ := hP
      exact hasGaussianTail_gaussianReal m hv) convex_hasGaussianTail hP

/-- The standard Cauchy law has no moment of order two: `E[1 + x²] = ∞`. -/
private lemma lintegral_one_add_sq_cauchy :
    ∫⁻ x, ENNReal.ofReal (1 + x ^ 2) ∂cauchyMeasure 0 1 = ∞ := by
  rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_cauchyPDF 0 1) (by fun_prop)]
  have h : ∀ x : ℝ,
      (cauchyPDF 0 1 * fun x ↦ ENNReal.ofReal (1 + x ^ 2)) x = ENNReal.ofReal π⁻¹ := by
    intro x
    rw [Pi.mul_apply, cauchyPDF, ← ENNReal.ofReal_mul (by unfold cauchyPDFReal; positivity),
      cauchyPDFReal]
    congr 1
    field_simp
    simp
    ring
  simp_rw [h, lintegral_const, Real.volume_univ]
  exact ENNReal.mul_top (by simp [Real.pi_pos])

/-- The relative entropy of the standard Cauchy law from a finite measure with a Gaussian tail is
infinite. With `C e^{-a x²}` a bound on the density of `P`, the log-likelihood ratio is at least
`(a / 2) (1 + x²) - K`, whose mean under the Cauchy law is infinite. -/
private lemma klIntegral_cauchyMeasure_eq_top {P : Measure ℝ} [IsFiniteMeasure P]
    (hP : HasGaussianTail P) :
    klIntegral (cauchyMeasure 0 1) P = ⊤ := by
  obtain ⟨C, a, ha, hP⟩ := hP
  set Q := cauchyMeasure 0 1 with hQ_def
  by_cases hQP : Q ≪ P
  swap; · exact klIntegral_of_not_ac hQP
  refine klIntegral_of_not_integrable fun hint ↦ ?_
  set g : ℝ → ℝ≥0∞ := fun x ↦ C * ENNReal.ofReal (rexp (-(a * x ^ 2))) with hg_def
  have hQ : Q = volume.withDensity (cauchyPDF 0 1) := cauchyMeasure_of_scale_ne_zero 0 one_ne_zero
  have hQvol : Q ≪ volume := hQ ▸ withDensity_absolutelyContinuous _ _
  have hPvol : P ≪ volume :=
    (Measure.absolutelyContinuous_of_le hP).trans (withDensity_absolutelyContinuous _ _)
  have hP_le : P.rnDeriv volume ≤ᵐ[volume] g := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun s hs _ ↦ ?_
    rw [Measure.setLIntegral_rnDeriv hPvol, ← withDensity_apply _ hs]
    exact hP s
  have h1 := hQP.ae_le (Measure.rnDeriv_mul_rnDeriv' (μ := Q) hPvol)
  have h2 : Q.rnDeriv volume =ᵐ[Q] cauchyPDF 0 1 := by
    refine hQvol.ae_le ?_
    rw [hQ]
    exact Measure.rnDeriv_withDensity volume (measurable_cauchyPDF 0 1)
  have h3 := hQvol.ae_le hP_le
  have h4 := hQP.ae_le (Measure.rnDeriv_lt_top Q P)
  set K := a - 1 - log (a / 2) + log π + log C
  have hbound : ∀ᵐ x ∂Q, 1 + x ^ 2 ≤ 2 / a * (llr Q P x + K) := by
    filter_upwards [h1, h2, h3, h4] with x h1 h2 h3 h4
    simp only [Pi.mul_apply] at h1
    rw [h2] at h1
    set r := Q.rnDeriv P x
    set p := P.rnDeriv volume x
    have hq : (cauchyPDF 0 1 x).toReal = π⁻¹ * (x ^ 2 + 1)⁻¹ := by
      rw [cauchyPDF, ENNReal.toReal_ofReal (by unfold cauchyPDFReal; positivity), cauchyPDFReal]
      simp
    have hq_pos : 0 < π⁻¹ * (x ^ 2 + 1)⁻¹ := by positivity
    have hg_fin : g x ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have hp_fin : p ≠ ∞ := ne_top_of_le_ne_top hg_fin h3
    have hrp : r.toReal * p.toReal = π⁻¹ * (x ^ 2 + 1)⁻¹ := by
      rw [← ENNReal.toReal_mul, h1, hq]
    have hp_le : p.toReal ≤ C * rexp (-(a * x ^ 2)) := by
      have := (ENNReal.toReal_le_toReal hp_fin hg_fin).2 h3
      simpa [hg_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] using this
    have hp_pos : 0 < p.toReal := by
      rcases (ENNReal.toReal_nonneg (a := p)).lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at hrp; linarith
    have hr_pos : 0 < r.toReal := by
      have := hrp ▸ hq_pos
      exact pos_of_mul_pos_left this hp_pos.le
    have hC : 0 < (C : ℝ) := by
      by_contra hC
      have : (C : ℝ) = 0 := le_antisymm (not_lt.1 hC) C.coe_nonneg
      rw [this, zero_mul] at hp_le
      linarith
    have hlog_r : log r.toReal = log (π⁻¹ * (x ^ 2 + 1)⁻¹) - log p.toReal := by
      rw [← hrp, Real.log_mul hr_pos.ne' hp_pos.ne']
      ring
    have hlog_p : log p.toReal ≤ log C - a * x ^ 2 := by
      calc log p.toReal ≤ log (C * rexp (-(a * x ^ 2))) := Real.log_le_log hp_pos hp_le
      _ = log C - a * x ^ 2 := by
        rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
        ring
    have hlog_q : log (π⁻¹ * (x ^ 2 + 1)⁻¹) = -log π - log (x ^ 2 + 1) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_inv]
      ring
    have hlog_sq : log (x ^ 2 + 1) ≤ a / 2 * (x ^ 2 + 1) - 1 - log (a / 2) := by
      have := Real.log_le_sub_one_of_pos (show 0 < a / 2 * (x ^ 2 + 1) by positivity)
      rw [Real.log_mul (by positivity) (by positivity)] at this
      linarith
    have hllr : llr Q P x = log r.toReal := rfl
    have h : a / 2 * (1 + x ^ 2) ≤ llr Q P x + K := by
      rw [hllr, hlog_r, hlog_q]
      simp only [K]
      linarith
    calc 1 + x ^ 2 = 2 / a * (a / 2 * (1 + x ^ 2)) := by field_simp
    _ ≤ 2 / a * (llr Q P x + K) := by gcongr
  have hint2 : Integrable (fun x : ℝ ↦ 1 + x ^ 2) Q :=
    ((hint.add (integrable_const K)).const_mul (2 / a)).mono' (by fun_prop)
      (hbound.mono fun x hx ↦ by rwa [Real.norm_of_nonneg (by positivity)])
  exact (hint2.lintegral_lt_top).ne lintegral_one_add_sq_cauchy

/-- A Gaussian law of positive variance is a finite mixture of Gaussian laws. -/
lemma gaussianReal_mem_gaussianMixtures (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal m v ∈ gaussianMixtures :=
  subset_convexHull ℝ≥0∞ _ ⟨m, v, hv, rfl⟩

/-- The finite mixtures of Gaussian laws are probability measures. -/
lemma isProbabilityMeasure_of_mem_gaussianMixtures {P : Measure ℝ} (hP : P ∈ gaussianMixtures) :
    IsProbabilityMeasure P := by
  have hconv : Convex ℝ≥0∞ {P : Measure ℝ | IsProbabilityMeasure P} := by
    rintro P₁ hP₁ P₂ hP₂ α β - - hαβ
    have := hP₁.measure_univ
    have := hP₂.measure_univ
    exact ⟨by simp_all⟩
  exact convexHull_min (fun _ hP ↦ by
    obtain ⟨m, v, hv, rfl⟩ := hP
    exact (inferInstance : IsProbabilityMeasure (gaussianReal m v))) hconv hP

/-- **Example 4.9, the alternative is in the effective null** [LRR25, Example 4.9]. The standard
Cauchy law belongs to the effective null of the finite mixtures of Gaussian laws. The paper obtains
the Cauchy density as a uniform limit of finite Gaussian mixtures and applies Lemma 4.5 of [LRR25];
the proof here writes the Cauchy law as a mixture of the Gaussian laws `𝒩(0, 1 / τ)` over the Gamma
law of shape `1/2` and rate `1/2` (`ProbabilityTheory.cauchyMeasure_eq_comp_gaussianReal`), and the
effective null contains the mixtures of its members (`ProbabilityTheory.comp_mem_effectiveSet`). -/
lemma example_4_9_mem_effectiveSet :
    cauchyMeasure 0 1 ∈ effectiveSet gaussianMixtures := by
  rw [cauchyMeasure_eq_comp_gaussianReal 0 one_ne_zero]
  have := isProbabilityMeasure_gammaMeasure (a := 1 / 2) (r := ((1 : ℝ≥0) : ℝ) ^ 2 / 2)
    (by norm_num) (by norm_num)
  refine comp_mem_effectiveSet (κ := ⟨_, measurable_gaussianReal_inv 0⟩) prob_le_one ?_
  have hpos : ∀ᵐ τ ∂gammaMeasure (1 / 2) (((1 : ℝ≥0) : ℝ) ^ 2 / 2), 0 < τ := by
    rw [gammaMeasure, ae_withDensity_iff (measurable_gammaPDF _ _)]
    refine ae_of_all _ fun τ hτ ↦ ?_
    by_contra h
    exact hτ (gammaPDF_one_half_of_nonpos _ (not_lt.1 h))
  filter_upwards [hpos] with τ hτ
  exact subset_effectiveSet (gaussianReal_mem_gaussianMixtures 0 (by simpa using hτ))

/-- **Example 4.9, absolute continuity** [LRR25, Example 4.9]. The standard Cauchy law is absolutely
continuous with respect to the finite mixtures of Gaussian laws, as is every member of the
effective null. -/
lemma example_4_9_absolutelyContinuousSet :
    (cauchyMeasure 0 1).AbsolutelyContinuousSet gaussianMixtures :=
  absolutelyContinuousSet_of_mem_effectiveSet example_4_9_mem_effectiveSet

/-- **Example 4.9, infinite relative entropy** [LRR25, Example 4.9]. The relative entropy
`H(Q ∣ P)` of the standard Cauchy law `Q` from every finite mixture `P` of Gaussian laws is
infinite. -/
lemma example_4_9_klIntegral {P : Measure ℝ} (hP : P ∈ gaussianMixtures) :
    klIntegral (cauchyMeasure 0 1) P = ⊤ :=
  have := isProbabilityMeasure_of_mem_gaussianMixtures hP
  klIntegral_cauchyMeasure_eq_top (hasGaussianTail_of_mem_gaussianMixtures hP)

/-- **Example 4.9, the reverse information projection** [LRR25, Example 4.9]. The reverse
information projection of the standard Cauchy law on the finite mixtures of Gaussian laws is the
Cauchy law itself. -/
lemma example_4_9_ripr : ripr (cauchyMeasure 0 1) gaussianMixtures = cauchyMeasure 0 1 :=
  ripr_eq_self_of_mem_effectiveSet
    (fun _ hP ↦ (isProbabilityMeasure_of_mem_gaussianMixtures hP).measure_univ.le)
    example_4_9_mem_effectiveSet

/-- **Example 4.9, the minimal relative entropy** [LRR25, Example 4.9]. The relative entropy
`H(Q ∣ P*)` of the standard Cauchy law from its reverse information projection on the finite
mixtures of Gaussian laws is `0`, while it is infinite from every member of the null
(`Larsson2025Numeraire.example_4_9_klIntegral`). -/
lemma example_4_9_klIntegral_ripr :
    klIntegral (cauchyMeasure 0 1) (ripr (cauchyMeasure 0 1) gaussianMixtures) = 0 :=
  klIntegral_ripr_eq_zero_of_mem_effectiveSet
    (fun _ hP ↦ (isProbabilityMeasure_of_mem_gaussianMixtures hP).measure_univ.le)
    example_4_9_mem_effectiveSet

end Larsson2025Numeraire
