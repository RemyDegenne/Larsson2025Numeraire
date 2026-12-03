/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Larsson2025Numeraire.ForLMLExplore.EValues.EffectiveSet.Dirac
public import Larsson2025Numeraire.ForLMLExplore.EValues.Numeraire.EffectiveSet
public import Larsson2025Numeraire.LRR2025.Theorem3_6
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Example 4.4: the null of the point masses on `[0, 1]`

Let the null be the set of the point masses `δ_ω`, `ω ∈ [0, 1]`, and the alternative `Q` the
uniform law on `[0, 1]`. The e-variables are the measurable functions with values in `[0, 1]`, so
the effective null contains every sub-probability measure on `[0, 1]`. No member of the null is
absolutely continuous with respect to `Q`, while the effective null contains every measure that is.
Condition (b) of Theorem 3.6 of [LRR25] therefore holds for every candidate `P*` equivalent to `Q`
when the effective null is replaced by the null, while, as stated, it holds only for `P* = Q`, the
reverse information projection [LRR25, Example 4.4].

The effective null is computed for any null of measures of mass at most one that contains every
point mass (`ProbabilityTheory.effectiveSet_eq_of_dirac_mem`).

## Main statements

* `Larsson2025Numeraire.example_4_4_isEVar_iff`, `Larsson2025Numeraire.example_4_4_effectiveSet`,
  `Larsson2025Numeraire.example_4_4_not_absolutelyContinuous`,
  `Larsson2025Numeraire.example_4_4_lintegral_rnDeriv`, `Larsson2025Numeraire.example_4_4_ripr`,
  `Larsson2025Numeraire.example_4_4_iff`: [LRR25, Example 4.4].

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal

namespace Larsson2025Numeraire

/-- The point masses are probability measures. -/
lemma isProbabilityMeasure_of_mem_range_dirac {P : Measure I}
    (hP : P ∈ range (Measure.dirac : I → Measure I)) : IsProbabilityMeasure P := by
  obtain ⟨ω, rfl⟩ := hP
  infer_instance

/-- The point masses have mass at most one. -/
lemma measure_univ_le_one_of_mem_range_dirac {P : Measure I}
    (hP : P ∈ range (Measure.dirac : I → Measure I)) : P univ ≤ 1 :=
  (isProbabilityMeasure_of_mem_range_dirac hP).measure_univ.le

/-- **Example 4.4, the e-variables** [LRR25, Example 4.4]. The e-variables for the null of the point
masses on `[0, 1]` are the measurable functions with values in `[0, 1]`. -/
lemma example_4_4_isEVar_iff {X : I → ℝ≥0∞} :
    IsEVar X (range Measure.dirac) ↔ Measurable X ∧ ∀ ω, X ω ≤ 1 :=
  isEVar_iff_of_dirac_mem (fun _ ↦ measure_univ_le_one_of_mem_range_dirac) fun ω ↦ ⟨ω, rfl⟩

/-- **Example 4.4, the effective null** [LRR25, Example 4.4]. The effective null of the point
masses on `[0, 1]` is the set of all measures of mass at most one. -/
lemma example_4_4_effectiveSet :
    effectiveSet (range (Measure.dirac : I → Measure I)) = {μ | μ univ ≤ 1} :=
  effectiveSet_eq_of_dirac_mem (fun _ ↦ measure_univ_le_one_of_mem_range_dirac) fun ω ↦ ⟨ω, rfl⟩

/-- **Example 4.4, no member of the null is absolutely continuous with respect to the
alternative** [LRR25, Example 4.4]: the uniform law on `[0, 1]` has no atom. -/
lemma example_4_4_not_absolutelyContinuous {P : Measure I}
    (hP : P ∈ range (Measure.dirac : I → Measure I)) : ¬ P ≪ volume := by
  obtain ⟨ω, rfl⟩ := hP
  intro h
  simpa using h (measure_singleton ω)

/-- **Example 4.4, condition (b) of Theorem 3.6 on the null is vacuous** [LRR25, Example 4.4]. For
every candidate `R` equivalent to the uniform law `Q` on `[0, 1]`, and every point mass `P`, the
density of `P` with respect to `R` vanishes `Q`-almost everywhere, so that
`∫⁻ dP/dR ∂Q = 0 ≤ 1`: with the null in place of the effective null, condition (b) of Theorem 3.6
of [LRR25] holds for every such `R`. Only `Q ≪ R` is used, not `R ≪ Q`. -/
lemma example_4_4_lintegral_rnDeriv {R : Measure I} [SigmaFinite R] (hQR : volume ≪ R)
    {P : Measure I} (hP : P ∈ range (Measure.dirac : I → Measure I)) :
    ∫⁻ ω, P.rnDeriv R ω ∂volume = 0 := by
  obtain ⟨ω, rfl⟩ := hP
  have h_sing : Measure.dirac ω ⟂ₘ (volume : Measure I) :=
    ⟨{ω}ᶜ, (measurableSet_singleton ω).compl, by simp, by simp⟩
  rw [lintegral_congr_ae (Measure.rnDeriv_eq_zero_of_mutuallySingular h_sing hQR)]
  simp

/-- **Example 4.4, the reverse information projection** [LRR25, Example 4.4]. The uniform law on
`[0, 1]` is in the effective null of the point masses, hence is its own reverse information
projection. -/
lemma example_4_4_ripr : ripr volume (range (Measure.dirac : I → Measure I)) = volume :=
  ripr_eq_self_of_mem_effectiveSet (fun _ ↦ measure_univ_le_one_of_mem_range_dirac)
    (by simp [example_4_4_effectiveSet])

/-- **Example 4.4, condition (b) of Theorem 3.6 characterizes the uniform law** [LRR25,
Example 4.4]. For a member `R` of the effective null of the point masses on `[0, 1]` equivalent to
the uniform law `Q`, condition (b) of Theorem 3.6 of [LRR25], `∫⁻ dP/dR ∂Q ≤ 1` for every member
`P` of the effective null, holds exactly when `R = Q`. -/
lemma example_4_4_iff {R : Measure I} (hR : R ∈ effectiveSet (range Measure.dirac))
    (hRQ : R ≪ volume) (hQR : volume ≪ R) :
    (∀ P ∈ effectiveSet (range Measure.dirac), ∫⁻ ω, P.rnDeriv R ω ∂volume ≤ 1) ↔ R = volume := by
  have hQ : (volume : Measure I) ∈ effectiveSet (range Measure.dirac) := by
    simp [example_4_4_effectiveSet]
  have h := theorem_3_6_tfae (fun _ ↦ isProbabilityMeasure_of_mem_range_dirac)
    (absolutelyContinuousSet_of_mem_effectiveSet hQ) hR hRQ hQR
  rw [← (h.out 1 2 :), example_4_4_ripr]

end Larsson2025Numeraire
