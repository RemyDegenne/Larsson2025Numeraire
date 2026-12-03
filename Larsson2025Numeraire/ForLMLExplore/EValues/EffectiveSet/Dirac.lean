/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Statlib.EValues.RIPr

/-!
# The effective null of a null that contains the point masses

If a null `S` contains the point mass `δ_ω` at every point `ω`, an e-variable for `S` is at most
`1` everywhere, so that every measure of mass at most one belongs to the effective null of `S`. If
the members of `S` also have mass at most one, the e-variables are exactly the measurable functions
with values in `[0, 1]`, and the effective null is the set of all measures of mass at most one
[LRR25, Example 4.4]. The effective null can then be much larger than the null: for the point
masses on `[0, 1]` and the uniform alternative, no member of the null is absolutely continuous with
respect to the alternative, while every probability measure that is belongs to the effective null.

## Main statements

* `ProbabilityTheory.IsEVar.le_one_of_dirac_mem`: an e-variable is at most `1` at every point
  whose point mass is in the null.
* `ProbabilityTheory.isEVar_iff_of_dirac_mem`: the e-variables of a null of measures of mass at
  most one that contains every point mass are the measurable functions at most `1`
  [LRR25, Example 4.4].
* `ProbabilityTheory.mem_effectiveSet_of_dirac_mem`,
  `ProbabilityTheory.effectiveSet_eq_of_dirac_mem`: the effective null of such a null is the set
  of measures of mass at most one [LRR25, Example 4.4].

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Set (Measure Ω)} {X : Ω → ℝ≥0∞}

/-- An e-variable for a null that contains the point mass at `ω` is at most `1` at `ω`. -/
lemma IsEVar.le_one_of_dirac_mem (hX : IsEVar X S) {ω : Ω} (hω : Measure.dirac ω ∈ S) :
    X ω ≤ 1 := by
  simpa [lintegral_dirac' ω hX.measurable] using hX.lintegral_le_one hω

/-- **The e-variables of a null that contains the point masses** [LRR25, Example 4.4]: for a null
of measures of mass at most one that contains the point mass at every point, the e-variables are
the measurable functions at most `1`. -/
lemma isEVar_iff_of_dirac_mem (hS : ∀ P ∈ S, P univ ≤ 1)
    (hdirac : ∀ ω, Measure.dirac ω ∈ S) :
    IsEVar X S ↔ Measurable X ∧ ∀ ω, X ω ≤ 1 :=
  ⟨fun hX ↦ ⟨hX.measurable, fun ω ↦ hX.le_one_of_dirac_mem (hdirac ω)⟩,
    fun h ↦ (isEVar_one hS).mono h.1 h.2⟩

/-- Every measure of mass at most one belongs to the effective null of a null that contains the
point mass at every point [LRR25, Example 4.4]. -/
lemma mem_effectiveSet_of_dirac_mem (hdirac : ∀ ω, Measure.dirac ω ∈ S) {μ : Measure Ω}
    (hμ : μ univ ≤ 1) : μ ∈ effectiveSet S := fun X hX ↦
  calc ∫⁻ ω, X ω ∂μ
  _ ≤ ∫⁻ _, 1 ∂μ := lintegral_mono fun ω ↦ hX.le_one_of_dirac_mem (hdirac ω)
  _ = μ univ := lintegral_one
  _ ≤ 1 := hμ

/-- **The effective null of a null that contains the point masses** [LRR25, Example 4.4]: for a
null of measures of mass at most one that contains the point mass at every point, the effective
null is the set of all measures of mass at most one. -/
lemma effectiveSet_eq_of_dirac_mem (hS : ∀ P ∈ S, P univ ≤ 1)
    (hdirac : ∀ ω, Measure.dirac ω ∈ S) :
    effectiveSet S = {μ | μ univ ≤ 1} :=
  Set.ext fun _ ↦
    ⟨measure_univ_le_one_of_mem_effectiveSet hS, mem_effectiveSet_of_dirac_mem hdirac⟩

end ProbabilityTheory
