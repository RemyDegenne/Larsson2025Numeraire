/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.Numeraire
public import LMLExplore.EValues.KLInf

/-!
# The numeraire of an alternative in the effective null

A probability measure `Q` in the effective null of a null `S` of measures of mass at most one is
indistinguishable from the null by e-variables: the constant `1` is the numeraire, and `Q` is its
own reverse information projection, at relative entropy `0`. Conversely, a probability measure that
is its own reverse information projection is in the effective null, which contains the reverse
information projection. This is how [LRR25] identifies the reverse information projection in its
Examples 4.4 and 4.9, where the alternative is in the effective null but not in the null.

## Main statements

* `ProbabilityTheory.isNumeraire_one_of_mem_effectiveSet`: the constant `1` is the numeraire.
* `ProbabilityTheory.ripr_eq_self_iff`: `Q` is its own reverse information projection exactly
  when it is in the effective null.
* `ProbabilityTheory.klIntegral_ripr_eq_zero_of_mem_effectiveSet`: the relative entropy of `Q`
  from its reverse information projection is then `0`.

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Set (Measure Ω)} {Q : Measure Ω}
  [IsProbabilityMeasure Q]

/-- If a probability measure `Q` is in the effective null of a null `S` of measures of mass at most
one, the constant `1` is the numeraire of `S` under `Q`. -/
lemma isNumeraire_one_of_mem_effectiveSet (hS : ∀ P ∈ S, P univ ≤ 1)
    (hQ : Q ∈ effectiveSet S) : IsNumeraire 1 S Q := by
  have h := isNumeraire_one (fun _ hμ ↦ measure_univ_le_one_of_mem_effectiveSet hS hμ) hQ
  simpa only [IsNumeraire, isEVar_effectiveSet_iff] using h

/-- A probability measure in the effective null of a null `S` of measures of mass at most one is
its own reverse information projection. -/
lemma ripr_eq_self_of_mem_effectiveSet (hS : ∀ P ∈ S, P univ ≤ 1) (hQ : Q ∈ effectiveSet S) :
    ripr Q S = Q := by
  rw [(isNumeraire_one_of_mem_effectiveSet hS hQ).ripr_eq hS]
  simp

/-- A probability measure is its own reverse information projection on a null `S` of measures of
mass at most one exactly when it is in the effective null. -/
lemma ripr_eq_self_iff (hS : ∀ P ∈ S, P univ ≤ 1) : ripr Q S = Q ↔ Q ∈ effectiveSet S :=
  ⟨fun h ↦ h ▸ ripr_mem_effectiveSet Q hS, ripr_eq_self_of_mem_effectiveSet hS⟩

/-- The relative entropy of a probability measure in the effective null from its reverse
information projection is `0`. -/
lemma klIntegral_ripr_eq_zero_of_mem_effectiveSet (hS : ∀ P ∈ S, P univ ≤ 1)
    (hQ : Q ∈ effectiveSet S) : klIntegral Q (ripr Q S) = 0 := by
  rw [ripr_eq_self_of_mem_effectiveSet hS hQ, klIntegral_self]

end ProbabilityTheory
