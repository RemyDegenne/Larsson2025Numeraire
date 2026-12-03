/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.EffectiveSet.Dominated
public import LMLExplore.EValues.Numeraire
import Larsson2025Numeraire.ForLMLExplore.EValues.Numeraire

/-!
# Example 3.12: a simple null

For a simple null `{P₀}` and an alternative `Q ≪ P₀`, the numeraire is the likelihood ratio
`dQ/dP₀`, the reverse information projection is the part `P₀^a` of `P₀` absolutely continuous with
respect to `Q`, and the effective null consists of the measures setwise below `P₀`
[LRR25, Example 3.12].

The effective null is the case of a single member of Corollary 4.6 of [LRR25], which LMLExplore
proves for finitely many finite measures (`ProbabilityTheory.mem_effectiveSet_range_iff`); it does
not use `Q ≪ P₀`. The measures setwise below the probability measure `P₀` are sub-probability
measures, as the paper states. The reverse information projection is the case `N = ∅` of the
corrected Corollary 3.15 of [LRR25] (`ProbabilityTheory.ripr_singleton_eq_smul_withDensity`), where
the factor `Q(Nᶜ)` is one.

## Main statements

* `Larsson2025Numeraire.example_3_12_effectiveSet`,
  `Larsson2025Numeraire.example_3_12_isNumeraire`, `Larsson2025Numeraire.example_3_12_ripr`:
  [LRR25, Example 3.12].

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Larsson2025Numeraire

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q P₀ : Measure Ω}

/-- **Example 3.12, the effective null** [LRR25, Example 3.12]. The effective null of a simple null
`{P₀}` consists of the measures setwise below `P₀`, which are sub-probability measures. The paper
assumes `Q ≪ P₀`, which is not used: the effective null does not depend on the alternative. -/
lemma example_3_12_effectiveSet (P₀ : Measure Ω) [IsProbabilityMeasure P₀] :
    effectiveSet {P₀} = Iic P₀ := by
  ext ν
  rw [← range_const (ι := Unit) (c := P₀), mem_effectiveSet_range_iff, mem_Iic]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  exact ⟨fun ⟨w, hw, hν⟩ ↦ by simpa [hw] using hν, fun hν ↦ ⟨fun _ ↦ 1, rfl, by simpa using hν⟩⟩

/-- **Example 3.12, the numeraire** [LRR25, Example 3.12]. For probability measures `Q ≪ P₀`, the
numeraire of the simple null `{P₀}` is the likelihood ratio `dQ/dP₀`, which is finite. -/
lemma example_3_12_isNumeraire [IsProbabilityMeasure Q] [IsProbabilityMeasure P₀] (hQP : Q ≪ P₀) :
    IsNumeraire (Q.rnDeriv P₀) {P₀} Q :=
  isNumeraire_rnDeriv hQP

/-- **Example 3.12, the reverse information projection** [LRR25, Example 3.12]. For probability
measures `Q ≪ P₀`, the reverse information projection of `Q` on the simple null `{P₀}` is the part
`P₀^a = Q.withDensity (P₀.rnDeriv Q)` of `P₀` absolutely continuous with respect to `Q`. -/
lemma example_3_12_ripr [IsProbabilityMeasure Q] [IsProbabilityMeasure P₀] (hQP : Q ≪ P₀) :
    ripr Q {P₀} = Q.withDensity (P₀.rnDeriv Q) := by
  simpa using ripr_singleton_eq_smul_withDensity (Q := Q) MeasurableSet.empty measure_empty
    (by simpa using hQP)

end Larsson2025Numeraire
