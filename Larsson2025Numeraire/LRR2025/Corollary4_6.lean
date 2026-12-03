/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.EffectiveSet.Dominated
import LMLExplore.Analysis.Convex.ENNReal

/-!
# Corollary 4.6: the effective null of a finite null

For a finite null `{P₁, …, P_n}`, the effective null consists of the sub-probability measures
setwise dominated by a convex combination of the `P i`, and its probability measures are the convex
hull of the null [LRR25, Corollary 4.6].

## Main statements

* `Larsson2025Numeraire.corollary_4_6`,
  `Larsson2025Numeraire.corollary_4_6_inter_isProbabilityMeasure`: [LRR25, Corollary 4.6].

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Larsson2025Numeraire

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Set (Measure Ω)} {Q : Measure Ω}
  [IsProbabilityMeasure Q] {X : Ω → ℝ≥0∞}

/-- **Corollary 4.6** [LRR25, Corollary 4.6]. For finitely many probability measures `P i`, a
measure belongs to the effective null of `{P i}` exactly when it is setwise dominated by a convex
combination of the `P i`. -/
theorem corollary_4_6 {ι : Type*} [Finite ι] [Nonempty ι] {P : ι → Measure Ω}
    [∀ i, IsProbabilityMeasure (P i)] (ν : Measure Ω) :
    ν ∈ effectiveSet (range P) ↔ ∃ ρ ∈ convexHull ℝ≥0∞ (range P), ν ≤ ρ := by
  have := Fintype.ofFinite ι
  refine ⟨fun hν ↦ ?_, fun ⟨ρ, hρ, hνρ⟩ ↦
    mem_effectiveSet_of_le (convexHull_subset_effectiveSet hρ) hνρ⟩
  obtain ⟨w, hw, hνw⟩ := mem_effectiveSet_range_iff.1 hν
  exact ⟨_, Convex.sum_ennreal_smul_mem (convex_convexHull ℝ≥0∞ (range P)) hw fun i _ ↦
    subset_convexHull ℝ≥0∞ _ ⟨i, rfl⟩, hνw⟩

/-- **Corollary 4.6, probability measures** [LRR25, Corollary 4.6]. For finitely many probability
measures `P i`, the probability measures of the effective null of `{P i}` are its convex hull. -/
theorem corollary_4_6_inter_isProbabilityMeasure {ι : Type*} [Finite ι]
    {P : ι → Measure Ω} [∀ i, IsProbabilityMeasure (P i)] :
    effectiveSet (range P) ∩ {ν | IsProbabilityMeasure ν} = convexHull ℝ≥0∞ (range P) :=
  effectiveSet_range_inter_eq_convexHull

end Larsson2025Numeraire
