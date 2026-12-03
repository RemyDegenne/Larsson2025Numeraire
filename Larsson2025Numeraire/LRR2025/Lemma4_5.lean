/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.EffectiveSet.Dominated

/-!
# Lemma 4.5: the effective null of a dominated null

If every member of the null is absolutely continuous with respect to a probability measure `μ`,
so is every member of the effective null, and the effective null, identified with the set of
densities of its members, is the smallest convex, solid and closed set of densities containing
those of the null [LRR25, Lemma 4.5]. The proof uses the bipolar theorem of Brannath and
Schachermayer. Here the smallest such set is LMLExplore's `MeasureTheory.closedSolidConvexHull μ`;
closed means closed under `μ`-almost everywhere convergence of sequences to almost everywhere
finite limits, which for solid sets is closedness under convergence in `μ`-probability, the
paper's notion.

## Main statements

* `Larsson2025Numeraire.lemma_4_5`: [LRR25, Lemma 4.5].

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

/-- **Lemma 4.5** [LRR25, Lemma 4.5]. Let the members of a nonempty null of probability measures be
absolutely continuous with respect to a probability measure `μ`. A finite measure `ν` belongs to
the effective null exactly when it is absolutely continuous with respect to `μ` and its density
belongs to the smallest convex, solid and closed set of densities containing those of the null. -/
theorem lemma_4_5 {μ : Measure Ω} [IsProbabilityMeasure μ] (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hne : S.Nonempty) (hSμ : ∀ P ∈ S, P ≪ μ) (ν : Measure Ω) [IsFiniteMeasure ν] :
    ν ∈ effectiveSet S ↔
      ν ≪ μ ∧ ν.rnDeriv μ ∈ closedSolidConvexHull μ ((fun P ↦ P.rnDeriv μ) '' S) :=
  mem_effectiveSet_iff_rnDeriv_mem_closedSolidConvexHull hne hSμ fun P hP ↦
    have := hS P hP
    inferInstance

end Larsson2025Numeraire
