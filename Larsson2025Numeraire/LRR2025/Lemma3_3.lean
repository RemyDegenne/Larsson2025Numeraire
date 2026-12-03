/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.Numeraire

/-!
# Lemma 3.3: the reverse information projection

The effective null [LRR25, Definition 3.1] of `S` is Statlib's `ProbabilityTheory.effectiveSet S`:
the measures `P` with `E_P[X] ≤ 1` for every e-variable `X`. A numeraire `X*` gives the measure
`P*` with `dP*/dQ = 1 / X*`, zero where `X*` is infinite, which belongs to the effective null
[LRR25, Lemma 3.3]; it is the reverse information projection of `Q` on the effective null
[LRR25, Definition 3.4], Statlib's `ProbabilityTheory.ripr Q S`, built from its chosen numeraire;
every numeraire gives the same measure.

## Main statements

* `Larsson2025Numeraire.lemma_3_3`: [LRR25, Lemma 3.3, Definition 3.4].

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

/-- **Lemma 3.3** [LRR25, Lemma 3.3, Definition 3.4]. For a numeraire `X`, the measure
`Q.withDensity X⁻¹` belongs to the effective null, and it is the reverse information projection
`ripr Q S`. -/
theorem lemma_3_3 (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hX : IsNumeraire X S Q) :
    Q.withDensity (fun ω ↦ (X ω)⁻¹) ∈ effectiveSet S ∧
      ripr Q S = Q.withDensity (fun ω ↦ (X ω)⁻¹) :=
  ⟨hX.withDensity_inv_mem_effectiveSet, hX.ripr_eq fun P hP ↦ (hS P hP).measure_univ.le⟩

end Larsson2025Numeraire
