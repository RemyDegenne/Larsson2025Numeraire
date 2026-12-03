/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Statlib.EValues.Numeraire

/-!
# Lemma 2.3: lifting the numeraire to a larger null

A numeraire for a null `S` that is still an e-variable for a larger null `S'` is the numeraire
for `S'` [LRR25, Lemma 2.3]: the e-variables for `S'` are e-variables for `S`.

## Main statements

* `Larsson2025Numeraire.lemma_2_3`: [LRR25, Lemma 2.3].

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

/-- **Lemma 2.3** [LRR25, Lemma 2.3]. A numeraire for `S` that is an e-variable for a larger null
`S'` is a numeraire for `S'`. -/
theorem lemma_2_3 {S' : Set (Measure Ω)} (hX : IsNumeraire X S Q) (hSS' : S ⊆ S')
    (hX' : IsEVar X S') : IsNumeraire X S' Q := by
  rw [isNumeraire_iff] at hX ⊢
  exact ⟨hX', fun Y hY ↦ hX.2 (hY.anti_set hSS')⟩

end Larsson2025Numeraire
