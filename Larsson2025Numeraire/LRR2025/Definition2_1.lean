/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Larsson2025Numeraire.LRR2025.Defs
public import Statlib.EValues.Numeraire

/-!
# Definition 2.1: the numeraire e-variable

For a null hypothesis `S`, a set of probability measures, and an alternative `Q`, a numeraire
e-variable [LRR25, Definition 2.1] is a `Q`-almost surely strictly positive e-variable `X*` with
`E_Q[X / X*] ≤ 1` for every e-variable `X`, the ratio taken with the convention `∞ / ∞ = 1` of
[LRR25, (1.1)] (`Larsson2025Numeraire.ratio`). Statlib defines the numeraire as the first-order
condition of the maximization of the expected logarithm (`ProbabilityTheory.IsNumeraire`), with
the division of `ℝ≥0∞`; the statements of this project use Statlib's definition, and this file shows
that it is the paper's.

## Main statements

* `Larsson2025Numeraire.definition_2_1_iff`: Statlib's numeraire is that of [LRR25,
  Definition 2.1].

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

/-- **Definition 2.1** [LRR25, Definition 2.1]. For a null of probability measures, `X` is a
numeraire for `S` under `Q` (Statlib's `ProbabilityTheory.IsNumeraire`) exactly when it is a
`Q`-almost surely strictly positive e-variable with `E_Q[Y / X] ≤ 1` for every e-variable `Y`, the
ratio taken with the convention `∞ / ∞ = 1` [LRR25, (1.1)]. -/
theorem definition_2_1_iff (hS : ∀ P ∈ S, IsProbabilityMeasure P) :
    IsNumeraire X S Q ↔ IsEVar X S ∧ (∀ᵐ ω ∂Q, X ω ≠ 0) ∧
      ∀ Y, IsEVar Y S → ∫⁻ ω, ratio (Y ω) (X ω) ∂Q ≤ 1 := by
  sorry

end Larsson2025Numeraire
