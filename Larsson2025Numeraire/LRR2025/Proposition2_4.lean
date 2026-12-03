/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Larsson2025Numeraire.LRR2025.Defs
public import Statlib.EValues.Numeraire

/-!
# Proposition 2.4: numeraires are the log-optimal e-variables

A `Q`-almost surely strictly positive e-variable `X*` is log-optimal when `E_Q[log (X / X*)] ≤ 0`
for every e-variable `X` [LRR25, (2.1)], the left side possibly `-∞` and the ratio taken with the
convention `∞ / ∞ = 1` of [LRR25, (1.1)] (`Larsson2025Numeraire.ratio`). It is log-optimal exactly
when it is a numeraire, even if `E_Q[log X*]` is infinite, and log-optimal e-variables are
`Q`-almost surely unique [LRR25, Proposition 2.4]. With the division of `ℝ≥0∞`, in which
`∞ / ∞ = 0`, the log-optimality condition would hold trivially as soon as `X*` is infinite with
positive `Q`-probability.

## Main statements

* `Larsson2025Numeraire.proposition_2_4`: numeraires are the log-optimal e-variables
  [LRR25, Proposition 2.4].
* `Larsson2025Numeraire.proposition_2_4_ae_eq`: log-optimal e-variables are `Q`-almost surely
  unique [LRR25, Proposition 2.4].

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

/-- **Proposition 2.4** [LRR25, Proposition 2.4]. A `Q`-almost surely strictly positive e-variable
`X` is a numeraire exactly when it is log-optimal: `E_Q[log (Y / X)] ≤ 0` for every e-variable `Y`,
the ratio taken with the convention `∞ / ∞ = 1`. -/
theorem proposition_2_4 (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hX : IsEVar X S)
    (hX0 : ∀ᵐ ω ∂Q, X ω ≠ 0) :
    IsNumeraire X S Q ↔
      ∀ Y, IsEVar Y S → ∫ᵉ ω, ENNReal.log (ratio (Y ω) (X ω)) ∂Q ≤ 0 := by
  sorry

/-- **Proposition 2.4, uniqueness** [LRR25, Proposition 2.4]. Two `Q`-almost surely strictly
positive log-optimal e-variables are `Q`-almost surely equal. -/
theorem proposition_2_4_ae_eq (hS : ∀ P ∈ S, IsProbabilityMeasure P) {X' : Ω → ℝ≥0∞}
    (hX : IsEVar X S) (hX0 : ∀ᵐ ω ∂Q, X ω ≠ 0)
    (hlog : ∀ Y, IsEVar Y S → ∫ᵉ ω, ENNReal.log (ratio (Y ω) (X ω)) ∂Q ≤ 0)
    (hX' : IsEVar X' S) (hX'0 : ∀ᵐ ω ∂Q, X' ω ≠ 0)
    (hlog' : ∀ Y, IsEVar Y S → ∫ᵉ ω, ENNReal.log (ratio (Y ω) (X' ω)) ∂Q ≤ 0) :
    X =ᵐ[Q] X' := by
  sorry

end Larsson2025Numeraire
