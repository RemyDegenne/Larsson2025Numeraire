/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Statlib.EValues.RIPr
public import LMLExplore.EValues.Numeraire

/-!
# Theorem 4.1: the verification theorem

When `Q` is absolutely continuous with respect to the null, a `Q`-almost surely strictly positive
e-variable `X*` is the numeraire exactly when the measure `P*` with `dP*/dQ = 1 / X*` belongs to
the effective null; so the numeraire is the only e-variable that is a likelihood ratio between `Q`
and an equivalent member of the effective null. Moreover `E_{P*}[X*] = 1`, and `P*` is maximal: no
member of the effective null equivalent to `Q` is setwise at least `P*` and different from it
[LRR25, Theorem 4.1].

## Main statements

* `Larsson2025Numeraire.theorem_4_1_iff`, `Larsson2025Numeraire.theorem_4_1_rnDeriv`,
  `Larsson2025Numeraire.theorem_4_1_lintegral`, `Larsson2025Numeraire.theorem_4_1_maximal`:
  [LRR25, Theorem 4.1].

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

/-- **Theorem 4.1, verification** [LRR25, Theorem 4.1]. Let `Q` be absolutely continuous with
respect to `S`. An e-variable `X` is a numeraire exactly when `Q.withDensity X⁻¹` belongs to the
effective null. The paper also assumes `X` to be `Q`-almost surely strictly positive, which is not
needed. -/
theorem theorem_4_1_iff (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hQS : Q.AbsolutelyContinuousSet S)
    (hX : IsEVar X S) :
    IsNumeraire X S Q ↔ Q.withDensity (fun ω ↦ (X ω)⁻¹) ∈ effectiveSet S :=
  isNumeraire_iff_withDensity_inv_mem_effectiveSet (fun P hP ↦ (hS P hP).measure_univ.le) hX
    (absolutelyContinuousSet_iff_forall_isEVar_ae_ne_top.1 hQS X hX)

/-- **Theorem 4.1, likelihood ratios** [LRR25, Theorem 4.1]. Let `Q` be absolutely continuous
with respect to `S`. The numeraire is the only e-variable that is a likelihood ratio `dQ/dP`
between `Q` and a member `P` of the effective null equivalent to `Q`. -/
theorem theorem_4_1_rnDeriv (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hQS : Q.AbsolutelyContinuousSet S) (hX : IsEVar X S) :
    IsNumeraire X S Q ↔ ∃ P ∈ effectiveSet S, Q ≪ P ∧ P ≪ Q ∧ X =ᵐ[Q] Q.rnDeriv P :=
  isNumeraire_iff_exists_ae_eq_rnDeriv (fun P hP ↦ (hS P hP).measure_univ.le) hQS hX

/-- **Theorem 4.1, exactness** [LRR25, Theorem 4.1]. Let `Q` be absolutely continuous with respect
to `S`. A numeraire `X` has expectation `1` under `P* = Q.withDensity X⁻¹`. -/
theorem theorem_4_1_lintegral (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hQS : Q.AbsolutelyContinuousSet S) (hX : IsNumeraire X S Q) :
    ∫⁻ ω, X ω ∂(Q.withDensity fun ω ↦ (X ω)⁻¹) = 1 := by
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦ (hS P hP).measure_univ.le
  rw [← hX.ripr_eq hS1]
  exact hX.lintegral_ripr_eq_one hS1
    (absolutelyContinuousSet_iff_forall_isEVar_ae_ne_top.1 hQS X hX.isEVar)

/-- **Theorem 4.1, maximality** [LRR25, Theorem 4.1]. Let `Q` be absolutely continuous with respect
to `S` and `X` a numeraire. A member of the effective null absolutely continuous with respect to
`Q` that is setwise at least `Q.withDensity X⁻¹` is equal to it. The paper also assumes that `Q` is
absolutely continuous with respect to it, which is not needed. -/
theorem theorem_4_1_maximal (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hQS : Q.AbsolutelyContinuousSet S) (hX : IsNumeraire X S Q) {P : Measure Ω}
    (hP : P ∈ effectiveSet S) (hPQ : P ≪ Q) (hle : Q.withDensity (fun ω ↦ (X ω)⁻¹) ≤ P) :
    P = Q.withDensity fun ω ↦ (X ω)⁻¹ :=
  hX.eq_withDensity_inv_of_le (fun P hP ↦ (hS P hP).measure_univ.le) hQS hP hPQ hle

end Larsson2025Numeraire
