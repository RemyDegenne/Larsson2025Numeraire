/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Larsson2025Numeraire.ForLMLExplore.EValues.Numeraire.BoundedInProbability

/-!
# Theorem 2.6: existence and finiteness of the numeraire

A numeraire exists with no assumption on the null or the alternative, and it is `Q`-almost surely
finite exactly when every e-variable is, when `Q` is absolutely continuous with respect to the null
(LMLExplore's `MeasureTheory.Measure.AbsolutelyContinuousSet`, the `Q ≪ 𝒫` of [LRR25]), and when
the e-variables are bounded in probability under `Q` [LRR25, Theorem 2.6]. Lemmas 2.7–2.10 of
[LRR25] are the steps of its proof: Statlib proves the existence
(`ProbabilityTheory.exists_isNumeraire`) through its Komlós-type lemma
(`MeasureTheory.komlos_ennreal`) and the maximization of bounded utilities
(`ProbabilityTheory.IsEVarClass.exists_max_eintegral_utility`), and Lemma 2.7 is the implication
from the second condition to the fourth. This project proves that implication with the numeraire
instead (`ProbabilityTheory.IsNumeraire.tendsto_iSup_measure_lt`): a finite numeraire `X` bounds
`Q (a < Y)` by `1 / b + Q (a / b < X)` uniformly in the e-variable `Y`.

## Main statements

* `Larsson2025Numeraire.theorem_2_6_exists`: a numeraire exists [LRR25, Theorem 2.6].
* `Larsson2025Numeraire.theorem_2_6_tfae`: the four conditions are equivalent [LRR25,
  Theorem 2.6].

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

/-- **Theorem 2.6, existence** [LRR25, Theorem 2.6]. A numeraire exists, with no assumption on the
null or on the alternative. -/
theorem theorem_2_6_exists (hS : ∀ P ∈ S, IsProbabilityMeasure P) : ∃ X, IsNumeraire X S Q :=
  exists_isNumeraire Q S fun P hP ↦ (hS P hP).measure_univ.le

/-- **Theorem 2.6, finiteness** [LRR25, Theorem 2.6]. For a numeraire `X`, the following are
equivalent: `X` is `Q`-almost surely finite; every e-variable is `Q`-almost surely finite; `Q` is
absolutely continuous with respect to `S`; the e-variables are bounded in probability under `Q`,
`sup_Y Q(Y > a) → 0` as `a → ∞`. -/
theorem theorem_2_6_tfae (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hX : IsNumeraire X S Q) :
    List.TFAE [∀ᵐ ω ∂Q, X ω ≠ ∞,
      ∀ Y, IsEVar Y S → ∀ᵐ ω ∂Q, Y ω ≠ ∞,
      Q.AbsolutelyContinuousSet S,
      Tendsto (fun a : ℝ≥0 ↦ ⨆ (Y) (_ : IsEVar Y S), Q {ω | (a : ℝ≥0∞) < Y ω}) atTop (𝓝 0)] := by
  tfae_have 1 → 2 := fun h Y hY ↦ by
    filter_upwards [h, hX.ae_eq_top_of_eq_top hY] with ω h1 h2 using fun h3 ↦ h1 (h2 h3)
  tfae_have 2 → 1 := fun h ↦ h X hX.isEVar
  tfae_have 2 ↔ 3 := absolutelyContinuousSet_iff_forall_isEVar_ae_ne_top.symm
  tfae_have 2 ↔ 4 := (tendsto_iSup_measure_lt_iff_forall_isEVar_ae_ne_top
    fun P hP ↦ (hS P hP).measure_univ.le).symm
  tfae_finish

end Larsson2025Numeraire
