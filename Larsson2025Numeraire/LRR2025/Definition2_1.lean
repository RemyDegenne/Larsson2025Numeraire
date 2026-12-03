/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Larsson2025Numeraire.LRR2025.Defs
public import Larsson2025Numeraire.ForLMLExplore.EValues.Numeraire.LogOptimal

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

## Implementation notes

The ratio of the paper differs from the division of `ℝ≥0∞` only where the denominator is
infinite, which for an e-variable `X` is a null event under every member of the null. Replacing an
e-variable `Y` by `∞` on `{X = ∞}` (`ProbabilityTheory.IsEVar.ite_eq_top`) turns its ratio to `X`
into `Y / X` on `{X < ∞}` and `1` on `{X = ∞}` (`Larsson2025Numeraire.ratio_ite_top`), which
translates between the two conventions.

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

/-! ### The ratio of the paper -/

lemma ratio_of_ne_top_right {x y : ℝ≥0∞} (hy : y ≠ ∞) : ratio x y = x / y := by
  simp [ratio, hy]

@[simp]
lemma ratio_top_top : ratio ∞ ∞ = 1 := by
  simp [ratio]

/-- The ratio of `x` to `y`, with `x` replaced by `∞` where `y` is infinite, is `x / y` where `y`
is finite and `1` where it is infinite. -/
lemma ratio_ite_top (x y : ℝ≥0∞) :
    ratio (if y = ∞ then ∞ else x) y = if y = ∞ then 1 else x / y := by
  by_cases hy : y = ∞ <;> simp [ratio, hy]

/-- Replacing `x` by `∞` where `y` is infinite can only increase the ratio of `x` to `y`. -/
lemma ratio_le_ratio_ite_top (x y : ℝ≥0∞) : ratio x y ≤ ratio (if y = ∞ then ∞ else x) y := by
  by_cases hy : y = ∞
  · simp only [hy, ratio, and_true, ↓reduceIte]
    split_ifs <;> simp
  · simp [ratio, hy]

/-- The ratio of `x` to `y` is at most `x / y`, plus `1` where `y` is infinite. -/
lemma ratio_le_div_add (x y : ℝ≥0∞) : ratio x y ≤ x / y + if y = ∞ then 1 else 0 := by
  by_cases hy : y = ∞
  · simp only [hy, ratio, and_true, ↓reduceIte, ENNReal.div_top, zero_add]
    split_ifs <;> simp
  · simp [ratio, hy]

lemma _root_.Measurable.ratio {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω ↦ ratio (f ω) (g ω) :=
  Measurable.ite (((measurableSet_singleton ∞).preimage hf).inter
    ((measurableSet_singleton ∞).preimage hg)) measurable_const (hf.div hg)

/-- For a probability measure `Q` under which `X` is almost surely positive, the events
`{0 < X < ∞}` and `{X = ∞}` have total probability `1`. -/
lemma measure_fsupport_add_measure_eq_top_eq_one (hX : Measurable X) (hX0 : ∀ᵐ ω ∂Q, X ω ≠ 0) :
    Q X.fsupport + Q {ω | X ω = ∞} = 1 := by
  have h_top : MeasurableSet {ω | X ω = ∞} := (measurableSet_singleton ∞).preimage hX
  have h_disj : Disjoint X.fsupport {ω | X ω = ∞} :=
    disjoint_left.mpr fun ω h1 h2 ↦ h1.1 h2
  rw [← measure_union h_disj h_top,
    ← prob_compl_eq_zero_iff (hX.measurable_fsupport.union h_top)]
  refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hX0)
  simp only [mem_compl_iff, mem_union, Function.fsupport, mem_inter_iff, mem_ofPred_eq,
    not_or, not_and, not_not] at hω
  simpa using hω.1 hω.2

/-- **Definition 2.1** [LRR25, Definition 2.1]. For a null of probability measures, `X` is a
numeraire for `S` under `Q` (Statlib's `ProbabilityTheory.IsNumeraire`) exactly when it is a
`Q`-almost surely strictly positive e-variable with `E_Q[Y / X] ≤ 1` for every e-variable `Y`, the
ratio taken with the convention `∞ / ∞ = 1` [LRR25, (1.1)]. -/
theorem definition_2_1_iff (hS : ∀ P ∈ S, IsProbabilityMeasure P) :
    IsNumeraire X S Q ↔ IsEVar X S ∧ (∀ᵐ ω ∂Q, X ω ≠ 0) ∧
      ∀ Y, IsEVar Y S → ∫⁻ ω, ratio (Y ω) (X ω) ∂Q ≤ 1 := by
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦ (hS P hP).measure_univ.le
  -- the expectation of `Y / X`, plus the probability of `{X = ∞}`
  have h_eq (hX : Measurable X) (Y : Ω → ℝ≥0∞) :
      ∫⁻ ω, (Y ω / X ω + if X ω = ∞ then 1 else 0) ∂Q
        = ∫⁻ ω, Y ω / X ω ∂Q + Q {ω | X ω = ∞} := by
    have h_top : MeasurableSet {ω | X ω = ∞} := (measurableSet_singleton ∞).preimage hX
    rw [lintegral_add_right _ (measurable_const.ite h_top measurable_const),
      ← lintegral_indicator_one h_top]
    simp [indicator_apply]
  refine ⟨fun hN ↦ ⟨hN.isEVar, hN.ae_ne_zero hS1, fun Y hY ↦ ?_⟩, fun ⟨hX, hX0, h⟩ ↦ ?_⟩
  · calc ∫⁻ ω, ratio (Y ω) (X ω) ∂Q
    _ ≤ ∫⁻ ω, (Y ω / X ω + if X ω = ∞ then 1 else 0) ∂Q :=
      lintegral_mono fun ω ↦ ratio_le_div_add _ _
    _ ≤ Q X.fsupport + Q {ω | X ω = ∞} := by
      rw [h_eq hN.measurable]
      gcongr
      exact hN.lintegral_div_le_measure_fsupport hY
    _ = 1 := measure_fsupport_add_measure_eq_top_eq_one hN.measurable (hN.ae_ne_zero hS1)
  refine isNumeraire_iff.mpr ⟨hX, fun Y hY ↦ ?_⟩
  refine (ENNReal.add_le_add_iff_right (measure_ne_top Q {ω | X ω = ∞})).mp ?_
  rw [measure_fsupport_add_measure_eq_top_eq_one hX.measurable hX0, ← h_eq hX.measurable]
  convert h _ (hY.ite_eq_top hX) using 3 with ω
  rw [ratio_ite_top]
  split_ifs <;> simp_all

end Larsson2025Numeraire
