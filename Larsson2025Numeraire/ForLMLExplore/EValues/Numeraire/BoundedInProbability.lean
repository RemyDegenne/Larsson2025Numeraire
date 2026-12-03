/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EVariable
public import Statlib.EValues.NumeraireExistence

/-!
# E-variables bounded in probability

The e-variables for a null `S` are bounded in probability under a measure `Q` when
`⨆ Y, Q {a < Y} → 0` as `a → ∞`, the supremum over the e-variables `Y` for `S`. For a finite
measure `Q` and a null of measures of mass at most one, this holds exactly when every e-variable
is `Q`-almost surely finite, which is when `Q` is absolutely continuous with respect to `S`
[LRR25, Theorem 2.6].

One direction holds for any measure: `Q (Y = ∞) ≤ Q (a < Y)` for every `a`. For the other, a
numeraire `X` bounds every e-variable `Y` uniformly: `Q (a < Y) ≤ Q univ / b + Q (a / b < X)` for
every `b > 0`, since `E_Q[Y / X] ≤ Q univ` and Markov's inequality bound `Q (b < Y / X)`. When `X`
is almost surely finite, `Q (a / b < X) → 0` as `a → ∞`. [LRR25] uses a decomposition lemma of
Brannath and Schachermayer instead of the numeraire.

## Main statements

* `MeasureTheory.tendsto_measure_lt_atTop`: `μ {a < f} → μ {f = ∞}` as `a → ∞`, for a finite
  measure.
* `ProbabilityTheory.IsNumeraire.measure_lt_le`: the uniform bound
  `Q (a < Y) ≤ Q univ / b + Q (a / b < X)` given by a numeraire `X` [LRR25, Theorem 2.6].
* `ProbabilityTheory.IsNumeraire.tendsto_iSup_measure_lt`: if a numeraire is almost surely finite,
  the e-variables are bounded in probability [LRR25, Theorem 2.6].
* `ProbabilityTheory.tendsto_iSup_measure_lt_iff_forall_isEVar_ae_ne_top`,
  `ProbabilityTheory.tendsto_iSup_measure_lt_iff_absolutelyContinuousSet`: the e-variables are
  bounded in probability exactly when they are all almost surely finite, and exactly when `Q` is
  absolutely continuous with respect to `S` [LRR25, Theorem 2.6].

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {f : α → ℝ≥0∞}

/-- For a finite measure, the measure of `{a < f}` tends to that of `{f = ∞}` as `a → ∞`. -/
lemma tendsto_measure_lt_atTop [IsFiniteMeasure μ] (hf : AEMeasurable f μ) :
    Tendsto (fun a : ℝ≥0 ↦ μ {x | (a : ℝ≥0∞) < f x}) atTop (𝓝 (μ {x | f x = ∞})) := by
  have h_inter : ⋂ a : ℝ≥0, {x | (a : ℝ≥0∞) < f x} = {x | f x = ∞} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun h ↦ ENNReal.eq_top_of_forall_nnreal_le fun a ↦ (h a).le,
      fun h a ↦ h ▸ ENNReal.coe_lt_top⟩
  rw [← h_inter]
  exact tendsto_measure_iInter_atTop (fun a ↦ nullMeasurableSet_lt aemeasurable_const hf)
    (fun a b hab x hx ↦ lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hab) hx)
    ⟨0, measure_ne_top _ _⟩

end MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {S : Set (Measure Ω)}
  {X Y : Ω → ℝ≥0∞}

/-- If the e-variables are bounded in probability under `Q`, every e-variable is `Q`-almost surely
finite [LRR25, Theorem 2.6]. This holds for any measure `Q`. -/
lemma ae_ne_top_of_tendsto_iSup_measure_lt
    (h : Tendsto (fun a : ℝ≥0 ↦ ⨆ (Y) (_ : IsEVar Y S), Q {ω | (a : ℝ≥0∞) < Y ω}) atTop (𝓝 0))
    (hY : IsEVar Y S) :
    ∀ᵐ ω ∂Q, Y ω ≠ ∞ := by
  refine ae_iff.mpr (le_antisymm (ge_of_tendsto' h fun a ↦ ?_) zero_le)
  refine le_trans (measure_mono fun ω hω ↦ ?_) (le_iSup₂ (f := fun Y (_ : IsEVar Y S) ↦
    Q {ω | (a : ℝ≥0∞) < Y ω}) Y hY)
  simp only [ne_eq, not_not, mem_ofPred_eq] at hω ⊢
  exact hω ▸ ENNReal.coe_lt_top

/-- **A numeraire bounds the e-variables in probability** [LRR25, Theorem 2.6]. For a numeraire
`X`, every e-variable `Y` and every `0 < b < ∞`, `Q (a < Y) ≤ Q univ / b + Q (a / b < X)`. -/
lemma IsNumeraire.measure_lt_le (hX : IsNumeraire X S Q) (hY : IsEVar Y S) (a : ℝ≥0∞)
    {b : ℝ≥0∞} (hb0 : b ≠ 0) (hb : b ≠ ∞) :
    Q {ω | a < Y ω} ≤ Q univ / b + Q {ω | a / b < X ω} := by
  have h_sub : {ω | a < Y ω} ⊆ {ω | b ≤ Y ω / X ω} ∪ {ω | a / b < X ω} := by
    intro ω hω
    by_cases h : b ≤ Y ω / X ω
    · exact .inl h
    · refine .inr ?_
      rw [mem_ofPred_eq, ENNReal.div_lt_iff (.inl hb0) (.inl hb), mul_comm]
      exact hω.trans_le ((ENNReal.div_le_iff_le_mul (.inr hb) (.inr hb0)).mp (not_le.mp h).le)
  calc Q {ω | a < Y ω}
  _ ≤ Q {ω | b ≤ Y ω / X ω} + Q {ω | a / b < X ω} := (measure_mono h_sub).trans
    (measure_union_le _ _)
  _ ≤ (∫⁻ ω, Y ω / X ω ∂Q) / b + Q {ω | a / b < X ω} := by
    gcongr
    exact meas_ge_le_lintegral_div (hY.measurable.div hX.measurable).aemeasurable hb0 hb
  _ ≤ Q univ / b + Q {ω | a / b < X ω} := by
    gcongr
    exact hX.lintegral_div_le_measure_univ hY

/-- **E-variables are bounded in probability when the numeraire is finite** [LRR25, Theorem 2.6].
For a finite measure `Q`, if a numeraire is `Q`-almost surely finite, then
`⨆ Y, Q {a < Y} → 0` as `a → ∞`, the supremum over the e-variables `Y`. -/
lemma IsNumeraire.tendsto_iSup_measure_lt [IsFiniteMeasure Q] (hX : IsNumeraire X S Q)
    (hX_top : ∀ᵐ ω ∂Q, X ω ≠ ∞) :
    Tendsto (fun a : ℝ≥0 ↦ ⨆ (Y) (_ : IsEVar Y S), Q {ω | (a : ℝ≥0∞) < Y ω}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hε_top
  · exact Eventually.of_forall fun _ ↦ le_top
  -- Step 1: choose `b = n` with `Q univ / n ≤ ε / 2`.
  have hε2 : ε / 2 / Q univ ≠ 0 := by
    simp [ENNReal.div_eq_zero_iff, hε.ne', measure_ne_top]
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hε2
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by
    rintro h
    simp [h] at hn
  have h_first : Q univ / n ≤ ε / 2 := by
    rw [div_eq_mul_inv]
    calc Q univ * (n : ℝ≥0∞)⁻¹ ≤ Q univ * (ε / 2 / Q univ) := by gcongr
      _ ≤ ε / 2 := ENNReal.mul_div_le
  -- Step 2: `Q (a / n < X) ≤ ε / 2` for large `a`.
  have h_lim : Tendsto (fun a : ℝ≥0 ↦ Q {ω | ((a / n : ℝ≥0) : ℝ≥0∞) < X ω}) atTop (𝓝 0) := by
    have h := tendsto_measure_lt_atTop (μ := Q) hX.measurable.aemeasurable
    have h0 : Q {ω | X ω = ∞} = 0 := by simpa only [ne_eq, not_not] using ae_iff.mp hX_top
    rw [h0] at h
    exact h.comp (tendsto_id.atTop_div_const (by exact_mod_cast pos_iff_ne_zero.mpr hn0))
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp h_lim) (ε / 2) (by simpa using hε.ne')]
    with a ha
  refine iSup₂_le fun Y hY ↦ (hX.measure_lt_le hY a hn0 (ENNReal.natCast_ne_top n)).trans ?_
  rw [← ENNReal.add_halves ε]
  refine add_le_add h_first (le_trans (le_of_eq ?_) ha)
  rw [ENNReal.coe_div (by exact_mod_cast hn0)]
  simp

/-- **E-variables are bounded in probability exactly when they are almost surely finite**
[LRR25, Theorem 2.6]. For a finite measure `Q` and a null of measures of mass at most one,
`⨆ Y, Q {a < Y} → 0` as `a → ∞` exactly when every e-variable is `Q`-almost surely finite. -/
lemma tendsto_iSup_measure_lt_iff_forall_isEVar_ae_ne_top [IsFiniteMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) :
    Tendsto (fun a : ℝ≥0 ↦ ⨆ (Y) (_ : IsEVar Y S), Q {ω | (a : ℝ≥0∞) < Y ω}) atTop (𝓝 0) ↔
      ∀ Y, IsEVar Y S → ∀ᵐ ω ∂Q, Y ω ≠ ∞ := by
  refine ⟨fun h _ hY ↦ ae_ne_top_of_tendsto_iSup_measure_lt h hY, fun h ↦ ?_⟩
  obtain ⟨X, hX⟩ := exists_isNumeraire Q S hS
  exact hX.tendsto_iSup_measure_lt (h X hX.isEVar)

/-- **E-variables are bounded in probability exactly under absolute continuity**
[LRR25, Theorem 2.6]. For a finite measure `Q` and a null of measures of mass at most one,
`⨆ Y, Q {a < Y} → 0` as `a → ∞` exactly when `Q` is absolutely continuous with respect to `S`. -/
lemma tendsto_iSup_measure_lt_iff_absolutelyContinuousSet [IsFiniteMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) :
    Tendsto (fun a : ℝ≥0 ↦ ⨆ (Y) (_ : IsEVar Y S), Q {ω | (a : ℝ≥0∞) < Y ω}) atTop (𝓝 0) ↔
      Q.AbsolutelyContinuousSet S := by
  rw [tendsto_iSup_measure_lt_iff_forall_isEVar_ae_ne_top hS,
    absolutelyContinuousSet_iff_forall_isEVar_ae_ne_top]

end ProbabilityTheory
