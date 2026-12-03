/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Larsson2025Numeraire.ForLMLExplore.EValues.Numeraire.Involution

/-!
# §5.4: symmetric distributions

The null is the set of the symmetric laws on the line, the probability measures invariant under
`z ↦ -z`, LMLExplore's `invariantLaws (fun z ↦ -z)`. Its e-variables are the functions below
`1 + φ` for an odd function `φ`. For an alternative `Q` with a Lebesgue density `q`, the numeraire
is `2 q(z) / (q(z) + q(-z))` and the reverse information projection has density
`(q(z) + q(-z)) / 2` on `{q > 0}`: the part of the symmetrization of `Q` absolutely continuous with
respect to `Q` [LRR25, §5.4]. The library statements `ProbabilityTheory.isNumeraire_invariantLaws`
and `ProbabilityTheory.ripr_invariantLaws` hold for every measurable involution and every
reference measure invariant under it; with the reference measure `Q + Q ∘ T⁻¹`, they cover the
alternatives without a density, as the paper remarks.

## Main statements

* `Larsson2025Numeraire.example_5_4_isEVar_iff`: the e-variables [LRR25, §5.4].
* `Larsson2025Numeraire.example_5_4`: the numeraire and the reverse information projection
  [LRR25, §5.4].

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Larsson2025Numeraire

/-- **§5.4, the e-variables** [LRR25, §5.4]. The e-variables for the symmetric laws on the line are
the measurable functions `X` with `X ≤ 1 + φ` for an odd function `φ`. As `X` takes values in
`[0, ∞]`, the inequality says that `X` is finite and `(X z).toReal ≤ 1 + φ z`. -/
lemma example_5_4_isEVar_iff {X : ℝ → ℝ≥0∞} :
    IsEVar X (invariantLaws fun z ↦ -z) ↔
      Measurable X ∧ ∃ φ : ℝ → ℝ, (∀ z, φ (-z) = -φ z) ∧ ∀ z, X z ≠ ∞ ∧ (X z).toReal ≤ 1 + φ z := by
  rw [isEVar_invariantLaws_iff measurable_neg neg_involutive]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨φ, hφ, h⟩ z ↦ ?_⟩
  · -- `φ` is half the odd part of `X`
    have h_top : ∀ z, X z ≠ ∞ := fun z ↦ ne_top_of_le_ne_top ENNReal.ofNat_ne_top
      (le_self_add.trans (h z))
    refine ⟨fun z ↦ ((X z).toReal - (X (-z)).toReal) / 2, fun z ↦ by simp only [neg_neg]; ring,
      fun z ↦ ⟨h_top z, ?_⟩⟩
    have h2 := ENNReal.toReal_mono ENNReal.ofNat_ne_top (h z)
    rw [ENNReal.toReal_add (h_top z) (h_top (-z))] at h2
    simp only [ENNReal.toReal_ofNat] at h2
    linarith
  · have h₁ := h z
    have h₂ := h (-z)
    rw [hφ] at h₂
    rw [← ENNReal.ofReal_toReal (h₁.1), ← ENNReal.ofReal_toReal (h₂.1),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by linarith [h₁.2, h₂.2])

/-- **§5.4, the numeraire and the reverse information projection** [LRR25, §5.4]. For a
probability measure `Q` on the line, absolutely continuous with respect to the Lebesgue measure
with density `q`, the numeraire of the symmetric laws is `2 q(z) / (q(z) + q(-z))`, and the
reverse information projection has density `(q(z) + q(-z)) / 2` on `{q ≠ 0}`. -/
lemma example_5_4 {Q : Measure ℝ} [IsProbabilityMeasure Q] (hQ : Q ≪ volume) :
    IsNumeraire (fun z ↦ 2 * Q.rnDeriv volume z / (Q.rnDeriv volume z + Q.rnDeriv volume (-z)))
        (invariantLaws fun z ↦ -z) Q ∧
      ripr Q (invariantLaws fun z ↦ -z) =
        volume.withDensity ({z | Q.rnDeriv volume z ≠ 0}.indicator
          fun z ↦ (Q.rnDeriv volume z + Q.rnDeriv volume (-z)) / 2) := by
  have hQ' : Q = volume.withDensity (Q.rnDeriv volume) :=
    (Measure.withDensity_rnDeriv_eq Q volume hQ).symm
  have hν : (volume : Measure ℝ).map (fun z ↦ -z) = volume := Measure.map_neg_eq_self _
  exact ⟨isNumeraire_invariantLaws measurable_neg neg_involutive hν
      (Measure.measurable_rnDeriv _ _) hQ',
    ripr_invariantLaws measurable_neg neg_involutive hν (Measure.measurable_rnDeriv _ _) hQ'⟩

end Larsson2025Numeraire
