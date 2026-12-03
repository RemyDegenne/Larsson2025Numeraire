/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Numeraire
import Statlib.ForMathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# The reverse information projection of a simple null

Additions to `LMLExplore.EValues.Numeraire`. For a simple null `{P}` and any finite alternative
`Q`, LMLExplore's `ProbabilityTheory.isNumeraire_piecewise_rnDeriv_cond` gives the numeraire: `∞`
on a measurable `P`-null set `N` off which `Q` is absolutely continuous with respect to `P`, and
the likelihood ratio of `Q[|Nᶜ]` to `P` off `N` [LRR25, Corollary 3.15]. The reverse information
projection is then `Q(Nᶜ)` times the part `Q.withDensity (P.rnDeriv Q)` of `P` absolutely
continuous with respect to `Q`. [LRR25, Corollary 3.15] states that it is the part of `P`
absolutely continuous with respect to `Q`, without the factor `Q(Nᶜ)`, which holds when
`Q(N) = 0`.

## Main statements

* `ProbabilityTheory.ripr_singleton_eq_smul_withDensity`: the reverse information projection of
  a simple null [LRR25, Corollary 3.15], corrected.

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

public section

open MeasureTheory Set

open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q P : Measure Ω}

/-- **The reverse information projection of a simple null** [LRR25, Corollary 3.15], corrected.
Let `Q` be a finite measure, `P` a probability measure and `N` a measurable `P`-null set such
that the restriction of `Q` to `Nᶜ` is absolutely continuous with respect to `P`. The reverse
information projection of `Q` on `{P}` is `Q(Nᶜ)` times the part `Q.withDensity (P.rnDeriv Q)` of
`P` absolutely continuous with respect to `Q`. -/
lemma ripr_singleton_eq_smul_withDensity [IsFiniteMeasure Q] [IsProbabilityMeasure P]
    {N : Set Ω} (hN : MeasurableSet N) (hPN : P N = 0) (hQN : Q.restrict Nᶜ ≪ P) :
    ripr Q {P} = Q Nᶜ • Q.withDensity (P.rnDeriv Q) := by
  classical
  have hνP : Q[|Nᶜ] ≪ P := Measure.smul_absolutelyContinuous.trans hQN
  have hX := isNumeraire_piecewise_rnDeriv_cond hN hPN hQN
  rw [hX.ripr_eq (by simp), ← withDensity_smul _ (Measure.measurable_rnDeriv _ _)]
  refine withDensity_congr_ae ?_
  -- Step 1: on `N`, both densities vanish, `Q`-almost surely.
  have h_N : ∀ᵐ ω ∂Q.restrict N,
      (N.piecewise (fun _ ↦ ∞) ((Q[|Nᶜ]).rnDeriv P) ω)⁻¹ = (Q Nᶜ • P.rnDeriv Q) ω := by
    have h_zero : ∫⁻ ω in N, P.rnDeriv Q ω ∂Q = 0 :=
      le_antisymm ((Measure.setLIntegral_rnDeriv_le N).trans_eq hPN) zero_le
    rw [setLIntegral_eq_zero_iff hN (Measure.measurable_rnDeriv _ _)] at h_zero
    filter_upwards [(ae_restrict_iff' hN).mpr h_zero, ae_restrict_mem hN] with ω hω hωN
    simp [hω, hωN]
  -- Step 2: off `N`, the inverse of the likelihood ratio of `Q[|Nᶜ]` to `P` is `Q(Nᶜ)` times the
  -- density of `P` with respect to `Q`.
  have h_Nc : ∀ᵐ ω ∂Q.restrict Nᶜ,
      (N.piecewise (fun _ ↦ ∞) ((Q[|Nᶜ]).rnDeriv P) ω)⁻¹ = (Q Nᶜ • P.rnDeriv Q) ω := by
    rcases eq_or_ne (Q Nᶜ) 0 with h0 | h0
    · simp [Measure.restrict_eq_zero.mpr h0]
    have hP_restrict : P.restrict Nᶜ = P :=
      Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.mp hPN)
    have h_ac : Q.restrict Nᶜ ≪ Q[|Nᶜ] := Measure.absolutelyContinuous_smul (by simp)
    have h_smul := Measure.rnDeriv_smul_right_of_ne_top P (Q.restrict Nᶜ) (r := (Q Nᶜ)⁻¹)
      (by simp) (by simpa using h0)
    rw [inv_inv, ← cond] at h_smul
    filter_upwards [ae_restrict_mem hN.compl, h_ac.ae_le (Measure.inv_rnDeriv hνP), h_smul,
      hP_restrict ▸ Measure.rnDeriv_restrict_restrict P Q hN.compl] with ω hωN h_inv h_smul h_res
    rw [piecewise_eq_of_notMem _ _ _ hωN, ← Pi.inv_apply, h_inv, h_smul, Pi.smul_apply,
      Pi.smul_apply, h_res]
  have h_ae := ae_add_measure_iff.mpr ⟨h_N, h_Nc⟩
  rwa [Measure.restrict_add_restrict_compl hN] at h_ae

end ProbabilityTheory
