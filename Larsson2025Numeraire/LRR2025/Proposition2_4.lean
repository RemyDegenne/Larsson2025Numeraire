/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Larsson2025Numeraire.LRR2025.Definition2_1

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

## Implementation notes

The proofs translate the paper's log-optimality, with the ratio of [LRR25, (1.1)], into the
log-optimality on the event `{X < ∞}` with the division of `ℝ≥0∞`
(`Larsson2025Numeraire.forall_eintegral_log_ratio_nonpos_iff`), for which
`ProbabilityTheory.isNumeraire_iff_setEIntegral_log_div_nonpos` and
`ProbabilityTheory.ae_eq_of_setEIntegral_log_div_nonpos` prove the proposition, with no assumption
on the expected logarithm of `X`.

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

omit [IsProbabilityMeasure Q] in
/-- The expected logarithm of `Y / X` on `{X < ∞}` is that of the ratio, in the sense of the
paper, of the e-variable equal to `Y` on `{X < ∞}` and to `∞` elsewhere. -/
lemma setEIntegral_log_div_eq_eintegral_log_ratio (hX : Measurable X) (Y : Ω → ℝ≥0∞) :
    ∫ᵉ ω in {ω | X ω ≠ ∞}, ENNReal.log (Y ω / X ω) ∂Q
      = ∫ᵉ ω, ENNReal.log (ratio (if X ω = ∞ then ∞ else Y ω) (X ω)) ∂Q := by
  simp_rw [setEIntegral_ne_top_log_div hX, ratio_ite_top]

omit [IsProbabilityMeasure Q] in
/-- The log-optimality of the paper, `E_Q[log (Y / X)] ≤ 0` for every e-variable `Y` with the ratio
of [LRR25, (1.1)], is the log-optimality on `{X < ∞}` with the division of `ℝ≥0∞`. -/
lemma forall_eintegral_log_ratio_nonpos_iff (hX : IsEVar X S) :
    (∀ Y, IsEVar Y S → ∫ᵉ ω, ENNReal.log (ratio (Y ω) (X ω)) ∂Q ≤ 0) ↔
      ∀ Y, IsEVar Y S → ∫ᵉ ω in {ω | X ω ≠ ∞}, ENNReal.log (Y ω / X ω) ∂Q ≤ 0 := by
  refine ⟨fun h Y hY ↦ ?_, fun h Y hY ↦ ?_⟩
  · rw [setEIntegral_log_div_eq_eintegral_log_ratio hX.measurable]
    exact h _ (hY.ite_eq_top hX)
  · refine le_trans (eintegral_mono fun ω ↦ ?_) ((setEIntegral_log_div_eq_eintegral_log_ratio
      hX.measurable Y).symm.trans_le (h Y hY))
    exact ENNReal.log_monotone (ratio_le_ratio_ite_top _ _)

/-- **Proposition 2.4** [LRR25, Proposition 2.4]. A `Q`-almost surely strictly positive e-variable
`X` is a numeraire exactly when it is log-optimal: `E_Q[log (Y / X)] ≤ 0` for every e-variable `Y`,
the ratio taken with the convention `∞ / ∞ = 1`. -/
theorem proposition_2_4 (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hX : IsEVar X S)
    (hX0 : ∀ᵐ ω ∂Q, X ω ≠ 0) :
    IsNumeraire X S Q ↔
      ∀ Y, IsEVar Y S → ∫ᵉ ω, ENNReal.log (ratio (Y ω) (X ω)) ∂Q ≤ 0 := by
  rw [forall_eintegral_log_ratio_nonpos_iff hX]
  exact isNumeraire_iff_setEIntegral_log_div_nonpos (fun P hP ↦ (hS P hP).measure_univ.le) hX hX0

/-- **Proposition 2.4, uniqueness** [LRR25, Proposition 2.4]. Two `Q`-almost surely strictly
positive log-optimal e-variables are `Q`-almost surely equal: both are numeraires. The
uniqueness holds for any null (`ProbabilityTheory.ae_eq_of_setEIntegral_log_div_nonpos`). -/
theorem proposition_2_4_ae_eq (hS : ∀ P ∈ S, IsProbabilityMeasure P) {X' : Ω → ℝ≥0∞}
    (hX : IsEVar X S) (hX0 : ∀ᵐ ω ∂Q, X ω ≠ 0)
    (hlog : ∀ Y, IsEVar Y S → ∫ᵉ ω, ENNReal.log (ratio (Y ω) (X ω)) ∂Q ≤ 0)
    (hX' : IsEVar X' S) (hX'0 : ∀ᵐ ω ∂Q, X' ω ≠ 0)
    (hlog' : ∀ Y, IsEVar Y S → ∫ᵉ ω, ENNReal.log (ratio (Y ω) (X' ω)) ∂Q ≤ 0) :
    X =ᵐ[Q] X' :=
  ((proposition_2_4 hS hX hX0).mpr hlog).ae_unique ((proposition_2_4 hS hX' hX'0).mpr hlog')

end Larsson2025Numeraire
