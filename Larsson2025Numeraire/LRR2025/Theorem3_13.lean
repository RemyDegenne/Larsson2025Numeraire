/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Larsson2025Numeraire.LRR2025.Theorem3_6
import Larsson2025Numeraire.ForLMLExplore.EValues.Numeraire.Duality

/-!
# Theorem 3.13: duality for a general alternative

With no assumption on `Q`, let `X*` be a numeraire and `λ* = Q(X* < ∞)`. The reverse information
projection `P*` is equivalent to `Q` on `{X* < ∞}` and belongs to `λ* 𝒫_eff` [LRR25, (3.6)]. Among
the sub-probability measures absolutely continuous with respect to `Q` with this property, it is
characterized by `E_Q[(dP^a/dP*) 𝟙{X* < ∞}] ≤ 1`, or by
`E_Q[log (λ* dP^a/dP*) 𝟙{X* < ∞}] ≤ 0`, for every member `P` of the effective null. Strong duality
[LRR25, (3.3)] holds; when `λ* ∈ (0, 1)` its terms are all infinite, and the conditional
alternative `Q* = Q(· ∣ X* < ∞)` has the numeraire `X*`, the reverse information projection
`P* / λ*` and a strong duality of its own [LRR25, Theorem 3.13, (3.7)]. The equivalence of `P*`
with `Q` on `{X* < ∞}` is that of the restrictions of `P*` and `Q` to that set; `P*` lives on it.

## Main statements

* `Larsson2025Numeraire.theorem_3_13_ripr`: the reverse information projection satisfies
  [LRR25, (3.6)] [LRR25, Theorem 3.13].
* `Larsson2025Numeraire.theorem_3_13_tfae`: the three characterizations [LRR25, Theorem 3.13].
* `Larsson2025Numeraire.theorem_3_13_duality`: strong duality [LRR25, Theorem 3.13, (3.3)].
* `Larsson2025Numeraire.theorem_3_13_cond`: the conditional alternative [LRR25, Theorem 3.13,
  (3.7)].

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

/-- **Theorem 3.13, the reverse information projection** [LRR25, Theorem 3.13, (3.6)]. For a
numeraire `X`, the reverse information projection is equivalent to `Q` on `{X < ∞}`, vanishes off
it, and is `Q(X < ∞)` times a member of the effective null. -/
theorem theorem_3_13_ripr (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hX : IsNumeraire X S Q) :
    (ripr Q S ≪ Q.restrict {ω | X ω ≠ ∞} ∧ Q.restrict {ω | X ω ≠ ∞} ≪ ripr Q S) ∧
      ∃ P ∈ effectiveSet S, ripr Q S = Q {ω | X ω ≠ ∞} • P := by
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦ (hS P hP).measure_univ.le
  exact ⟨⟨hX.ripr_absolutelyContinuous_restrict hS1, hX.restrict_absolutelyContinuous_ripr hS1⟩,
    _, hX.inv_smul_ripr_mem_effectiveSet hS1, hX.ripr_eq_smul hS1⟩

/-- **Theorem 3.13, characterization** [LRR25, Theorem 3.13]. Let `X` be a numeraire and `R` a
sub-probability measure absolutely continuous with respect to `Q`, equivalent to `Q` on `{X < ∞}`
and equal to `Q(X < ∞)` times a member of the effective null. The following are equivalent: `R` is
the reverse information projection; `E_Q[(dP^a/dR) 𝟙{X < ∞}] ≤ 1` for every member `P` of the
effective null; `E_Q[log (Q(X < ∞) dP^a/dR) 𝟙{X < ∞}] ≤ 0` for every member `P` of the effective
null. The hypotheses that `R` has mass at most one and that its restriction to `{X < ∞}` is
absolutely continuous with respect to that of `Q` are not needed. -/
theorem theorem_3_13_tfae (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hX : IsNumeraire X S Q)
    {R : Measure Ω} (hR1 : R univ ≤ 1) (hRQ : R ≪ Q)
    (hReq : R.restrict {ω | X ω ≠ ∞} ≪ Q.restrict {ω | X ω ≠ ∞} ∧
      Q.restrict {ω | X ω ≠ ∞} ≪ R.restrict {ω | X ω ≠ ∞})
    (hRS : ∃ P ∈ effectiveSet S, R = Q {ω | X ω ≠ ∞} • P) :
    List.TFAE [R = ripr Q S,
      ∀ P ∈ effectiveSet S, ∫⁻ ω in {ω | X ω ≠ ∞}, P.rnDeriv R ω ∂Q ≤ 1,
      ∀ P ∈ effectiveSet S,
        ∫ᵉ ω in {ω | X ω ≠ ∞}, ENNReal.log (Q {ω | X ω ≠ ∞} * P.rnDeriv R ω) ∂Q ≤ 0] := by
  -- `hR1` is not needed; it stays in the statement, as in the paper
  have _ := hR1
  exact hX.tfae_eq_ripr (fun P hP ↦ (hS P hP).measure_univ.le) hRQ
    (hReq.2.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)) hRS

/-- **Theorem 3.13, strong duality** [LRR25, Theorem 3.13, (3.3)]. For any alternative `Q` and a
numeraire `X`, `E_Q[log X] = sup_Y E_Q[log Y] = inf_{P ∈ 𝒫_eff} H(Q ∣ P) = H(Q ∣ P*)`, the
supremum over the e-variables and `P*` the reverse information projection. -/
theorem theorem_3_13_duality (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hX : IsNumeraire X S Q) :
    ∫ᵉ ω, ENNReal.log (X ω) ∂Q = ⨆ (Y) (_ : IsEVar Y S), ∫ᵉ ω, ENNReal.log (Y ω) ∂Q ∧
      ⨆ (Y) (_ : IsEVar Y S), ∫ᵉ ω, ENNReal.log (Y ω) ∂Q = ⨅ P ∈ effectiveSet S, klIntegral Q P ∧
      ⨅ P ∈ effectiveSet S, klIntegral Q P = klIntegral Q (ripr Q S) :=
  theorem_3_6_duality hS hX

/-- **Theorem 3.13, the conditional alternative** [LRR25, Theorem 3.13, (3.7)]. Let `X` be a
numeraire with `λ = Q(X < ∞) ∈ (0, 1)` and `Q* = Q(· ∣ X < ∞)`. Then `X` is a numeraire under
`Q*`, the reverse information projection of `Q*` is `λ⁻¹` times that of `Q`, and
`E_{Q*}[log X] = sup_Y E_{Q*}[log Y] = inf_{P ∈ 𝒫_eff} H(Q* ∣ P) = H(Q* ∣ P*/λ)`. The hypothesis
`λ < 1` is not needed. -/
theorem theorem_3_13_cond (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hX : IsNumeraire X S Q)
    (h0 : 0 < Q {ω | X ω ≠ ∞}) (h1 : Q {ω | X ω ≠ ∞} < 1) :
    IsNumeraire X S Q[|{ω | X ω ≠ ∞}] ∧
      ripr Q[|{ω | X ω ≠ ∞}] S = (Q {ω | X ω ≠ ∞})⁻¹ • ripr Q S ∧
      ∫ᵉ ω, ENNReal.log (X ω) ∂Q[|{ω | X ω ≠ ∞}] =
        ⨆ (Y) (_ : IsEVar Y S), ∫ᵉ ω, ENNReal.log (Y ω) ∂Q[|{ω | X ω ≠ ∞}] ∧
      ⨆ (Y) (_ : IsEVar Y S), ∫ᵉ ω, ENNReal.log (Y ω) ∂Q[|{ω | X ω ≠ ∞}] =
        ⨅ P ∈ effectiveSet S, klIntegral Q[|{ω | X ω ≠ ∞}] P ∧
      ⨅ P ∈ effectiveSet S, klIntegral Q[|{ω | X ω ≠ ∞}] P =
        klIntegral Q[|{ω | X ω ≠ ∞}] ((Q {ω | X ω ≠ ∞})⁻¹ • ripr Q S) := by
  -- `h1` is not needed; it stays in the statement, as in the paper
  have _ := h1
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦ (hS P hP).measure_univ.le
  have : IsProbabilityMeasure Q[|{ω | X ω ≠ ∞}] := cond_isProbabilityMeasure h0.ne'
  rw [← hX.ripr_cond_ne_top hS1]
  exact ⟨hX.cond_ne_top, rfl, theorem_3_6_duality hS hX.cond_ne_top⟩

end Larsson2025Numeraire
