/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Statlib.EValues.RIPr
public import LMLExplore.MeasureTheory.Measure.AbsolutelyContinuousSet
import Larsson2025Numeraire.ForLMLExplore.EValues.Numeraire.Duality

/-!
# Theorem 3.6: duality for an absolutely continuous alternative

When `Q` is absolutely continuous with respect to the null, the reverse information projection
`P*` is the element of the effective null equivalent to `Q` characterized by
`E_Q[dP^a/dP*] ≤ 1`, or by `E_Q[log (dP^a/dP*)] ≤ 0`, for every member `P` of the effective null,
`P^a` being the part of `P` absolutely continuous with respect to `Q`, whose density with respect
to `P*` is `P.rnDeriv P*`. Strong duality holds: the expected logarithm of the numeraire, the
largest expected logarithm of an e-variable, the smallest relative entropy from `Q` to the
effective null and the relative entropy from `Q` to `P*` coincide [LRR25, Theorem 3.6, (3.3)].
The relative entropy `H(Q ∣ P)` of [LRR25, (3.1)] is Statlib's `ProbabilityTheory.klIntegral Q P`,
infinite unless `Q ≪ P`, and expected logarithms are extended integrals `∫ᵉ`, `-∞` when the
negative part is not integrable.

## Main statements

* `Larsson2025Numeraire.theorem_3_6_tfae`: the three characterizations of the reverse
  information projection [LRR25, Theorem 3.6].
* `Larsson2025Numeraire.theorem_3_6_duality`: strong duality [LRR25, Theorem 3.6, (3.3)].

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

/-- **Theorem 3.6, characterization** [LRR25, Theorem 3.6]. Let `Q` be absolutely continuous with
respect to `S`, and `R` a member of the effective null equivalent to `Q`. The following are
equivalent: `R` is the reverse information projection; `E_Q[dP^a/dR] ≤ 1` for every member `P` of
the effective null; `E_Q[log (dP^a/dR)] ≤ 0` for every member `P` of the effective null. The
hypothesis that `Q` is absolutely continuous with respect to `S` is not needed: it follows from
`Q ≪ R` and `R` in the effective null. -/
theorem theorem_3_6_tfae (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hQS : Q.AbsolutelyContinuousSet S)
    {R : Measure Ω} (hR : R ∈ effectiveSet S) (hRQ : R ≪ Q) (hQR : Q ≪ R) :
    List.TFAE [R = ripr Q S,
      ∀ P ∈ effectiveSet S, ∫⁻ ω, P.rnDeriv R ω ∂Q ≤ 1,
      ∀ P ∈ effectiveSet S, ∫ᵉ ω, ENNReal.log (P.rnDeriv R ω) ∂Q ≤ 0] := by
  -- `hQS` follows from `hR` and `hQR`; it stays in the statement, as in the paper
  have _ := hQS
  exact tfae_eq_ripr (fun P hP ↦ (hS P hP).measure_univ.le) hR hRQ hQR

/-- **Theorem 3.6, strong duality** [LRR25, Theorem 3.6, (3.3)]. For a numeraire `X`,
`E_Q[log X] = sup_Y E_Q[log Y] = inf_{P ∈ 𝒫_eff} H(Q ∣ P) = H(Q ∣ P*)`, the supremum over the
e-variables and `P*` the reverse information projection. The paper assumes `Q` absolutely
continuous with respect to `S`, which is not needed (Theorem 3.13). -/
theorem theorem_3_6_duality (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hX : IsNumeraire X S Q) :
    ∫ᵉ ω, ENNReal.log (X ω) ∂Q = ⨆ (Y) (_ : IsEVar Y S), ∫ᵉ ω, ENNReal.log (Y ω) ∂Q ∧
      ⨆ (Y) (_ : IsEVar Y S), ∫ᵉ ω, ENNReal.log (Y ω) ∂Q = ⨅ P ∈ effectiveSet S, klIntegral Q P ∧
      ⨅ P ∈ effectiveSet S, klIntegral Q P = klIntegral Q (ripr Q S) := by
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦ (hS P hP).measure_univ.le
  have hmax : maxUtility Q S logUtility = ⨆ (Y) (_ : IsEVar Y S), ∫ᵉ ω, ENNReal.log (Y ω) ∂Q :=
    rfl
  exact ⟨hX.maxUtility_eq_eintegral.symm.trans hmax,
    hmax.symm.trans (maxUtility_eq_iInf_klIntegral_effectiveSet hS1),
    (maxUtility_eq_iInf_klIntegral_effectiveSet hS1).symm.trans (maxUtility_eq_klIntegral_ripr hS1)⟩

end Larsson2025Numeraire
