/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Larsson2025Numeraire.LRR2025.Defs
public import LMLExplore.EValues.Utility.Power

/-!
# Theorem 6.1: the reverse Rényi projection

For `γ > 1` and the power utility `U(x) = x^(1 - γ) / (1 - γ)` (LMLExplore's
`ProbabilityTheory.powerUtility γ`), the largest expected utility of an e-variable is
`exp((1 - γ) inf_{P ∈ 𝒫_eff} R_{1/γ}(Q ∣ P)) / (1 - γ)`, with the Rényi divergence `R_{1/γ}` of
[LRR25, §6] (`Larsson2025Numeraire.renyiDivAC`). The supremum and the infimum are attained by an
e-variable `X*_γ` and by `P*_γ`, with `dP*_γ/dQ = (X*_γ)^(-γ) / E_Q[(X*_γ)^(1 - γ)]` [LRR25, (6.2)];
`X*_γ` is the `Q`-almost surely unique maximizer and `P*_γ` the unique minimizer among the
members of the effective null absolutely continuous with respect to `Q`; and
`X*_γ = (dP*_γ/dQ)^(-1/γ) / E_Q[(dP*_γ/dQ)^(1 - 1/γ)]` [LRR25, (6.4)] [LRR25, Theorem 6.1]. When
`X*_γ` is infinite `Q`-almost surely, `P*_γ` is `0`, which the formula gives, `0 / 0` being `0` in
`ℝ≥0∞`.

## Main statements

* `Larsson2025Numeraire.theorem_6_1_duality`, `Larsson2025Numeraire.theorem_6_1_exists`,
  `Larsson2025Numeraire.theorem_6_1_ae_eq`, `Larsson2025Numeraire.theorem_6_1_eq`,
  `Larsson2025Numeraire.theorem_6_1_formula`: [LRR25, Theorem 6.1].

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

/-- **Theorem 6.1, duality** [LRR25, Theorem 6.1, (6.3)]. For `γ > 1`,
`sup_X E_Q[U(X)] = exp((1 - γ) inf_{P ∈ 𝒫_eff} R_{1/γ}(Q ∣ P)) / (1 - γ)`, the supremum over the
e-variables, with `U(x) = x^(1 - γ) / (1 - γ)`. -/
theorem theorem_6_1_duality {γ : ℝ} (hγ : 1 < γ) (hS : ∀ P ∈ S, IsProbabilityMeasure P) :
    ⨆ (Y) (_ : IsEVar Y S), ∫ᵉ ω, powerUtility γ hγ (Y ω) ∂Q =
      (((1 - γ)⁻¹ : ℝ) : EReal) *
        EReal.exp (((1 - γ : ℝ) : EReal) * ⨅ P ∈ effectiveSet S, renyiDivAC γ⁻¹ Q P) := by
  sorry

/-- **Theorem 6.1, attainment** [LRR25, Theorem 6.1, (6.2)]. For `γ > 1`, some e-variable `X`
maximizes the expected power utility, and the measure `P` with
`dP/dQ = X^(-γ) / E_Q[X^(1 - γ)]` belongs to the effective null and minimizes `R_{1/γ}(Q ∣ ·)`
over it. -/
theorem theorem_6_1_exists {γ : ℝ} (hγ : 1 < γ) (hS : ∀ P ∈ S, IsProbabilityMeasure P) :
    ∃ X, IsEVar X S ∧
      IsMaxOn (fun Y ↦ ∫ᵉ ω, powerUtility γ hγ (Y ω) ∂Q) {Y | IsEVar Y S} X ∧
      Q.withDensity (fun ω ↦ X ω ^ (-γ) / ∫⁻ ω', X ω' ^ (1 - γ) ∂Q) ∈ effectiveSet S ∧
      IsMinOn (renyiDivAC γ⁻¹ Q) (effectiveSet S)
        (Q.withDensity fun ω ↦ X ω ^ (-γ) / ∫⁻ ω', X ω' ^ (1 - γ) ∂Q) := by
  sorry

/-- **Theorem 6.1, uniqueness of the maximizer** [LRR25, Theorem 6.1]. For `γ > 1`, two
e-variables that maximize the expected power utility are `Q`-almost surely equal. -/
theorem theorem_6_1_ae_eq {γ : ℝ} (hγ : 1 < γ) (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    {X' : Ω → ℝ≥0∞} (hX : IsEVar X S)
    (hmax : IsMaxOn (fun Y ↦ ∫ᵉ ω, powerUtility γ hγ (Y ω) ∂Q) {Y | IsEVar Y S} X)
    (hX' : IsEVar X' S)
    (hmax' : IsMaxOn (fun Y ↦ ∫ᵉ ω, powerUtility γ hγ (Y ω) ∂Q) {Y | IsEVar Y S} X') :
    X =ᵐ[Q] X' := by
  sorry

/-- **Theorem 6.1, uniqueness of the minimizer** [LRR25, Theorem 6.1]. For `γ > 1`, two members of
the effective null absolutely continuous with respect to `Q` that minimize `R_{1/γ}(Q ∣ ·)` over the
effective null are equal. -/
theorem theorem_6_1_eq {γ : ℝ} (hγ : 1 < γ) (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    {P P' : Measure Ω} (hP : P ∈ effectiveSet S) (hPQ : P ≪ Q)
    (hmin : IsMinOn (renyiDivAC γ⁻¹ Q) (effectiveSet S) P) (hP' : P' ∈ effectiveSet S)
    (hP'Q : P' ≪ Q) (hmin' : IsMinOn (renyiDivAC γ⁻¹ Q) (effectiveSet S) P') :
    P = P' := by
  sorry

/-- **Theorem 6.1, the maximizer from the minimizer** [LRR25, Theorem 6.1, (6.4)]. For `γ > 1` and
an e-variable `X` maximizing the expected power utility, with `P` the measure of density
`X^(-γ) / E_Q[X^(1 - γ)]` with respect to `Q`,
`X = (dP/dQ)^(-1/γ) / E_Q[(dP/dQ)^(1 - 1/γ)]` `Q`-almost surely, `∞` where `dP/dQ = 0`. -/
theorem theorem_6_1_formula {γ : ℝ} (hγ : 1 < γ) (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hX : IsEVar X S)
    (hmax : IsMaxOn (fun Y ↦ ∫ᵉ ω, powerUtility γ hγ (Y ω) ∂Q) {Y | IsEVar Y S} X) :
    X =ᵐ[Q] fun ω ↦
      (Q.withDensity fun ω ↦ X ω ^ (-γ) / ∫⁻ ω', X ω' ^ (1 - γ) ∂Q).rnDeriv Q ω ^ (-γ⁻¹) /
        ∫⁻ ω', (Q.withDensity fun ω ↦ X ω ^ (-γ) / ∫⁻ ω', X ω' ^ (1 - γ) ∂Q).rnDeriv Q ω' ^
          (1 - γ⁻¹) ∂Q := by
  sorry

end Larsson2025Numeraire
