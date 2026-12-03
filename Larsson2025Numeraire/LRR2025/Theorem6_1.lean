/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Larsson2025Numeraire.LRR2025.Defs
public import LMLExplore.EValues.Utility.Power
import Larsson2025Numeraire.ForLMLExplore.EValues.Utility.Power
import Statlib.EValues.NumeraireExistence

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

The proofs specialize LMLExplore's duality for the power utility and the library results of
`Larsson2025Numeraire.ForLMLExplore.EValues.Utility.Power`: the maximizer is Statlib's numeraire
for the power utility, the affinity `∫⁻ (dP/dQ) ^ (1 - γ⁻¹) ∂Q` is maximized where `R_{1/γ}(Q ∣ ·)`
is minimized, and uniqueness comes from strict convexity of `x ↦ x ^ (1 - γ)` and strict concavity
of `x ↦ x ^ (1 - γ⁻¹)`.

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

omit [IsProbabilityMeasure Q] in
/-- For `γ > 1`, the Rényi divergence `R_{1/γ}(Q ∣ ·)` compares as the reverse of the affinity
`∫⁻ (dP/dQ) ^ (1 - γ⁻¹) ∂Q`, of which it is a decreasing function. -/
private lemma renyiDivAC_inv_le_iff {γ : ℝ} (hγ : 1 < γ) {P P' : Measure Ω} :
    renyiDivAC γ⁻¹ Q P ≤ renyiDivAC γ⁻¹ Q P' ↔
      ∫⁻ ω, P'.rnDeriv Q ω ^ (1 - γ⁻¹) ∂Q ≤ ∫⁻ ω, P.rnDeriv Q ω ^ (1 - γ⁻¹) ∂Q := by
  have hk : (γ⁻¹ - 1)⁻¹ < 0 := inv_lt_zero.2 (sub_neg.2 (inv_lt_one_of_one_lt₀ hγ))
  have h_cancel (x : EReal) :
      ((((γ⁻¹ - 1)⁻¹ : ℝ) : EReal) * x) * (((γ⁻¹ - 1)⁻¹)⁻¹ : ℝ) = x := by
    rw [mul_comm, ← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hk.ne, EReal.coe_one, one_mul]
  unfold renyiDivAC
  rw [← ENNReal.log_le_log_iff]
  constructor
  · intro h
    have h' := EReal.mul_le_mul_of_nonpos_right h
      (EReal.coe_nonpos.2 (inv_nonpos.2 hk.le) : (((γ⁻¹ - 1)⁻¹)⁻¹ : ℝ) ≤ (0 : EReal))
    rwa [h_cancel, h_cancel] at h'
  · intro h
    rw [mul_comm, mul_comm (((γ⁻¹ - 1)⁻¹ : ℝ) : EReal)]
    exact EReal.mul_le_mul_of_nonpos_right h (EReal.coe_nonpos.2 hk.le)

/-- The members of a null of probability measures have mass at most `1`. -/
private lemma measure_univ_le_one (hS : ∀ P ∈ S, IsProbabilityMeasure P) :
    ∀ P ∈ S, P univ ≤ 1 :=
  fun P hP ↦ (@measure_univ _ _ P (hS P hP)).le

omit [IsProbabilityMeasure Q] in
/-- The measure of density `X ^ (-γ) / c` with respect to `Q` is the measure of density
`c⁻¹ X ^ (-γ)`, the form of LMLExplore. -/
private lemma withDensity_rpow_neg_div_eq (γ : ℝ) (X : Ω → ℝ≥0∞) :
    (Q.withDensity fun ω ↦ X ω ^ (-γ) / ∫⁻ ω', X ω' ^ (1 - γ) ∂Q)
      = Q.withDensity fun ω ↦ (∫⁻ ω', X ω' ^ (1 - γ) ∂Q)⁻¹ * X ω ^ (-γ) := by
  congr 1
  funext ω
  rw [div_eq_mul_inv, mul_comm]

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
  have hS' := measure_univ_le_one hS
  obtain ⟨Y, hY⟩ := (isEVarClass_isEVar S hS').exists_isNumeraireFor (U := powerUtility γ hγ)
    (b := 0) (fun x ↦ by simpa using powerUtility_le_zero x) Q
  refine ⟨Y, hY.mem, hY.isMaxOn_powerUtility, ?_, ?_⟩
  · rw [withDensity_rpow_neg_div_eq]
    exact hY.withDensity_rpow_neg_mem_effectiveSet hS'
  · rw [withDensity_rpow_neg_div_eq]
    exact isMinOn_iff.2 fun P hP ↦ (renyiDivAC_inv_le_iff hγ).2
      (isMaxOn_iff.1 (hY.isMaxOn_lintegral_rnDeriv_rpow hS') P hP)

/-- **Theorem 6.1, duality** [LRR25, Theorem 6.1, (6.3)]. For `γ > 1`,
`sup_X E_Q[U(X)] = exp((1 - γ) inf_{P ∈ 𝒫_eff} R_{1/γ}(Q ∣ P)) / (1 - γ)`, the supremum over the
e-variables, with `U(x) = x^(1 - γ) / (1 - γ)`. -/
theorem theorem_6_1_duality {γ : ℝ} (hγ : 1 < γ) (hS : ∀ P ∈ S, IsProbabilityMeasure P) :
    ⨆ (Y) (_ : IsEVar Y S), ∫ᵉ ω, powerUtility γ hγ (Y ω) ∂Q =
      (((1 - γ)⁻¹ : ℝ) : EReal) *
        EReal.exp (((1 - γ : ℝ) : EReal) * ⨅ P ∈ effectiveSet S, renyiDivAC γ⁻¹ Q P) := by
  obtain ⟨X, hX, hmax, hP, hmin⟩ := theorem_6_1_exists (Q := Q) hγ hS
  have hc : ∫⁻ ω, X ω ^ (1 - γ) ∂Q ≠ ∞ :=
    ((lintegral_rpow_le_measure_univ_of_isMaxOn (measure_univ_le_one hS) hmax).trans_lt
      (measure_lt_top Q univ)).ne
  have h_sup : ⨆ (Y) (_ : IsEVar Y S), ∫ᵉ ω, powerUtility γ hγ (Y ω) ∂Q
      = ∫ᵉ ω, powerUtility γ hγ (X ω) ∂Q :=
    le_antisymm (iSup₂_le fun Y hY ↦ isMaxOn_iff.1 hmax Y hY)
      (le_iSup₂ (f := fun Y (_ : IsEVar Y S) ↦ ∫ᵉ ω, powerUtility γ hγ (Y ω) ∂Q) X hX)
  have h_inf : ⨅ P ∈ effectiveSet S, renyiDivAC γ⁻¹ Q P
      = renyiDivAC γ⁻¹ Q (Q.withDensity fun ω ↦ X ω ^ (-γ) / ∫⁻ ω', X ω' ^ (1 - γ) ∂Q) :=
    le_antisymm (iInf₂_le _ hP) (le_iInf₂ fun P hP ↦ isMinOn_iff.1 hmin P hP)
  rw [h_sup, h_inf, eintegral_powerUtility, renyiDivAC, withDensity_rpow_neg_div_eq,
    lintegral_rnDeriv_withDensity_inv_mul_rpow_neg hγ hX.measurable hc, ENNReal.log_rpow,
    ← mul_assoc, ← mul_assoc, ← EReal.coe_mul, ← EReal.coe_mul,
    show (1 - γ) * (γ⁻¹ - 1)⁻¹ * γ⁻¹ = 1 by
      field_simp [show γ ≠ 0 by linarith, show 1 - γ ≠ 0 by linarith],
    EReal.coe_one, one_mul, ENNReal.exp_log,
    ← EReal.coe_ennreal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc),
    ← EReal.coe_ennreal_toReal hc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.2 (by linarith)), ← EReal.coe_neg, ← EReal.coe_mul]
  congr 1
  rw [← neg_mul, ← inv_neg, neg_sub]

/-- **Theorem 6.1, uniqueness of the maximizer** [LRR25, Theorem 6.1]. For `γ > 1`, two
e-variables that maximize the expected power utility are `Q`-almost surely equal. -/
theorem theorem_6_1_ae_eq {γ : ℝ} (hγ : 1 < γ) (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    {X' : Ω → ℝ≥0∞} (hX : IsEVar X S)
    (hmax : IsMaxOn (fun Y ↦ ∫ᵉ ω, powerUtility γ hγ (Y ω) ∂Q) {Y | IsEVar Y S} X)
    (hX' : IsEVar X' S)
    (hmax' : IsMaxOn (fun Y ↦ ∫ᵉ ω, powerUtility γ hγ (Y ω) ∂Q) {Y | IsEVar Y S} X') :
    X =ᵐ[Q] X' :=
  ae_eq_of_isMaxOn_powerUtility (measure_univ_le_one hS) hX hmax hX' hmax'

/-- **Theorem 6.1, uniqueness of the minimizer** [LRR25, Theorem 6.1]. For `γ > 1`, two members of
the effective null absolutely continuous with respect to `Q` that minimize `R_{1/γ}(Q ∣ ·)` over the
effective null are equal. -/
theorem theorem_6_1_eq {γ : ℝ} (hγ : 1 < γ) (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    {P P' : Measure Ω} (hP : P ∈ effectiveSet S) (hPQ : P ≪ Q)
    (hmin : IsMinOn (renyiDivAC γ⁻¹ Q) (effectiveSet S) P) (hP' : P' ∈ effectiveSet S)
    (hP'Q : P' ≪ Q) (hmin' : IsMinOn (renyiDivAC γ⁻¹ Q) (effectiveSet S) P') :
    P = P' := by
  have hS' := measure_univ_le_one hS
  have : IsFiniteMeasure P := isFiniteMeasure_of_mem_effectiveSet hS' hP
  have : IsFiniteMeasure P' := isFiniteMeasure_of_mem_effectiveSet hS' hP'
  have hmax {R : Measure Ω} (hR : IsMinOn (renyiDivAC γ⁻¹ Q) (effectiveSet S) R) :
      IsMaxOn (fun R ↦ ∫⁻ ω, R.rnDeriv Q ω ^ (1 - γ⁻¹) ∂Q) (effectiveSet S) R :=
    isMaxOn_iff.2 fun R' hR' ↦ (renyiDivAC_inv_le_iff hγ).1 (isMinOn_iff.1 hR R' hR')
  exact eq_of_isMaxOn_lintegral_rnDeriv_rpow convex_effectiveSet
    (sub_pos.2 (inv_lt_one_of_one_lt₀ hγ)) (sub_lt_self _ (inv_pos.2 (by linarith))) hP hPQ
    (hmax hmin) hP' hP'Q (hmax hmin')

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
  rw [withDensity_rpow_neg_div_eq]
  exact ae_eq_rnDeriv_withDensity_inv_mul_rpow_neg hγ hX.measurable
    ((lintegral_rpow_le_measure_univ_of_isMaxOn (measure_univ_le_one hS) hmax).trans_lt
      (measure_lt_top Q univ)).ne

end Larsson2025Numeraire
