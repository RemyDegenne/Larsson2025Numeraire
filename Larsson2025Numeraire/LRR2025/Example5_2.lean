/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Larsson2025Numeraire.ForLMLExplore.EValues.ConstraintNull.Numeraire
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# §5.2: bounded mean

The null is the set of the laws on `[0, 1]` with mean at most `μ ∈ (0, 1/2)`, LMLExplore's
`meanLeNull μ`, and the alternative is the uniform law on `[0, 1]`. The numeraire is
`1 + λ* (Z - μ)`, where `λ* ∈ (0, 1/μ)` solves `(1 + λ (1 - μ)) / (1 - λ μ) = e ^ λ`, and the
reverse information projection belongs to the null [LRR25, §5.2].

The paper maximizes `λ ↦ E_Q[log (1 + λ (Z - μ))]` over `[0, 1/μ]` and checks the first-order
condition [LRR25, (5.2)] with Corollary 4.2 of [LRR25]. The proof here derives the existence of
`λ*` from that of the numeraire instead: every e-variable for the null is below a bet
`1 + λ (Z - μ)` with `λ ∈ [0, 1/μ]` (`ProbabilityTheory.isEVar_meanLeNull_iff`), so the numeraire
is such a bet (`ProbabilityTheory.exists_isNumeraire_meanLeNull`); its ratios to the bets `1` and
`Z / μ` have mean at most `1`, which excludes `λ = 0` (since `E_Q[Z] = 1/2 > μ`) and `λ = 1/μ`
(since `E_Q[μ / Z] = ∞`) and gives the first-order condition. This also proves the conjecture of
the remark of [LRR25, §5.2] on the e-variables.

## Main statements

* `Larsson2025Numeraire.example_5_2`: [LRR25, §5.2], the existence of `λ*`, the numeraire and the
  reverse information projection.
* `Larsson2025Numeraire.example_5_2_of_eq`: [LRR25, §5.2], every solution `λ ∈ (0, 1/μ)` of the
  equation gives the numeraire.

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real unitInterval
open scoped ENNReal

namespace Larsson2025Numeraire

/-- An integral over the unit interval, with the Lebesgue measure, is an interval integral. -/
lemma integral_unitInterval (f : ℝ → ℝ) : ∫ x : I, f x = ∫ x in (0 : ℝ)..1, f x := by
  rw [measurePreserving_subtypeVal.integral_comp measurableEmbedding_subtypeVal,
    intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-- A lower integral over the unit interval, with the Lebesgue measure. -/
lemma lintegral_unitInterval (f : ℝ → ℝ≥0∞) : ∫⁻ x : I, f x = ∫⁻ x in Icc (0 : ℝ) 1, f x :=
  measurePreserving_subtypeVal.lintegral_comp_emb measurableEmbedding_subtypeVal f

/-- Under the uniform law on `[0, 1]`,
`E[1 / (1 + λ (Z - μ))] = λ⁻¹ log ((1 + λ (1 - μ)) / (1 - λ μ))` for `λ ∈ (0, 1/μ)`. -/
lemma integral_inv_one_add_mul_sub {μ l : ℝ} (hμ : 0 < μ) (hl : l ∈ Ioo 0 μ⁻¹) :
    ∫ x : I, (1 + l * ((x : ℝ) - μ))⁻¹ = l⁻¹ * log ((1 + l * (1 - μ)) / (1 - l * μ)) := by
  have hδ : 0 < 1 - l * μ := one_sub_mul_pos hμ ⟨hl.1.le, hl.2⟩
  rw [integral_unitInterval fun x ↦ (1 + l * (x - μ))⁻¹]
  have h_eq : (fun x : ℝ ↦ (1 + l * (x - μ))⁻¹) = fun x ↦ (l * x + (1 - l * μ))⁻¹ := by
    ext x
    ring_nf
  rw [h_eq, intervalIntegral.integral_comp_mul_add (fun y ↦ y⁻¹) hl.1.ne' (1 - l * μ),
    mul_zero, zero_add, mul_one, integral_inv_of_pos hδ (by linarith [hl.1]), smul_eq_mul]
  congr 3
  ring

/-- Under the uniform law on `[0, 1]`, `E[μ / Z] = ∞`: the ratio of the bet `1` to the bet `Z / μ`
has mean more than `1`. -/
lemma one_lt_lintegral_div_ofReal_div {μ : ℝ} (hμ : 0 < μ) :
    1 < ∫⁻ x : I, ENNReal.ofReal (1 + 0 * ((x : ℝ) - μ)) /
      ENNReal.ofReal (1 + μ⁻¹ * ((x : ℝ) - μ)) := by
  set ε := exp (-2 / μ)
  have hε : 0 < ε := exp_pos _
  have hε1 : ε ≤ 1 := exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by norm_num) hμ.le)
  -- the integrand is at least `μ / x`
  have h_le : ∀ x : I, ENNReal.ofReal (μ * (x : ℝ)⁻¹) ≤ ENNReal.ofReal (1 + 0 * ((x : ℝ) - μ)) /
      ENNReal.ofReal (1 + μ⁻¹ * ((x : ℝ) - μ)) := fun x ↦ by
    have h_eq : 1 + μ⁻¹ * ((x : ℝ) - μ) = x / μ := by
      field_simp
      ring
    rcases eq_or_lt_of_le x.property.1 with h0 | hpos
    · simp [← h0]
    rw [h_eq, zero_mul, add_zero, ← ENNReal.ofReal_div_of_pos (div_pos hpos hμ), one_div_div,
      div_eq_mul_inv]
  have h_int : IntegrableOn (fun x : ℝ ↦ μ * x⁻¹) (Icc ε 1) := by
    refine ContinuousOn.integrableOn_Icc (continuousOn_const.mul (continuousOn_inv₀.mono ?_))
    exact fun x hx ↦ (hε.trans_le hx.1).ne'
  calc (1 : ℝ≥0∞) < ENNReal.ofReal 2 := by norm_num
  _ = ENNReal.ofReal (∫ x in Icc ε 1, μ * x⁻¹) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hε1,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hε one_pos, div_eq_mul_inv, one_mul,
      ← exp_neg, log_exp]
    congr 1
    field_simp
  _ = ∫⁻ x in Icc ε 1, ENNReal.ofReal (μ * x⁻¹) :=
    ofReal_integral_eq_lintegral_ofReal h_int
      (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦
        mul_nonneg hμ.le (inv_nonneg.2 (hε.le.trans hx.1)))
  _ ≤ ∫⁻ x in Icc 0 1, ENNReal.ofReal (μ * x⁻¹) :=
    lintegral_mono_set (Icc_subset_Icc_left hε.le)
  _ = ∫⁻ x : I, ENNReal.ofReal (μ * (x : ℝ)⁻¹) :=
    (lintegral_unitInterval fun x ↦ ENNReal.ofReal (μ * x⁻¹)).symm
  _ ≤ _ := lintegral_mono h_le

/-- For `λ ∈ (0, 1/μ)`, the equation `(1 + λ (1 - μ)) / (1 - λ μ) = e ^ λ` is the first-order
condition `E[(Z - μ) / (1 + λ (Z - μ))] = 0` [LRR25, (5.2)] under the uniform law on `[0, 1]`. -/
lemma integral_sub_div_eq_zero_iff {μ l : ℝ} (hμ : 0 < μ) (hl : l ∈ Ioo 0 μ⁻¹) :
    ∫ x : I, ((x : ℝ) - μ) / (1 + l * ((x : ℝ) - μ)) = 0 ↔
      (1 + l * (1 - μ)) / (1 - l * μ) = exp l := by
  have hl' : l ∈ Ico 0 μ⁻¹ := ⟨hl.1.le, hl.2⟩
  have hδ := one_sub_mul_pos hμ hl'
  -- `E[1 / (1 + λ (Z - μ))] = 1 - λ E[(Z - μ) / (1 + λ (Z - μ))]`
  have h := integral_one_add_mul_sub_div hμ (Q := (volume : Measure I)) hl' 0
  simp only [zero_mul, add_zero, one_div, zero_sub] at h
  rw [integral_inv_one_add_mul_sub hμ hl] at h
  have hpos : 0 < (1 + l * (1 - μ)) / (1 - l * μ) := div_pos (by linarith [hl.1]) hδ
  rw [show (1 + l * (1 - μ)) / (1 - l * μ) = exp l ↔
      log ((1 + l * (1 - μ)) / (1 - l * μ)) = l from
    ⟨fun h ↦ by rw [h, log_exp], fun h ↦ by rw [← exp_log hpos, h]⟩]
  constructor
  · intro h0
    rw [h0, mul_zero, add_zero] at h
    exact ((inv_mul_eq_one₀ hl.1.ne').1 h).symm
  · intro h0
    rw [h0, inv_mul_cancel₀ hl.1.ne'] at h
    have : l * ∫ x : I, ((x : ℝ) - μ) / (1 + l * ((x : ℝ) - μ)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hl.1.ne'

/-- **§5.2, every solution gives the numeraire** [LRR25, §5.2]. For `μ > 0` and `λ ∈ (0, 1/μ)`
with `(1 + λ (1 - μ)) / (1 - λ μ) = e ^ λ`, the bet `1 + λ (Z - μ)` is the numeraire of the laws
on `[0, 1]` with mean at most `μ` under the uniform law, and the reverse information projection
belongs to the null. -/
lemma example_5_2_of_eq {μ l : ℝ} (hμ : 0 < μ) (hl : l ∈ Ioo 0 μ⁻¹)
    (h : (1 + l * (1 - μ)) / (1 - l * μ) = exp l) :
    IsNumeraire (fun x : I ↦ ENNReal.ofReal (1 + l * ((x : ℝ) - μ))) (meanLeNull μ) volume ∧
      ripr volume (meanLeNull μ) ∈ meanLeNull μ := by
  have h0 := (integral_sub_div_eq_zero_iff hμ hl).2 h
  exact ⟨isNumeraire_meanLeNull_of_integral_eq_zero hμ ⟨hl.1.le, hl.2⟩ h0,
    ripr_mem_meanLeNull_of_integral_eq_zero hμ ⟨hl.1.le, hl.2⟩ h0⟩

/-- **§5.2, bounded mean** [LRR25, §5.2]. For `μ ∈ (0, 1/2)`, there is `λ* ∈ (0, 1/μ)` with
`(1 + λ* (1 - μ)) / (1 - λ* μ) = e ^ λ*`, the bet `1 + λ* (Z - μ)` is the numeraire of the laws on
`[0, 1]` with mean at most `μ` under the uniform law, and the reverse information projection
belongs to the null. -/
lemma example_5_2 {μ : ℝ} (hμ : 0 < μ) (hμ2 : μ < 1 / 2) :
    ∃ l ∈ Ioo 0 μ⁻¹, (1 + l * (1 - μ)) / (1 - l * μ) = exp l ∧
      IsNumeraire (fun x : I ↦ ENNReal.ofReal (1 + l * ((x : ℝ) - μ))) (meanLeNull μ) volume ∧
      ripr volume (meanLeNull μ) ∈ meanLeNull μ := by
  obtain ⟨l, hl, hX⟩ := exists_isNumeraire_meanLeNull hμ (volume : Measure I)
  -- the ratios of the bets to the numeraire have mean at most `1`
  have h_le : ∀ k ∈ Icc 0 μ⁻¹, ∫⁻ x : I, ENNReal.ofReal (1 + k * ((x : ℝ) - μ)) /
      ENNReal.ofReal (1 + l * ((x : ℝ) - μ)) ≤ 1 := fun k hk ↦
    ((isNumeraire_iff.1 hX).2 ((isEVar_meanLeNull_iff hμ).2
      ⟨by fun_prop, k, hk, fun _ ↦ le_rfl⟩)).trans prob_le_one
  have hμinv : 0 < μ⁻¹ := inv_pos.2 hμ
  -- `λ ≠ 1/μ`, since `E[μ / Z] = ∞`
  have hl_ne : l ≠ μ⁻¹ := by
    rintro rfl
    exact (one_lt_lintegral_div_ofReal_div hμ).not_ge (h_le 0 ⟨le_rfl, hμinv.le⟩)
  have hl' : l ∈ Ico 0 μ⁻¹ := ⟨hl.1, lt_of_le_of_ne hl.2 hl_ne⟩
  set G := ∫ x : I, ((x : ℝ) - μ) / (1 + l * ((x : ℝ) - μ)) with hG_def
  have hF : ∀ k ∈ Icc 0 μ⁻¹, (k - l) * G ≤ 0 := fun k hk ↦ by
    have h := h_le k hk
    rw [lintegral_ofReal_one_add_mul_sub_div hμ hl' hk, ENNReal.ofReal_le_one] at h
    linarith
  have hF0 := hF 0 ⟨le_rfl, hμinv.le⟩
  have hF1 := hF μ⁻¹ ⟨hμinv.le, le_rfl⟩
  -- `λ ≠ 0`, since `E[Z] = 1/2 > μ`
  have hl0 : l ≠ 0 := by
    rintro rfl
    have hG : G = 1 / 2 - μ := by
      rw [hG_def]
      simp only [zero_mul, add_zero, div_one]
      rw [integral_unitInterval fun x ↦ x - μ,
        intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
          intervalIntegrable_const, integral_id, intervalIntegral.integral_const]
      simp
    rw [hG, sub_zero] at hF1
    have : 0 < μ⁻¹ * (1 / 2 - μ) := mul_pos hμinv (by linarith)
    linarith
  have hlpos : 0 < l := lt_of_le_of_ne hl.1 (Ne.symm hl0)
  have hG : G = 0 := by
    have h1 : 0 ≤ l * G := by linarith
    have h2 : 0 < μ⁻¹ - l := sub_pos.2 hl'.2
    have hG0 : 0 ≤ G := nonneg_of_mul_nonneg_right h1 hlpos
    have hG1 : G ≤ 0 := nonpos_of_mul_nonpos_right hF1 h2
    linarith
  have hlI : l ∈ Ioo 0 μ⁻¹ := ⟨hlpos, hl'.2⟩
  refine ⟨l, hlI, (integral_sub_div_eq_zero_iff hμ hlI).1 hG, hX, ?_⟩
  exact ripr_mem_meanLeNull_of_integral_eq_zero hμ hl' hG

end Larsson2025Numeraire
