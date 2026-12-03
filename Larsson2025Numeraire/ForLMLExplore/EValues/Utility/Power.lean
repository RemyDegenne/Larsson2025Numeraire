/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.Utility.Power
public import LMLExplore.EValues.EffectiveSet.Basic
import Larsson2025Numeraire.ForLMLExplore.MeasureTheory.Measure.Decomposition.RadonNikodym
import LMLExplore.Analysis.Convex.SpecificFunctions.Pow
import LMLExplore.Analysis.SpecialFunctions.Pow.NNReal
import LMLExplore.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# The optimizers of the power-utility duality

For `γ > 1` and the power utility `U(x) = x ^ (1 - γ) / (1 - γ)` (LMLExplore's
`ProbabilityTheory.powerUtility γ hγ`), LMLExplore proves the duality between the largest expected
utility of an e-variable for a null `S` under an alternative `Q` and the largest affinity of order
`γ⁻¹` between `Q` and a member of the effective null, and its attainment by the numeraire `Y` of
the power utility and the measure `P*` with density `Y ^ (-γ) / ∫⁻ Y ^ (1 - γ) ∂Q` with respect to
`Q` [LRR25, Theorem 6.1]. This file adds the rest of [LRR25, Theorem 6.1]:

* the affinity written under `Q`, `∫⁻ (dP/dQ) ^ (1 - γ⁻¹) ∂Q`, which is the form of the Rényi
  divergence `R_{1/γ}(Q ∣ P)` of [LRR25, §6], satisfies the same weak duality, and `P*` maximizes
  it over the effective null;
* the maximizer of the expected power utility over the e-variables is `Q`-almost surely unique,
  by strict convexity of `x ↦ x ^ (1 - γ)`;
* the maximizer of the affinity among the members of a convex set of finite measures absolutely
  continuous with respect to `Q` is unique, by strict concavity of `x ↦ x ^ (1 - γ⁻¹)`;
* the density of `P*` is `c⁻¹ X ^ (-γ)` with `c = ∫⁻ X ^ (1 - γ) ∂Q`, its affinity is `c ^ γ⁻¹`, and
  `X` is recovered from it as `(dP*/dQ) ^ (-γ⁻¹) / ∫⁻ (dP*/dQ) ^ (1 - γ⁻¹) ∂Q`
  [LRR25, Theorem 6.1, (6.2), (6.4)].

## Main statements

* `ProbabilityTheory.rpow_lintegral_rnDeriv_rpow_one_sub_inv_le`: weak duality,
  `(∫⁻ (dP/dQ) ^ (1 - γ⁻¹) ∂Q) ^ γ ≤ ∫⁻ X ^ (1 - γ) ∂Q` when `∫⁻ X ∂P ≤ 1`.
* `ProbabilityTheory.lintegral_rnDeriv_withDensity_inv_mul_rpow_neg`,
  `ProbabilityTheory.ae_eq_rnDeriv_withDensity_inv_mul_rpow_neg`: the affinity of `P*` and the
  formula (6.4).
* `ProbabilityTheory.IsNumeraireFor.isMaxOn_lintegral_rnDeriv_rpow`: `P*` maximizes the affinity
  over the effective null.
* `ProbabilityTheory.ae_eq_of_isMaxOn_powerUtility`: the maximizer of the expected power utility is
  `Q`-almost surely unique.
* `ProbabilityTheory.eq_of_isMaxOn_lintegral_rnDeriv_rpow`: the maximizer of the affinity among
  the members of a convex set of finite measures absolutely continuous with respect to `Q` is
  unique.

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q P P' : Measure Ω} {S : Set (Measure Ω)}
  {X X' Y : Ω → ℝ≥0∞} {γ : ℝ}

/-! ### Strict convexity of powers at midpoints -/

/-- For `p < 0`, `x ↦ x ^ p` is strictly convex on `(0, ∞)`, at midpoints. -/
private lemma real_rpow_midpoint_lt {p : ℝ} (hp : p < 0) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) :
    (2⁻¹ * x + 2⁻¹ * y) ^ p < 2⁻¹ * x ^ p + 2⁻¹ * y ^ p := by
  have h_log : 2⁻¹ * Real.log x + 2⁻¹ * Real.log y ≤ Real.log (2⁻¹ * x + 2⁻¹ * y) := by
    simpa [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.2 hx hy (by norm_num)
      (by norm_num) (by norm_num)
  have h_ne : Real.log x * p ≠ Real.log y * p := fun h ↦
    hxy (Real.log_injOn_pos hx hy (mul_right_cancel₀ hp.ne h))
  calc (2⁻¹ * x + 2⁻¹ * y) ^ p
  _ = Real.exp (Real.log (2⁻¹ * x + 2⁻¹ * y) * p) := Real.rpow_def_of_pos (by positivity) _
  _ ≤ Real.exp ((2⁻¹ * Real.log x + 2⁻¹ * Real.log y) * p) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right h_log hp.le)
  _ = Real.exp (2⁻¹ * (Real.log x * p) + 2⁻¹ * (Real.log y * p)) := by ring_nf
  _ < 2⁻¹ * Real.exp (Real.log x * p) + 2⁻¹ * Real.exp (Real.log y * p) := by
    simpa [smul_eq_mul] using strictConvexOn_exp.2 (mem_univ _) (mem_univ _) h_ne
      (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  _ = 2⁻¹ * x ^ p + 2⁻¹ * y ^ p := by rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy]

/-- For `p < 0`, `x ↦ x ^ p` is strictly convex on `(0, ∞]`, at midpoints. -/
private lemma rpow_midpoint_lt {p : ℝ} (hp : p < 0) {a b : ℝ≥0∞} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) :
    (2⁻¹ * a + 2⁻¹ * b) ^ p < 2⁻¹ * a ^ p + 2⁻¹ * b ^ p := by
  rcases eq_or_ne a ∞ with rfl | ha_top
  · have hb_top : b ≠ ∞ := Ne.symm hab
    simp only [ENNReal.mul_top (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top), top_add,
      ENNReal.top_rpow_of_neg hp, mul_zero, zero_add]
    exact ENNReal.mul_pos (by norm_num : (2⁻¹ : ℝ≥0∞) ≠ 0)
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hb) hb_top).ne'
  rcases eq_or_ne b ∞ with rfl | hb_top
  · simp only [ENNReal.mul_top (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top), add_top,
      ENNReal.top_rpow_of_neg hp, mul_zero, add_zero]
    exact ENNReal.mul_pos (by norm_num : (2⁻¹ : ℝ≥0∞) ≠ 0)
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 ha) ha_top).ne'
  lift a to ℝ≥0 using ha_top
  lift b to ℝ≥0 using hb_top
  have ha' : a ≠ 0 := by exact_mod_cast ha
  have hb' : b ≠ 0 := by exact_mod_cast hb
  have hm : 2⁻¹ * a + 2⁻¹ * b ≠ 0 := by positivity
  have h := real_rpow_midpoint_lt hp (x := a) (y := b) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ha'))
    (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hb')) fun h ↦ hab (by rw [NNReal.coe_inj.1 h])
  rw [show (2⁻¹ : ℝ≥0∞) * a + 2⁻¹ * b = ((2⁻¹ * a + 2⁻¹ * b : ℝ≥0) : ℝ≥0∞) by push_cast; rfl,
    ← ENNReal.coe_rpow_of_ne_zero hm, ← ENNReal.coe_rpow_of_ne_zero ha',
    ← ENNReal.coe_rpow_of_ne_zero hb', show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by simp]
  exact_mod_cast h

/-- For `p ∈ (0, 1)`, `x ↦ x ^ p` is strictly concave on `[0, ∞)`, at midpoints. -/
private lemma midpoint_rpow_lt {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {a b : ℝ≥0∞} (ha : a ≠ ∞)
    (hb : b ≠ ∞) (hab : a ≠ b) :
    2⁻¹ * a ^ p + 2⁻¹ * b ^ p < (2⁻¹ * a + 2⁻¹ * b) ^ p := by
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  have h := (NNReal.strictConcaveOn_rpow hp₀ hp₁).2 (mem_univ a) (mem_univ b)
    (by exact_mod_cast hab) (by norm_num : (0 : ℝ≥0) < 2⁻¹) (by norm_num : (0 : ℝ≥0) < 2⁻¹)
    (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (2⁻¹ : ℝ≥0∞) * a + 2⁻¹ * b = ((2⁻¹ * a + 2⁻¹ * b : ℝ≥0) : ℝ≥0∞) by push_cast; rfl,
    ← ENNReal.coe_rpow_of_nonneg _ hp₀.le, ← ENNReal.coe_rpow_of_nonneg _ hp₀.le,
    ← ENNReal.coe_rpow_of_nonneg _ hp₀.le, show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by simp]
  exact_mod_cast h

/-- For `p ∈ (0, 1)`, `x ↦ x ^ p` is concave on `[0, ∞)`, at midpoints. -/
private lemma midpoint_rpow_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {a b : ℝ≥0∞} (ha : a ≠ ∞)
    (hb : b ≠ ∞) :
    2⁻¹ * a ^ p + 2⁻¹ * b ^ p ≤ (2⁻¹ * a + 2⁻¹ * b) ^ p := by
  rcases eq_or_ne a b with rfl | hab
  · rw [← add_mul, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul, one_mul]
  · exact (midpoint_rpow_lt hp₀ hp₁ ha hb hab).le

/-! ### The expected power utility and its maximizers -/

/-- The expected power utility compares as the reverse of the moments `∫⁻ X ^ (1 - γ) ∂Q`. -/
lemma eintegral_powerUtility_le_eintegral_powerUtility_iff {hγ : 1 < γ} :
    ∫ᵉ ω, powerUtility γ hγ (Y ω) ∂Q ≤ ∫ᵉ ω, powerUtility γ hγ (X ω) ∂Q ↔
      ∫⁻ ω, X ω ^ (1 - γ) ∂Q ≤ ∫⁻ ω, Y ω ^ (1 - γ) ∂Q := by
  rw [eintegral_powerUtility, eintegral_powerUtility, EReal.neg_le_neg_iff,
    EReal.coe_ennreal_le_coe_ennreal_iff,
    ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (inv_pos.2 (by linarith))).ne'
      ENNReal.ofReal_ne_top]

/-- A maximizer `X` of the expected power utility over the e-variables of a null of masses at most
`1` has the moment `∫⁻ X ^ (1 - γ) ∂Q` at most that of the e-variable `1`, which is `Q univ`. -/
lemma lintegral_rpow_le_measure_univ_of_isMaxOn {hγ : 1 < γ} (hS : ∀ P ∈ S, P univ ≤ 1)
    (hmax : IsMaxOn (fun Y ↦ ∫ᵉ ω, powerUtility γ hγ (Y ω) ∂Q) {Y | IsEVar Y S} X) :
    ∫⁻ ω, X ω ^ (1 - γ) ∂Q ≤ Q univ := by
  have h := eintegral_powerUtility_le_eintegral_powerUtility_iff.1
    (isMaxOn_iff.1 hmax 1 (isEVar_one hS))
  simpa using h

/-- A numeraire for the power utility among the e-variables maximizes the expected power
utility. -/
lemma IsNumeraireFor.isMaxOn_powerUtility {hγ : 1 < γ}
    (hY : IsNumeraireFor (powerUtility γ hγ) Y {X | IsEVar X S} Q) :
    IsMaxOn (fun X ↦ ∫ᵉ ω, powerUtility γ hγ (X ω) ∂Q) {X | IsEVar X S} Y :=
  isMaxOn_iff.2 fun _ hX ↦ hY.eintegral_utility_le hX hY.mem.measurable.aemeasurable
    hX.measurable.aemeasurable

/-- **Uniqueness of the maximizer of the expected power utility** [LRR25, Theorem 6.1]: under a
finite measure `Q`, two e-variables for a null of masses at most `1` that maximize the expected
power utility are `Q`-almost surely equal. The proof is the strict convexity of
`x ↦ x ^ (1 - γ)` on `(0, ∞]`, at the midpoint of the two maximizers. -/
lemma ae_eq_of_isMaxOn_powerUtility [IsFiniteMeasure Q] {hγ : 1 < γ}
    (hS : ∀ P ∈ S, P univ ≤ 1) (hX : IsEVar X S)
    (hmax : IsMaxOn (fun Y ↦ ∫ᵉ ω, powerUtility γ hγ (Y ω) ∂Q) {Y | IsEVar Y S} X)
    (hX' : IsEVar X' S)
    (hmax' : IsMaxOn (fun Y ↦ ∫ᵉ ω, powerUtility γ hγ (Y ω) ∂Q) {Y | IsEVar Y S} X') :
    X =ᵐ[Q] X' := by
  have hp : 1 - γ < 0 := by linarith
  set m := ∫⁻ ω, X ω ^ (1 - γ) ∂Q with hm_def
  have hm' : ∫⁻ ω, X' ω ^ (1 - γ) ∂Q = m :=
    le_antisymm (eintegral_powerUtility_le_eintegral_powerUtility_iff.1 (isMaxOn_iff.1 hmax' X hX))
      (eintegral_powerUtility_le_eintegral_powerUtility_iff.1 (isMaxOn_iff.1 hmax X' hX'))
  have hm_top : m ≠ ∞ :=
    ((lintegral_rpow_le_measure_univ_of_isMaxOn hS hmax).trans_lt (measure_lt_top Q univ)).ne
  -- the maximizers are almost surely positive, since their moments are finite
  have h_ne_zero {Z : Ω → ℝ≥0∞} (hZ : Measurable Z) (hZm : ∫⁻ ω, Z ω ^ (1 - γ) ∂Q ≠ ∞) :
      ∀ᵐ ω ∂Q, Z ω ≠ 0 := by
    filter_upwards [ae_lt_top (hZ.pow_const _) hZm] with ω hω hZ0
    simp [hZ0, ENNReal.zero_rpow_of_neg hp] at hω
  -- the midpoint of the two maximizers is an e-variable
  set M : Ω → ℝ≥0∞ := fun ω ↦ 2⁻¹ * X ω + 2⁻¹ * X' ω with hM_def
  have hM : IsEVar M S := by
    have h := convex_isEVar S hX hX' (zero_le : (0 : ℝ≥0∞) ≤ 2⁻¹) (zero_le : (0 : ℝ≥0∞) ≤ 2⁻¹)
      ENNReal.inv_two_add_inv_two
    convert h using 1
  have hmM : m ≤ ∫⁻ ω, M ω ^ (1 - γ) ∂Q :=
    eintegral_powerUtility_le_eintegral_powerUtility_iff.1 (isMaxOn_iff.1 hmax M hM)
  by_contra h_ne
  have h_freq : ∃ᵐ ω ∂Q, M ω ^ (1 - γ) ≠ 2⁻¹ * X ω ^ (1 - γ) + 2⁻¹ * X' ω ^ (1 - γ) := by
    refine ((Filter.not_eventually.1 h_ne).and_eventually
      ((h_ne_zero hX.measurable hm_top).and (h_ne_zero hX'.measurable (hm' ▸ hm_top)))).mono ?_
    rintro ω ⟨hω, h0, h0'⟩
    exact (rpow_midpoint_lt hp h0 h0' hω).ne
  have h_le : (fun ω ↦ M ω ^ (1 - γ)) ≤ᵐ[Q]
      fun ω ↦ 2⁻¹ * X ω ^ (1 - γ) + 2⁻¹ * X' ω ^ (1 - γ) := by
    refine ae_of_all _ fun ω ↦ ?_
    have h := (ENNReal.convexOn_rpow_of_nonpos hp.le).2 (mem_univ (X ω)) (mem_univ (X' ω))
      (zero_le : (0 : ℝ≥0) ≤ 2⁻¹) (zero_le : (0 : ℝ≥0) ≤ 2⁻¹) (by norm_num)
    simpa [ENNReal.smul_def, smul_eq_mul] using h
  have h_int : ∫⁻ ω, 2⁻¹ * X ω ^ (1 - γ) + 2⁻¹ * X' ω ^ (1 - γ) ∂Q = m := by
    rw [lintegral_add_left ((hX.measurable.pow_const _).const_mul _),
      lintegral_const_mul _ (hX.measurable.pow_const _),
      lintegral_const_mul _ (hX'.measurable.pow_const _), hm', ← add_mul,
      ENNReal.inv_two_add_inv_two, one_mul]
  have h_lt : ∫⁻ ω, M ω ^ (1 - γ) ∂Q
      < ∫⁻ ω, 2⁻¹ * X ω ^ (1 - γ) + 2⁻¹ * X' ω ^ (1 - γ) ∂Q :=
    lintegral_strict_mono_of_ae_le_of_frequently_ae_lt
    (((hX.measurable.pow_const _).const_mul _).add
      ((hX'.measurable.pow_const _).const_mul _)).aemeasurable
    (ne_top_of_le_ne_top (h_int ▸ hm_top) (lintegral_mono_ae h_le)) h_le h_freq
  rw [h_int] at h_lt
  exact (hmM.trans_lt h_lt).false

/-! ### The affinity with the alternative -/

/-- **Weak duality** for the power utility, with the affinity of order `γ⁻¹` written under `Q`: if
`∫⁻ X ∂P ≤ 1`, then `(∫⁻ (dP/dQ) ^ (1 - γ⁻¹) ∂Q) ^ γ ≤ ∫⁻ X ^ (1 - γ) ∂Q` [LRR25, §6]. This is
LMLExplore's `ProbabilityTheory.rpow_lintegral_rnDeriv_rpow_inv_le`, through the symmetry of the
affinity. -/
lemma rpow_lintegral_rnDeriv_rpow_one_sub_inv_le [SigmaFinite Q] [SigmaFinite P] (hγ : 1 < γ)
    (hX : Measurable X) (hXP : ∫⁻ ω, X ω ∂P ≤ 1) :
    (∫⁻ ω, P.rnDeriv Q ω ^ (1 - γ⁻¹) ∂Q) ^ γ ≤ ∫⁻ ω, X ω ^ (1 - γ) ∂Q := by
  rw [← Measure.lintegral_rpow_rnDeriv_symm (inv_pos.2 (by linarith))
    (inv_lt_one_of_one_lt₀ hγ)]
  exact rpow_lintegral_rnDeriv_rpow_inv_le hγ hX hXP

/-- The density of the measure `P*` with density `c⁻¹ X ^ (-γ)` with respect to `Q`, with
`c = ∫⁻ X ^ (1 - γ) ∂Q`. -/
private lemma rnDeriv_withDensity_inv_mul_rpow_neg [SigmaFinite Q] (hX : Measurable X) :
    (Q.withDensity fun ω ↦ (∫⁻ ω', X ω' ^ (1 - γ) ∂Q)⁻¹ * X ω ^ (-γ)).rnDeriv Q
      =ᵐ[Q] fun ω ↦ (∫⁻ ω', X ω' ^ (1 - γ) ∂Q)⁻¹ * X ω ^ (-γ) :=
  Measure.rnDeriv_withDensity Q ((hX.pow_const _).const_mul _)

/-- **The affinity of the reverse Rényi projection** [LRR25, Theorem 6.1]: for the measure `P*` with
density `c⁻¹ X ^ (-γ)` with respect to `Q`, where `c = ∫⁻ X ^ (1 - γ) ∂Q` is finite,
`∫⁻ (dP*/dQ) ^ (1 - γ⁻¹) ∂Q = c ^ γ⁻¹`. -/
lemma lintegral_rnDeriv_withDensity_inv_mul_rpow_neg [SigmaFinite Q] (hγ : 1 < γ)
    (hX : Measurable X) (hc : ∫⁻ ω, X ω ^ (1 - γ) ∂Q ≠ ∞) :
    ∫⁻ ω, (Q.withDensity fun ω ↦ (∫⁻ ω', X ω' ^ (1 - γ) ∂Q)⁻¹ * X ω ^ (-γ)).rnDeriv Q ω ^
      (1 - γ⁻¹) ∂Q = (∫⁻ ω, X ω ^ (1 - γ) ∂Q) ^ γ⁻¹ := by
  have h_congr : ∫⁻ ω, (Q.withDensity fun ω ↦ (∫⁻ ω', X ω' ^ (1 - γ) ∂Q)⁻¹ * X ω ^ (-γ)).rnDeriv
      Q ω ^ (1 - γ⁻¹) ∂Q = ∫⁻ ω, ((∫⁻ ω', X ω' ^ (1 - γ) ∂Q)⁻¹ * X ω ^ (-γ)) ^ (1 - γ⁻¹) ∂Q := by
    refine lintegral_congr_ae ?_
    filter_upwards [rnDeriv_withDensity_inv_mul_rpow_neg (Q := Q) (γ := γ) hX] with ω hω
    rw [hω]
  rw [h_congr]
  set c := ∫⁻ ω, X ω ^ (1 - γ) ∂Q with hc_def
  have hγ0 : 0 < γ := by linarith
  have hβ : 0 ≤ 1 - γ⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hγ.le)
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hβ, ← ENNReal.rpow_mul,
    show -γ * (1 - γ⁻¹) = 1 - γ by field_simp; ring]
  rw [lintegral_const_mul _ (hX.pow_const _), ← hc_def]
  rcases eq_or_ne c 0 with hc0 | hc0
  · rw [hc0, mul_zero, ENNReal.zero_rpow_of_pos (inv_pos.2 hγ0)]
  rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg, ← ENNReal.rpow_add_one hc0 hc,
    show -(1 - γ⁻¹) + 1 = γ⁻¹ by ring]

/-- **The maximizer from the reverse Rényi projection** [LRR25, Theorem 6.1, (6.4)]: for the
measure `P*` with density `c⁻¹ X ^ (-γ)` with respect to `Q`, where `c = ∫⁻ X ^ (1 - γ) ∂Q` is
finite, `X = (dP*/dQ) ^ (-γ⁻¹) / ∫⁻ (dP*/dQ) ^ (1 - γ⁻¹) ∂Q` `Q`-almost surely, with
`0 ^ (-γ⁻¹) = ∞` where `X = ∞`. -/
lemma ae_eq_rnDeriv_withDensity_inv_mul_rpow_neg [SigmaFinite Q] (hγ : 1 < γ)
    (hX : Measurable X) (hc : ∫⁻ ω, X ω ^ (1 - γ) ∂Q ≠ ∞) :
    X =ᵐ[Q] fun ω ↦
      (Q.withDensity fun ω ↦ (∫⁻ ω', X ω' ^ (1 - γ) ∂Q)⁻¹ * X ω ^ (-γ)).rnDeriv Q ω ^ (-γ⁻¹) /
        ∫⁻ ω', (Q.withDensity fun ω ↦ (∫⁻ ω', X ω' ^ (1 - γ) ∂Q)⁻¹ * X ω ^ (-γ)).rnDeriv Q ω' ^
          (1 - γ⁻¹) ∂Q := by
  rw [lintegral_rnDeriv_withDensity_inv_mul_rpow_neg hγ hX hc]
  set c := ∫⁻ ω, X ω ^ (1 - γ) ∂Q with hc_def
  have hγ0 : 0 < γ := by linarith
  have hp : 1 - γ < 0 := by linarith
  rcases eq_or_ne c 0 with hc0 | hc0
  · -- `c = 0`: `X = ∞` almost surely, and `P* = 0`
    filter_upwards [rnDeriv_withDensity_inv_mul_rpow_neg hX,
      (lintegral_eq_zero_iff (hX.pow_const (1 - γ))).1 hc0] with ω hω hω0
    have hX_top : X ω = ∞ := by
      simpa [ENNReal.rpow_eq_zero_iff, hp, hp.not_gt] using hω0
    rw [hω, ← hc_def, hc0, hX_top, ENNReal.top_rpow_of_neg (by linarith), mul_zero,
      ENNReal.zero_rpow_of_neg (by simpa using hγ0), ENNReal.zero_rpow_of_pos (inv_pos.2 hγ0),
      ENNReal.top_div_of_ne_top ENNReal.zero_ne_top]
  filter_upwards [rnDeriv_withDensity_inv_mul_rpow_neg hX,
    ae_lt_top (hX.pow_const _) hc] with ω hω hω_top
  rw [hω]
  have hX0 : X ω ≠ 0 := by
    intro h
    simp [h, ENNReal.zero_rpow_of_neg hp] at hω_top
  have hc_rpow0 : c ^ γ⁻¹ ≠ 0 := by positivity
  have hc_rpow_top : c ^ γ⁻¹ ≠ ∞ := by simp [ENNReal.rpow_eq_top_iff, hc0, hc]
  rw [ENNReal.mul_rpow_of_ne_top (ENNReal.inv_ne_top.2 hc0)
      (by simp [ENNReal.rpow_eq_top_iff, hX0, hγ0.le]), ← ENNReal.rpow_mul,
    show -γ * -γ⁻¹ = 1 by field_simp, ENNReal.rpow_one, ENNReal.inv_rpow, ← ENNReal.rpow_neg,
    neg_neg, mul_comm, ENNReal.mul_div_cancel_right hc_rpow0 hc_rpow_top]

/-- **The reverse Rényi projection maximizes the affinity** [LRR25, Theorem 6.1]: for a numeraire
`Y` for the power utility among the e-variables of a null of masses at most `1`, under a finite
measure `Q`, the measure `P*` with density `Y ^ (-γ) / ∫⁻ Y ^ (1 - γ) ∂Q` with respect to `Q`
maximizes the affinity `∫⁻ (dP/dQ) ^ (1 - γ⁻¹) ∂Q` over the effective null. -/
lemma IsNumeraireFor.isMaxOn_lintegral_rnDeriv_rpow [IsFiniteMeasure Q] {hγ : 1 < γ}
    (hS : ∀ P ∈ S, P univ ≤ 1) (hY : IsNumeraireFor (powerUtility γ hγ) Y {X | IsEVar X S} Q) :
    IsMaxOn (fun P ↦ ∫⁻ ω, P.rnDeriv Q ω ^ (1 - γ⁻¹) ∂Q) (effectiveSet S)
      (Q.withDensity fun ω ↦ (∫⁻ ω', Y ω' ^ (1 - γ) ∂Q)⁻¹ * Y ω ^ (-γ)) := by
  refine isMaxOn_iff.2 fun P hP ↦ ?_
  have : IsFiniteMeasure P := isFiniteMeasure_of_mem_effectiveSet hS hP
  have hc := hY.lintegral_rpow_ne_top hS
  have h := rpow_lintegral_rnDeriv_rpow_one_sub_inv_le (Q := Q) hγ hY.mem.measurable
    (hP Y hY.mem)
  rw [lintegral_rnDeriv_withDensity_inv_mul_rpow_neg hγ hY.mem.measurable hc]
  rwa [← ENNReal.rpow_le_rpow_iff (show 0 < γ by linarith), ← ENNReal.rpow_mul,
    inv_mul_cancel₀ (by linarith), ENNReal.rpow_one]

/-- **Uniqueness of the reverse Rényi projection** [LRR25, Theorem 6.1]: for `β ∈ (0, 1)`, among the
members of a convex set `C` of measures absolutely continuous with respect to a finite measure
`Q`, two finite measures that maximize the affinity `∫⁻ (dP/dQ) ^ β ∂Q` over `C` are equal. The
proof is the strict concavity of `x ↦ x ^ β` on `[0, ∞)`, at the midpoint of the two
maximizers. -/
lemma eq_of_isMaxOn_lintegral_rnDeriv_rpow [IsFiniteMeasure Q] {C : Set (Measure Ω)}
    (hC : Convex ℝ≥0∞ C) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) [IsFiniteMeasure P]
    [IsFiniteMeasure P'] (hP : P ∈ C) (hPQ : P ≪ Q)
    (hmax : IsMaxOn (fun R ↦ ∫⁻ ω, R.rnDeriv Q ω ^ β ∂Q) C P) (hP' : P' ∈ C) (hP'Q : P' ≪ Q)
    (hmax' : IsMaxOn (fun R ↦ ∫⁻ ω, R.rnDeriv Q ω ^ β ∂Q) C P') :
    P = P' := by
  set g : Measure Ω → ℝ≥0∞ := fun R ↦ ∫⁻ ω, R.rnDeriv Q ω ^ β ∂Q with hg_def
  have hgg : g P' = g P := le_antisymm (isMaxOn_iff.1 hmax P' hP') (isMaxOn_iff.1 hmax' P hP)
  -- the affinity is finite: `x ^ β ≤ 1 + x`
  have hg_top : g P ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ ω, 1 + P.rnDeriv Q ω ∂Q) ?_ (lintegral_mono fun ω ↦ ?_)
    · rw [lintegral_add_left measurable_const, lintegral_const, one_mul]
      exact ENNReal.add_ne_top.2 ⟨measure_ne_top Q univ,
        ne_top_of_le_ne_top (measure_ne_top P univ) Measure.lintegral_rnDeriv_le⟩
    · rcases le_total (P.rnDeriv Q ω) 1 with h | h
      · exact (ENNReal.rpow_le_one h hβ₀.le).trans le_self_add
      · calc P.rnDeriv Q ω ^ β ≤ P.rnDeriv Q ω ^ (1 : ℝ) :=
              ENNReal.rpow_le_rpow_of_exponent_le h hβ₁.le
          _ = P.rnDeriv Q ω := ENNReal.rpow_one _
          _ ≤ 1 + P.rnDeriv Q ω := le_add_self
  -- the midpoint of the two maximizers is in `C`
  set R : Measure Ω := (2⁻¹ : ℝ≥0) • P + (2⁻¹ : ℝ≥0) • P' with hR_def
  have hR : R ∈ C := by
    have h := hC hP hP' (zero_le : (0 : ℝ≥0∞) ≤ 2⁻¹) (zero_le : (0 : ℝ≥0∞) ≤ 2⁻¹)
      ENNReal.inv_two_add_inv_two
    convert h using 2 <;> simp [ENNReal.smul_def]
  have hR_deriv : R.rnDeriv Q =ᵐ[Q] fun ω ↦ 2⁻¹ * P.rnDeriv Q ω + 2⁻¹ * P'.rnDeriv Q ω := by
    filter_upwards [Measure.rnDeriv_smul_add_smul (μ := P) (ν := P') (ξ := Q) 2⁻¹ 2⁻¹]
      with ω hω
    rw [hR_def, hω]
    simp [ENNReal.smul_def]
  have hgR : g R = ∫⁻ ω, (2⁻¹ * P.rnDeriv Q ω + 2⁻¹ * P'.rnDeriv Q ω) ^ β ∂Q :=
    lintegral_congr_ae (hR_deriv.fun_comp (· ^ β))
  by_contra h_ne
  have h_freq : ∃ᵐ ω ∂Q, 2⁻¹ * P.rnDeriv Q ω ^ β + 2⁻¹ * P'.rnDeriv Q ω ^ β
      ≠ (2⁻¹ * P.rnDeriv Q ω + 2⁻¹ * P'.rnDeriv Q ω) ^ β := by
    have h_ae_ne : ¬ P.rnDeriv Q =ᵐ[Q] P'.rnDeriv Q := fun h ↦ h_ne <| by
      rw [← Measure.withDensity_rnDeriv_eq P Q hPQ, ← Measure.withDensity_rnDeriv_eq P' Q hP'Q]
      exact withDensity_congr_ae h
    refine ((Filter.not_eventually.1 h_ae_ne).and_eventually
      ((Measure.rnDeriv_lt_top P Q).and (Measure.rnDeriv_lt_top P' Q))).mono ?_
    rintro ω ⟨hω, h1, h2⟩
    exact (midpoint_rpow_lt hβ₀ hβ₁ h1.ne h2.ne hω).ne
  have h_le : (fun ω ↦ 2⁻¹ * P.rnDeriv Q ω ^ β + 2⁻¹ * P'.rnDeriv Q ω ^ β) ≤ᵐ[Q]
      fun ω ↦ (2⁻¹ * P.rnDeriv Q ω + 2⁻¹ * P'.rnDeriv Q ω) ^ β := by
    filter_upwards [Measure.rnDeriv_lt_top P Q, Measure.rnDeriv_lt_top P' Q] with ω h1 h2
    exact midpoint_rpow_le hβ₀ hβ₁ h1.ne h2.ne
  have h_int : ∫⁻ ω, 2⁻¹ * P.rnDeriv Q ω ^ β + 2⁻¹ * P'.rnDeriv Q ω ^ β ∂Q = g P := by
    rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
      lintegral_const_mul _ (by fun_prop)]
    change 2⁻¹ * g P + 2⁻¹ * g P' = g P
    rw [hgg, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have h_lt := lintegral_strict_mono_of_ae_le_of_frequently_ae_lt (by fun_prop)
    (h_int ▸ hg_top) h_le h_freq
  rw [h_int, ← hgR] at h_lt
  exact (h_lt.trans_le (isMaxOn_iff.1 hmax R hR)).false

end ProbabilityTheory
