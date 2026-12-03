/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Numeraire
public import LMLExplore.EValues.EffectiveSet.Basic
public import Larsson2025Numeraire.ForLMLExplore.EValues.Numeraire.LogOptimal

/-!
# Dual characterizations of the reverse information projection

Let `S` be a null of measures of mass at most one and `Q` a probability measure. The reverse
information projection `ripr Q S` minimizes the relative entropy from `Q` over the effective null
(Statlib's `ProbabilityTheory.maxUtility_eq_iInf_klIntegral_effectiveSet`). This file
characterizes it among the members of the effective null by first-order conditions, which need no
optimization: a member `R` of the effective null equivalent to `Q` is the reverse information
projection exactly when `∫⁻ dP/dR ∂Q ≤ 1` for every member `P` of the effective null, and exactly
when `∫ log (dP/dR) ∂Q ≤ 0` for every such `P` [LRR25, Theorem 3.6]. Here `dP/dR` is
`P.rnDeriv R`, the density of the part of `P` absolutely continuous with respect to `R`.

## Main statements

* `ProbabilityTheory.lintegral_rnDeriv_ripr_le_one`,
  `ProbabilityTheory.eintegral_log_rnDeriv_ripr_nonpos`: for `Q` absolutely continuous with respect
  to `S`, every member `P` of the effective null has `∫⁻ dP/dP* ∂Q ≤ 1` and
  `∫ log (dP/dP*) ∂Q ≤ 0`, with `P*` the reverse information projection (one direction of
  [LRR25, Theorem 3.6]).
* `ProbabilityTheory.eq_of_eintegral_log_rnDeriv_midpoint_nonpos`: two finite measures
  equivalent to a probability measure `Q` coincide when the expected logarithms under `Q` of the
  densities of their midpoint with respect to each of them are nonpositive.
* `ProbabilityTheory.tfae_eq_ripr`: **the dual characterizations of the reverse information
  projection** [LRR25, Theorem 3.6].
* `ProbabilityTheory.IsNumeraire.cond_ne_top`, `ProbabilityTheory.IsNumeraire.ripr_cond_ne_top`:
  the numeraire `X` is a numeraire under `Q` conditioned on `{X < ∞}`, whose reverse information
  projection is that of `Q` divided by `Q(X < ∞)` [LRR25, Theorem 3.13, (3.7)].
* `ProbabilityTheory.IsNumeraire.ripr_absolutelyContinuous_restrict`,
  `ProbabilityTheory.IsNumeraire.restrict_absolutelyContinuous_ripr`,
  `ProbabilityTheory.IsNumeraire.inv_smul_ripr_mem_effectiveSet`,
  `ProbabilityTheory.IsNumeraire.ripr_eq_smul`: the reverse information projection is equivalent to
  `Q` on `{X < ∞}`, vanishes off it, and is `Q(X < ∞)` times a member of the effective null
  [LRR25, Theorem 3.13, (3.6)].
* `ProbabilityTheory.IsNumeraire.tfae_eq_ripr`: **the dual characterizations of the reverse
  information projection, for any alternative** [LRR25, Theorem 3.13].
* `ProbabilityTheory.lintegral_le_one_iff_forall_eintegral_log_nonpos`: for a probability measure
  `Q`, `∫⁻ f ∂Q ≤ 1` exactly when `∫ log (1 - t + t f) ∂Q ≤ 0` for every `t ∈ (0, 1)`
  [LRR25, Theorem 4.7].
* `ProbabilityTheory.tfae_eq_ripr_of_dominated`: **the reverse information projection with a
  reference measure** [LRR25, Theorem 4.7]: with densities with respect to a reference measure,
  the dual conditions need only be checked on the members of the null.

## Implementation notes

The paper shows that the logarithmic condition implies the condition on `∫⁻ dP/dR ∂Q` by letting
`t → 0` along `(1 - t) R + t P`. Here the logarithmic condition at the midpoint `M` of `R` and
`P*`, together with its counterpart for `P*`, gives `R = P*` directly: with `g = dP*/dR`, the
densities of `M` are `u = (1 + g) / 2` and `u / g`, the two conditions add up to
`∫ log (u² / g) ∂Q ≤ 0`, and `u² / g ≥ 1`, with equality only where `g = 1`
(`ENNReal.one_le_midpoint_div_mul_midpoint_div`), as in the uniqueness of log-optimal
e-variables (`ProbabilityTheory.ae_eq_of_setEIntegral_log_div_nonpos`).

With a reference measure, the conditions are checked only on the members of the null, and the
logarithmic condition along segments, `∫ log (1 - t + t p / r) ∂Q ≤ 0` for `t ∈ (0, 1)`, is
concave in `p`, so that it does not pass from the null to the effective null. There the paper's
argument `t → 0` is needed: it gives the linear condition `∫⁻ p / r ∂Q ≤ 1`, which does
(`ProbabilityTheory.lintegral_le_one_of_forall_eintegral_log_nonpos`).

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

public section

open MeasureTheory Set

open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Set (Measure Ω)} {Q R R' μ : Measure Ω}

/-- **Jensen's inequality for the logarithm**: a function whose expectation under a probability
measure is at most `1` has a nonpositive expected logarithm. -/
lemma eintegral_log_nonpos_of_lintegral_le_one [IsProbabilityMeasure Q] {f : Ω → ℝ≥0∞}
    (hf : AEMeasurable f Q) (h : ∫⁻ ω, f ω ∂Q ≤ 1) : ∫ᵉ ω, ENNReal.log (f ω) ∂Q ≤ 0 :=
  (Utility.eintegral_le_map logUtility hf).trans (ENNReal.log_le_zero_iff.mpr h)

/-! ### The derivative of the expected logarithm along a segment -/

section Segment

open Filter
open scoped Topology

/-- For `t ≥ 0`, `t (x - 1)⁺ / (1 + t (x - 1)⁺) ≤ log (1 - t + t x)⁺`: `log y ≥ 1 - 1 / y`. -/
private lemma mul_posPart_div_le_log {t x : ℝ} (ht : 0 ≤ t) :
    t * max (x - 1) 0 / (1 + t * max (x - 1) 0) ≤ max (Real.log (1 - t + t * x)) 0 := by
  rcases le_or_gt x 1 with h | h
  · simp [max_eq_right (sub_nonpos.mpr h)]
  · rw [max_eq_left (sub_pos.mpr h).le]
    have hy : 0 < 1 + t * (x - 1) := by positivity
    refine le_max_of_le_left ?_
    have := Real.one_sub_inv_le_log_of_pos hy
    have h_eq : 1 - t + t * x = 1 + t * (x - 1) := by ring
    rw [h_eq]
    refine le_trans (le_of_eq ?_) this
    field_simp
    ring

/-- For `t ∈ [0, 1)` and `x ≥ 0`, `log (1 - t + t x)⁻ ≤ t (1 - x)⁺ / (1 - t)`:
`-log y ≤ 1 / y - 1`. -/
private lemma neg_log_le_mul_posPart_div {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (ht1 : t < 1) :
    max (-Real.log (1 - t + t * x)) 0 ≤ t * max (1 - x) 0 / (1 - t) := by
  have h1t : 0 < 1 - t := by linarith
  rcases le_or_gt 1 x with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    simp only [mul_zero, zero_div, max_le_iff, le_refl, and_true, neg_nonpos]
    exact Real.log_nonneg (by nlinarith)
  · rw [max_eq_left (sub_pos.mpr h).le]
    have hy0 : 0 < 1 - t + t * x := by nlinarith
    refine max_le ?_ (by positivity)
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hy0)
    rw [Real.log_inv] at this
    refine this.trans ?_
    rw [inv_eq_one_div, div_sub_one hy0.ne', div_le_div_iff₀ hy0 h1t]
    nlinarith [mul_nonneg (mul_nonneg ht (sub_pos.mpr h).le) (mul_nonneg ht hx)]

private lemma one_sub_add_mul_ofReal {t x : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hx : 0 ≤ x) :
    1 - ENNReal.ofReal t + ENNReal.ofReal t * ENNReal.ofReal x =
      ENNReal.ofReal (1 - t + t * x) := by
  rw [ENNReal.ofReal_add (by linarith) (by positivity), ENNReal.ofReal_mul ht,
    ENNReal.ofReal_sub _ ht, ENNReal.ofReal_one]

/-- **The derivative of the expected logarithm along a segment** [LRR25, Theorem 4.7, (4.4)]. For a
probability measure `Q`, a function `f` with `∫ log (1 - t + t f) ∂Q ≤ 0` for every `t ∈ (0, 1)`
has `∫⁻ f ∂Q ≤ 1`. The bounds `log y ≥ 1 - 1 / y` and `-log y ≤ 1 / y - 1` give
`∫ (f - 1)⁺ / (1 + t (f - 1)⁺) ∂Q ≤ (1 - t)⁻¹ ∫ (1 - f)⁺ ∂Q`, and `t → 0` with Fatou's lemma
gives `∫ (f - 1)⁺ ∂Q ≤ ∫ (1 - f)⁺ ∂Q`. -/
lemma lintegral_le_one_of_forall_eintegral_log_nonpos [IsProbabilityMeasure Q] {f : Ω → ℝ≥0∞}
    (hf : AEMeasurable f Q)
    (h : ∀ t ∈ Ioo (0 : ℝ≥0∞) 1, ∫ᵉ ω, ENNReal.log (1 - t + t * f ω) ∂Q ≤ 0) :
    ∫⁻ ω, f ω ∂Q ≤ 1 := by
  have key (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
      ∫⁻ ω, (ENNReal.log (1 - ENNReal.ofReal t + ENNReal.ofReal t * f ω)).toENNReal ∂Q ≤
        ∫⁻ ω, (-ENNReal.log (1 - ENNReal.ofReal t + ENNReal.ofReal t * f ω)).toENNReal ∂Q :=
    eintegral_nonpos_iff_lintegral_le.mp
      (h _ ⟨ENNReal.ofReal_pos.mpr ht0, ENNReal.ofReal_lt_one.mpr ht1⟩)
  -- Step 1: `f` is almost surely finite, as the negative parts are bounded.
  have hfin : ∀ᵐ ω ∂Q, f ω ≠ ∞ := by
    have k := key 2⁻¹ (by norm_num) (by norm_num)
    have h_rhs : ∫⁻ ω, (-ENNReal.log (1 - ENNReal.ofReal 2⁻¹ + ENNReal.ofReal 2⁻¹ * f ω)).toENNReal
        ∂Q ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal (Real.log 2) ∂Q) (by simp)
        (lintegral_mono fun ω ↦ ?_)
      have h_ge : ENNReal.ofReal 2⁻¹ ≤ 1 - ENNReal.ofReal 2⁻¹ + ENNReal.ofReal 2⁻¹ * f ω := by
        refine le_trans (le_of_eq ?_) le_self_add
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
        norm_num
      have := ENNReal.log_le_log h_ge
      rw [ENNReal.log_ofReal_of_pos (by norm_num), Real.log_inv] at this
      refine (EReal.toENNReal_le_toENNReal ?_).trans_eq (EReal.real_coe_toENNReal _)
      rw [EReal.neg_le]
      exact_mod_cast this
    have h_lhs : ∫⁻ ω, (ENNReal.log (1 - ENNReal.ofReal 2⁻¹ + ENNReal.ofReal 2⁻¹ * f ω)).toENNReal
        ∂Q ≠ ∞ := ne_top_of_le_ne_top h_rhs k
    rw [ae_iff]
    by_contra h0
    refine h_lhs (lintegral_eq_top_of_measure_eq_top_ne_zero (by fun_prop) fun h' ↦ h0 ?_)
    refine measure_mono_null (fun ω hω ↦ ?_) h'
    simp only [ne_eq, Decidable.not_not, mem_ofPred_eq] at hω ⊢
    rw [hω, ENNReal.mul_top (by norm_num), add_top, ENNReal.log_top]
    rfl
  -- Step 2: for `t ∈ (0, 1)`, `∫ (x - 1)⁺ / (1 + t (x - 1)⁺) ≤ (1 - t)⁻¹ ∫ (1 - x)⁺`, `x = f`.
  set x : Ω → ℝ := fun ω ↦ (f ω).toReal with hx_def
  have hx_meas : AEMeasurable x Q := hf.ennreal_toReal
  have hx0 (ω : Ω) : 0 ≤ x ω := ENNReal.toReal_nonneg
  set a : ℝ → Ω → ℝ≥0∞ := fun t ω ↦
    ENNReal.ofReal (max (x ω - 1) 0 / (1 + t * max (x ω - 1) 0)) with ha_def
  set B : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (max (1 - x ω) 0) ∂Q with hB_def
  have hB : B ≤ 1 := by
    calc B ≤ ∫⁻ _, 1 ∂Q := lintegral_mono fun ω ↦ by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (max_le (by linarith [hx0 ω]) zero_le_one)
    _ = 1 := by simp
  have step2 (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
      ∫⁻ ω, a t ω ∂Q ≤ B * (ENNReal.ofReal (1 - t))⁻¹ := by
    have h1t : 0 < 1 - t := by linarith
    have k := key t ht0 ht1
    have h_lhs : ∫⁻ ω, ENNReal.ofReal t * a t ω ∂Q ≤
        ∫⁻ ω, (ENNReal.log (1 - ENNReal.ofReal t + ENNReal.ofReal t * f ω)).toENNReal ∂Q := by
      refine lintegral_mono_ae ?_
      filter_upwards [hfin] with ω hω
      rw [← ENNReal.ofReal_toReal hω, one_sub_add_mul_ofReal ht0.le ht1.le (hx0 ω),
        ENNReal.log_ofReal_of_pos (by nlinarith [hx0 ω]), EReal.real_coe_toENNReal, ha_def,
        ← ENNReal.ofReal_mul ht0.le, ← mul_div_assoc]
      refine (ENNReal.ofReal_le_ofReal (mul_posPart_div_le_log ht0.le)).trans_eq ?_
      rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
    have h_rhs : ∫⁻ ω, (-ENNReal.log (1 - ENNReal.ofReal t + ENNReal.ofReal t * f ω)).toENNReal ∂Q
        ≤ ∫⁻ ω, ENNReal.ofReal t * (ENNReal.ofReal (max (1 - x ω) 0) * (ENNReal.ofReal (1 - t))⁻¹)
          ∂Q := by
      refine lintegral_mono_ae ?_
      filter_upwards [hfin] with ω hω
      rw [← ENNReal.ofReal_toReal hω, one_sub_add_mul_ofReal ht0.le ht1.le (hx0 ω),
        ENNReal.log_ofReal_of_pos (by nlinarith [hx0 ω]), ← EReal.coe_neg,
        EReal.real_coe_toENNReal, ← ENNReal.ofReal_inv_of_pos h1t,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul ht0.le, ← mul_assoc,
        ← div_eq_mul_inv]
      refine le_trans (le_of_eq ?_)
        (ENNReal.ofReal_le_ofReal (neg_log_le_mul_posPart_div ht0.le (hx0 ω) ht1))
      rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
    have := (h_lhs.trans k).trans h_rhs
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr h1t).ne')] at this
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ht0).ne'
      ENNReal.ofReal_ne_top).mp this
  -- Step 3: `t → 0` along `(n + 2)⁻¹`, with Fatou's lemma: `∫ (x - 1)⁺ ≤ ∫ (1 - x)⁺`.
  set t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹ with ht_def
  have ht0 (n : ℕ) : 0 < t n := by positivity
  have ht1 (n : ℕ) : t n < 1 := inv_lt_one_of_one_lt₀ (by linarith [n.cast_nonneg (α := ℝ)])
  have ht_lim : Tendsto t atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have step3 : ∫⁻ ω, ENNReal.ofReal (max (x ω - 1) 0) ∂Q ≤ B := by
    have h_bound : Tendsto (fun n ↦ B * (ENNReal.ofReal (1 - t n))⁻¹) atTop (𝓝 B) := by
      have : Tendsto (fun n ↦ (ENNReal.ofReal (1 - t n))⁻¹) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n ↦ ENNReal.ofReal (1 - t n)) atTop (𝓝 1) := by
          have := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim)
          rwa [sub_zero, ENNReal.ofReal_one] at this
        have := h1.inv
        rwa [inv_one] at this
      have := ENNReal.Tendsto.const_mul this (Or.inl one_ne_zero) (a := B)
      rwa [mul_one] at this
    calc ∫⁻ ω, ENNReal.ofReal (max (x ω - 1) 0) ∂Q
    _ = ∫⁻ ω, liminf (fun n ↦ a (t n) ω) atTop ∂Q := by
      refine lintegral_congr fun ω ↦ (Tendsto.liminf_eq ?_).symm
      refine ENNReal.tendsto_ofReal ?_
      have : Tendsto (fun n ↦ 1 + t n * max (x ω - 1) 0) atTop (𝓝 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).add (ht_lim.mul_const (max (x ω - 1) 0))
        rwa [zero_mul, add_zero] at this
      have := (tendsto_const_nhds (x := max (x ω - 1) 0)).div this one_ne_zero
      rwa [div_one] at this
    _ ≤ liminf (fun n ↦ ∫⁻ ω, a (t n) ω ∂Q) atTop :=
      lintegral_liminf_le' fun n ↦ by fun_prop
    _ ≤ liminf (fun n ↦ B * (ENNReal.ofReal (1 - t n))⁻¹) atTop :=
      liminf_le_liminf (Eventually.of_forall fun n ↦ step2 (t n) (ht0 n) (ht1 n))
    _ = B := h_bound.liminf_eq
  -- Step 4: `x + (1 - x)⁺ = 1 + (x - 1)⁺`, integrated.
  have h_pt (ω : Ω) : ENNReal.ofReal (x ω) + ENNReal.ofReal (max (1 - x ω) 0) =
      1 + ENNReal.ofReal (max (x ω - 1) 0) := by
    rcases le_or_gt (x ω) 1 with h1 | h1
    · rw [max_eq_left (sub_nonneg.mpr h1), max_eq_right (sub_nonpos.mpr h1),
        ← ENNReal.ofReal_add (hx0 ω) (sub_nonneg.mpr h1)]
      simp
    · rw [max_eq_right (sub_nonpos.mpr h1.le), max_eq_left (sub_nonneg.mpr h1.le),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr h1.le)]
      simp
  have h_int : ∫⁻ ω, f ω ∂Q + B = 1 + ∫⁻ ω, ENNReal.ofReal (max (x ω - 1) 0) ∂Q := by
    rw [lintegral_congr_ae (g := fun ω ↦ ENNReal.ofReal (x ω)) ?_, hB_def,
      ← lintegral_add_left' (by fun_prop), lintegral_congr h_pt,
      lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    filter_upwards [hfin] with ω hω using (ENNReal.ofReal_toReal hω).symm
  refine ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top hB) ?_
  rw [h_int]
  gcongr

/-- **Jensen's inequality along a segment**: for a probability measure `Q` and a function `f` with
`∫⁻ f ∂Q ≤ 1`, `∫ log (1 - t + t f) ∂Q ≤ 0` for every `t ≤ 1`. -/
lemma eintegral_log_one_sub_add_mul_nonpos [IsProbabilityMeasure Q] {f : Ω → ℝ≥0∞}
    (hf : AEMeasurable f Q) (h : ∫⁻ ω, f ω ∂Q ≤ 1) {t : ℝ≥0∞} (ht : t ≤ 1) :
    ∫ᵉ ω, ENNReal.log (1 - t + t * f ω) ∂Q ≤ 0 := by
  refine eintegral_log_nonpos_of_lintegral_le_one (by fun_prop) ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top ht)]
  calc 1 - t + t * ∫⁻ ω, f ω ∂Q ≤ 1 - t + t * 1 := by gcongr
  _ = 1 := by rw [mul_one, tsub_add_cancel_of_le ht]

/-- For a probability measure `Q`, `∫⁻ f ∂Q ≤ 1` exactly when `∫ log (1 - t + t f) ∂Q ≤ 0` for
every `t ∈ (0, 1)` [LRR25, Theorem 4.7]. -/
lemma lintegral_le_one_iff_forall_eintegral_log_nonpos [IsProbabilityMeasure Q] {f : Ω → ℝ≥0∞}
    (hf : AEMeasurable f Q) :
    ∫⁻ ω, f ω ∂Q ≤ 1 ↔ ∀ t ∈ Ioo (0 : ℝ≥0∞) 1, ∫ᵉ ω, ENNReal.log (1 - t + t * f ω) ∂Q ≤ 0 :=
  ⟨fun h _ ht ↦ eintegral_log_one_sub_add_mul_nonpos hf h ht.2.le,
    lintegral_le_one_of_forall_eintegral_log_nonpos hf⟩

end Segment

/-! ### Dual feasibility of the reverse information projection -/

/-- For a finite measure `Q` absolutely continuous with respect to a null `S` of measures of mass
at most one, the density of a σ-finite measure `μ` with respect to the reverse information
projection is, `Q`-almost surely, the numeraire times the density of `μ` with respect to `Q`. -/
lemma rnDeriv_ripr_ae_eq [IsFiniteMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (hQS : Q.AbsolutelyContinuousSet S) (μ : Measure Ω) [SigmaFinite μ] :
    μ.rnDeriv (ripr Q S) =ᵐ[Q] fun ω ↦ numeraire Q S ω * μ.rnDeriv Q ω := by
  filter_upwards [Measure.rnDeriv_mul_rnDeriv' (μ := μ) (absolutelyContinuous_ripr hS hQS),
    rnDeriv_ripr hS (hQS.ae_ne_top (isEVar_numeraire Q hS))] with ω h_chain h_num
  rw [← h_chain, Pi.mul_apply, h_num, mul_comm]

/-- For a finite measure `Q` absolutely continuous with respect to a null `S` of measures of mass
at most one, every member `μ` of the effective null has `∫⁻ dμ/dP* ∂Q ≤ 1`, with `P*` the reverse
information projection (one direction of [LRR25, Theorem 3.6]). -/
lemma lintegral_rnDeriv_ripr_le_one [IsFiniteMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (hQS : Q.AbsolutelyContinuousSet S) (hμ : μ ∈ effectiveSet S) :
    ∫⁻ ω, μ.rnDeriv (ripr Q S) ω ∂Q ≤ 1 := by
  have := isFiniteMeasure_of_mem_effectiveSet hS hμ
  rw [lintegral_congr_ae (rnDeriv_ripr_ae_eq hS hQS μ)]
  exact lintegral_mul_le_of_mem_effectiveSet hμ (isEVar_numeraire Q hS)

/-- For a probability measure `Q` absolutely continuous with respect to a null `S` of measures of
mass at most one, every member `μ` of the effective null has `∫ log (dμ/dP*) ∂Q ≤ 0`, with `P*`
the reverse information projection (one direction of [LRR25, Theorem 3.6]). -/
lemma eintegral_log_rnDeriv_ripr_nonpos [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (hQS : Q.AbsolutelyContinuousSet S) (hμ : μ ∈ effectiveSet S) :
    ∫ᵉ ω, ENNReal.log (μ.rnDeriv (ripr Q S) ω) ∂Q ≤ 0 :=
  eintegral_log_nonpos_of_lintegral_le_one (by fun_prop) (lintegral_rnDeriv_ripr_le_one hS hQS hμ)

/-! ### Uniqueness through the midpoint -/

/-- The midpoint `(R + R') / 2` of two finite measures is finite. -/
lemma isFiniteMeasure_midpoint [IsFiniteMeasure R] [IsFiniteMeasure R'] :
    IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • R + (2⁻¹ : ℝ≥0∞) • R') :=
  have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • R) := ⟨by simp [ENNReal.mul_lt_top_iff]⟩
  have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • R') := ⟨by simp [ENNReal.mul_lt_top_iff]⟩
  inferInstance

/-- The density of the midpoint of two finite measures `R` and `R'` with respect to `R` is
`1 / 2 + (dR'/dR) / 2`, `R`-almost everywhere. -/
lemma rnDeriv_midpoint_left [IsFiniteMeasure R] [IsFiniteMeasure R'] :
    ((2⁻¹ : ℝ≥0∞) • R + (2⁻¹ : ℝ≥0∞) • R').rnDeriv R =ᵐ[R]
      fun ω ↦ 2⁻¹ + 2⁻¹ * R'.rnDeriv R ω := by
  have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • R) := ⟨by simp [ENNReal.mul_lt_top_iff]⟩
  have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • R') := ⟨by simp [ENNReal.mul_lt_top_iff]⟩
  filter_upwards [Measure.rnDeriv_add ((2⁻¹ : ℝ≥0∞) • R) ((2⁻¹ : ℝ≥0∞) • R') R,
    Measure.rnDeriv_smul_left_of_ne_top R R (r := 2⁻¹) (by simp),
    Measure.rnDeriv_smul_left_of_ne_top R' R (r := 2⁻¹) (by simp), Measure.rnDeriv_self R]
    with ω h_add h_left h_right h_self
  simp [h_add, h_left, h_right, h_self]

/-- Two finite measures `R` and `R'` equivalent to a probability measure `Q` are equal when the
expected logarithms under `Q` of the densities of their midpoint `(R + R') / 2` with respect to
`R` and with respect to `R'` are both nonpositive. -/
lemma eq_of_eintegral_log_rnDeriv_midpoint_nonpos [IsProbabilityMeasure Q] [IsFiniteMeasure R]
    [IsFiniteMeasure R'] (hRQ : R ≪ Q) (hQR : Q ≪ R) (hR'Q : R' ≪ Q) (hQR' : Q ≪ R')
    (h : ∫ᵉ ω, ENNReal.log (((2⁻¹ : ℝ≥0∞) • R + (2⁻¹ : ℝ≥0∞) • R').rnDeriv R ω) ∂Q ≤ 0)
    (h' : ∫ᵉ ω, ENNReal.log (((2⁻¹ : ℝ≥0∞) • R + (2⁻¹ : ℝ≥0∞) • R').rnDeriv R' ω) ∂Q ≤ 0) :
    R = R' := by
  have := isFiniteMeasure_midpoint (R := R) (R' := R')
  set g := R'.rnDeriv R with hg_def
  have hR'R : R' ≪ R := hR'Q.trans hQR
  have hg_top : ∀ᵐ ω ∂Q, g ω ≠ ∞ := hQR.ae_le (Measure.rnDeriv_ne_top R' R)
  have hg_zero : ∀ᵐ ω ∂Q, g ω ≠ 0 :=
    hQR'.ae_le ((Measure.rnDeriv_pos hR'R).mono fun _ hω ↦ hω.ne')
  -- Step 1: the densities of the midpoint are `u = 1 / 2 + g / 2` and `v = u / g`, with
  -- `g = dR'/dR`.
  set u : Ω → ℝ≥0∞ := fun ω ↦ 2⁻¹ + 2⁻¹ * g ω with hu_def
  set v : Ω → ℝ≥0∞ := fun ω ↦ (2⁻¹ + 2⁻¹ * g ω) / g ω with hv_def
  have hu : ∫ᵉ ω, ENNReal.log (u ω) ∂Q ≤ 0 := by
    have h_mid : ((2⁻¹ : ℝ≥0∞) • R + (2⁻¹ : ℝ≥0∞) • R').rnDeriv R =ᵐ[Q] u :=
      hQR.ae_le rnDeriv_midpoint_left
    rwa [eintegral_congr_ae (h_mid.mono fun ω hω ↦ by rw [hω])] at h
  have hv : ∫ᵉ ω, ENNReal.log (v ω) ∂Q ≤ 0 := by
    refine (eintegral_congr_ae ?_).symm.trans_le h'
    refine hQR.ae_le ?_
    filter_upwards [Measure.rnDeriv_mul_rnDeriv' (μ := (2⁻¹ : ℝ≥0∞) • R + (2⁻¹ : ℝ≥0∞) • R')
      (hRQ.trans hQR'), rnDeriv_midpoint_left (R := R) (R' := R'),
      Measure.inv_rnDeriv' (hRQ.trans hQR')]
      with ω h_chain h_mid h_inv
    rw [← h_chain, Pi.mul_apply, h_mid, ← h_inv, Pi.inv_apply]
    simp only [hv_def, hg_def, div_eq_mul_inv]
  -- Step 2: `v ≥ 1 / 2`, so that the expected logarithms add up: that of `u v` is nonpositive.
  have hv_ge : ∀ᵐ ω ∂Q, ((Real.log 2⁻¹ : ℝ) : EReal) ≤ ENNReal.log (v ω) := by
    filter_upwards [hg_zero, hg_top] with ω h0 h_top
    rw [← ENNReal.log_ofReal_of_pos (by norm_num), ENNReal.log_le_log_iff,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    calc (2 : ℝ≥0∞)⁻¹ = 2⁻¹ * g ω / g ω := by rw [mul_div_assoc, ENNReal.div_self h0 h_top, mul_one]
    _ ≤ (2⁻¹ + 2⁻¹ * g ω) / g ω := by gcongr; exact le_add_self
  have h_int : ∫ᵉ ω, ENNReal.log (u ω * v ω) ∂Q ≤ 0 := by
    simp only [ENNReal.log_mul_add]
    rw [eintegral_add (by fun_prop) (by fun_prop)
      (eintegrable_of_eintegral_ne_bot (eintegral_ne_bot_of_ae_ge hv_ge))
      (.inr (ne_top_of_le_ne_top (by simp) hv)) (.inl (ne_top_of_le_ne_top (by simp) hu))]
    exact add_nonpos hu hv
  -- Step 3: `u v ≥ 1` by the inequality of arithmetic and geometric means, so `u v = 1` and
  -- `g = 1`, `Q`-almost surely.
  have h_pt : ∀ᵐ ω ∂Q, 1 ≤ u ω * v ω ∧ (u ω * v ω = 1 → 1 = g ω) := by
    filter_upwards [hg_zero, hg_top] with ω h0 h_top
    simpa using And.intro
      (ENNReal.one_le_midpoint_div_mul_midpoint_div one_ne_zero ENNReal.one_ne_top h0 h_top)
      (ENNReal.eq_of_midpoint_div_mul_midpoint_div_eq_one one_ne_zero ENNReal.one_ne_top h0 h_top)
  have h_nonneg : ∀ᵐ ω ∂Q, 0 ≤ ENNReal.log (u ω * v ω) := by
    filter_upwards [h_pt] with ω hω
    rw [← ENNReal.log_one, ENNReal.log_le_log_iff]
    exact hω.1
  rw [eintegral_eq_lintegral_of_nonneg_ae h_nonneg, ← EReal.coe_ennreal_zero,
    EReal.coe_ennreal_le_coe_ennreal_iff, nonpos_iff_eq_zero, lintegral_eq_zero_iff' (by fun_prop)]
    at h_int
  have h_one : g =ᵐ[R] 1 := by
    refine hRQ.ae_le ?_
    filter_upwards [h_int, h_pt] with ω h0 hω
    refine (hω.2 (le_antisymm ?_ hω.1)).symm
    simpa [EReal.toENNReal_eq_zero_iff, ← ENNReal.log_one, ENNReal.log_le_log_iff] using h0
  rw [← Measure.withDensity_rnDeriv_eq R' R hR'R, withDensity_congr_ae h_one, withDensity_one]

/-! ### The numeraire on the set where it is finite -/

section NeTop

variable {X : Ω → ℝ≥0∞}

/-- The measure of density `X⁻¹` with respect to `Q` lives on the set where `X` is finite. -/
lemma withDensity_inv_restrict_ne_top (hX : Measurable X) :
    (Q.restrict {ω | X ω ≠ ∞}).withDensity (fun ω ↦ (X ω)⁻¹) =
      Q.withDensity fun ω ↦ (X ω)⁻¹ := by
  rw [← withDensity_indicator (s := {ω | X ω ≠ ∞}) ((measurableSet_singleton ∞).compl.preimage hX)]
  congr 1
  ext ω
  by_cases hω : X ω = ∞ <;> simp [hω]

/-- A numeraire under a finite measure `Q` is a numeraire under `Q` conditioned on the set where
it is finite (part of [LRR25, Theorem 3.13, (3.7)]). -/
lemma IsNumeraire.cond_ne_top [IsFiniteMeasure Q] (hX : IsNumeraire X S Q) :
    IsNumeraire X S Q[|{ω | X ω ≠ ∞}] := by
  rcases eq_or_ne (Q {ω | X ω ≠ ∞}) 0 with h0 | h0
  · rw [cond_eq_zero_of_meas_eq_zero h0, ← Measure.restrict_eq_zero.mpr h0]
    exact hX.restrict_ne_top
  · rw [cond]
    exact IsNumeraireFor.smul hX.restrict_ne_top (ENNReal.inv_ne_top.mpr h0)

/-- For the numeraire `X` of a null of measures of mass at most one under a finite measure `Q`,
the reverse information projection is the measure of density `X⁻¹` with respect to the
restriction of `Q` to the set where `X` is finite. -/
lemma IsNumeraire.ripr_eq_restrict [IsFiniteMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (hX : IsNumeraire X S Q) :
    ripr Q S = (Q.restrict {ω | X ω ≠ ∞}).withDensity fun ω ↦ (X ω)⁻¹ := by
  rw [hX.ripr_eq hS, withDensity_inv_restrict_ne_top hX.measurable]

/-- The reverse information projection is equivalent to `Q` on the set where the numeraire is
finite, and vanishes off it: it is absolutely continuous with respect to the restriction of `Q`
to that set [LRR25, Theorem 3.13, (3.6)]. -/
lemma IsNumeraire.ripr_absolutelyContinuous_restrict [IsFiniteMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hX : IsNumeraire X S Q) :
    ripr Q S ≪ Q.restrict {ω | X ω ≠ ∞} := by
  rw [hX.ripr_eq_restrict hS]
  exact withDensity_absolutelyContinuous _ _

/-- The restriction of `Q` to the set where the numeraire is finite is absolutely continuous with
respect to the reverse information projection [LRR25, Theorem 3.13, (3.6)]. -/
lemma IsNumeraire.restrict_absolutelyContinuous_ripr [IsFiniteMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hX : IsNumeraire X S Q) :
    Q.restrict {ω | X ω ≠ ∞} ≪ ripr Q S := by
  rw [hX.ripr_eq_restrict hS]
  refine withDensity_absolutelyContinuous' hX.measurable.inv.aemeasurable ?_
  filter_upwards [ae_restrict_mem ((measurableSet_singleton ∞).compl.preimage hX.measurable)]
    with ω hω using by simpa using hω

/-- The reverse information projection, divided by the mass `Q(X < ∞)` of the set where the
numeraire `X` is finite, belongs to the effective null [LRR25, Theorem 3.13, (3.6)]. -/
lemma IsNumeraire.inv_smul_ripr_mem_effectiveSet [IsFiniteMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hX : IsNumeraire X S Q) :
    (Q {ω | X ω ≠ ∞})⁻¹ • ripr Q S ∈ effectiveSet S := by
  have h_fsupport : Q X.fsupport = Q {ω | X ω ≠ ∞} := by
    refine measure_congr ?_
    filter_upwards [hX.ae_ne_zero hS] with ω hω
    simp [hω]
  rw [← h_fsupport, hX.ripr_eq hS]
  exact (isNumeraire_iff_smul_withDensity_inv_mem_effectiveSet.mp hX).2

/-- The reverse information projection is `Q(X < ∞)` times a member of the effective null, with
`X` the numeraire [LRR25, Theorem 3.13, (3.6)]. -/
lemma IsNumeraire.ripr_eq_smul [IsFiniteMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (hX : IsNumeraire X S Q) :
    ripr Q S = Q {ω | X ω ≠ ∞} • ((Q {ω | X ω ≠ ∞})⁻¹ • ripr Q S) := by
  rcases eq_or_ne (Q {ω | X ω ≠ ∞}) 0 with h0 | h0
  · simp [hX.ripr_eq_restrict hS, Measure.restrict_eq_zero.mpr h0]
  · rw [smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_smul]

/-- The reverse information projection of `Q` conditioned on the set where the numeraire `X` is
finite is that of `Q` divided by `Q(X < ∞)` [LRR25, Theorem 3.13, (3.7)]. -/
lemma IsNumeraire.ripr_cond_ne_top [IsFiniteMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (hX : IsNumeraire X S Q) :
    ripr Q[|{ω | X ω ≠ ∞}] S = (Q {ω | X ω ≠ ∞})⁻¹ • ripr Q S := by
  rw [hX.cond_ne_top.ripr_eq hS, hX.ripr_eq_restrict hS, cond, withDensity_smul_measure]

end NeTop

/-! ### The dual characterizations -/

/-- **The dual characterizations of the reverse information projection** [LRR25, Theorem 3.6].
Let `S` be a null of measures of mass at most one, `Q` a probability measure and `R` a member of
the effective null equivalent to `Q`. The following are equivalent: `R` is the reverse information
projection of `Q` on `S`; `∫⁻ dP/dR ∂Q ≤ 1` for every member `P` of the effective null;
`∫ log (dP/dR) ∂Q ≤ 0` for every member `P` of the effective null. Here `dP/dR` is
`P.rnDeriv R`, and `Q` is absolutely continuous with respect to `S`, as it is with respect to `R`.
-/
lemma tfae_eq_ripr [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (hR : R ∈ effectiveSet S) (hRQ : R ≪ Q) (hQR : Q ≪ R) :
    List.TFAE [R = ripr Q S,
      ∀ P ∈ effectiveSet S, ∫⁻ ω, P.rnDeriv R ω ∂Q ≤ 1,
      ∀ P ∈ effectiveSet S, ∫ᵉ ω, ENNReal.log (P.rnDeriv R ω) ∂Q ≤ 0] := by
  have hQS : Q.AbsolutelyContinuousSet S :=
    hQR.trans_absolutelyContinuousSet (absolutelyContinuousSet_of_mem_effectiveSet hR)
  have := isFiniteMeasure_of_mem_effectiveSet hS hR
  tfae_have 1 → 2 := by
    rintro rfl P hP
    exact lintegral_rnDeriv_ripr_le_one hS hQS hP
  tfae_have 2 → 3 := fun h P hP ↦
    eintegral_log_nonpos_of_lintegral_le_one (by fun_prop) (h P hP)
  tfae_have 3 → 1 := fun h ↦ by
    have hP := ripr_mem_effectiveSet Q hS
    exact eq_of_eintegral_log_rnDeriv_midpoint_nonpos hRQ hQR
      (withDensity_absolutelyContinuous _ _) (absolutelyContinuous_ripr hS hQS)
      (h _ (convex_effectiveSet hR hP zero_le zero_le ENNReal.inv_two_add_inv_two))
      (eintegral_log_rnDeriv_ripr_nonpos hS hQS
        (convex_effectiveSet hR hP zero_le zero_le ENNReal.inv_two_add_inv_two))
  tfae_finish

/-- **The dual characterizations of the reverse information projection, for any alternative**
[LRR25, Theorem 3.13]. Let `S` be a null of measures of mass at most one, `X` the numeraire under
a finite measure `Q`, `A = {X < ∞}`, and `R` a measure absolutely continuous with respect to `Q`,
with respect to which the restriction of `Q` to `A` is absolutely continuous, and that is `Q(A)`
times a member of the effective null. The following are equivalent: `R` is the reverse
information projection; `∫⁻_A dP/dR ∂Q ≤ 1` for every member `P` of the effective null;
`∫_A log (Q(A) dP/dR) ∂Q ≤ 0` for every member `P` of the effective null. -/
lemma IsNumeraire.tfae_eq_ripr [IsFiniteMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    {X : Ω → ℝ≥0∞} (hX : IsNumeraire X S Q) (hRQ : R ≪ Q)
    (hQR : Q.restrict {ω | X ω ≠ ∞} ≪ R) (hRS : ∃ P ∈ effectiveSet S, R = Q {ω | X ω ≠ ∞} • P) :
    List.TFAE [R = ripr Q S,
      ∀ P ∈ effectiveSet S, ∫⁻ ω in {ω | X ω ≠ ∞}, P.rnDeriv R ω ∂Q ≤ 1,
      ∀ P ∈ effectiveSet S,
        ∫ᵉ ω in {ω | X ω ≠ ∞}, ENNReal.log (Q {ω | X ω ≠ ∞} * P.rnDeriv R ω) ∂Q ≤ 0] := by
  set A := {ω | X ω ≠ ∞} with hA_def
  have hA : MeasurableSet A := (measurableSet_singleton ∞).compl.preimage hX.measurable
  obtain ⟨R₀, hR₀, rfl⟩ := hRS
  -- Step 1: if `Q(A) = 0`, the three conditions hold.
  rcases eq_or_ne (Q A) 0 with h0 | h0
  · have h_ripr : ripr Q S = 0 := by rw [hX.ripr_eq_smul hS, h0, zero_smul]
    have h_restrict : Q.restrict A = 0 := Measure.restrict_eq_zero.mpr h0
    have h1 : Q A • R₀ = ripr Q S := by rw [h_ripr, h0, zero_smul]
    have h2 : ∀ P ∈ effectiveSet S, ∫⁻ ω in A, P.rnDeriv (Q A • R₀) ω ∂Q ≤ 1 := by
      simp [h_restrict]
    have h3 : ∀ P ∈ effectiveSet S,
        ∫ᵉ ω in A, ENNReal.log (Q A * P.rnDeriv (Q A • R₀) ω) ∂Q ≤ 0 := by
      simp [h_restrict]
    tfae_have 1 ↔ 2 := iff_of_true h1 h2
    tfae_have 1 ↔ 3 := iff_of_true h1 h3
    tfae_finish
  -- Step 2: otherwise, `R₀` is equivalent to `Q` conditioned on `A`, a probability measure.
  have hQA_top : Q A ≠ ∞ := measure_ne_top _ _
  have : IsProbabilityMeasure Q[|A] := cond_isProbabilityMeasure h0
  have : IsFiniteMeasure R₀ := isFiniteMeasure_of_mem_effectiveSet hS hR₀
  have hR₀A : R₀.restrict A = R₀ :=
    Measure.restrict_eq_self_of_ae_mem ((isEVar_effectiveSet_iff.mpr hX.isEVar).ae_ne_top hR₀)
  have hR₀Q : R₀ ≪ Q[|A] := by
    rw [← hR₀A, cond]
    exact (((Measure.absolutelyContinuous_smul h0).trans hRQ).restrict A).trans
      (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr hQA_top))
  have hQR₀ : Q[|A] ≪ R₀ := by
    rw [cond]
    exact Measure.smul_absolutelyContinuous.trans (hQR.trans Measure.smul_absolutelyContinuous)
  -- Step 3: the three conditions are those of `tfae_eq_ripr` for `R₀` under `Q[|A]`.
  have h1 : Q A • R₀ = ripr Q S ↔ R₀ = ripr Q[|A] S := by
    rw [hX.ripr_cond_ne_top hS]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← h, smul_smul, ENNReal.inv_mul_cancel h0 hQA_top, one_smul]
    · rw [h, smul_smul, ENNReal.mul_inv_cancel h0 hQA_top, one_smul]
  have h_rnDeriv (P : Measure Ω) (hP : P ∈ effectiveSet S) :
      P.rnDeriv (Q A • R₀) =ᵐ[Q.restrict A] fun ω ↦ (Q A)⁻¹ * P.rnDeriv R₀ ω := by
    have : IsFiniteMeasure P := isFiniteMeasure_of_mem_effectiveSet hS hP
    refine (hQR.trans Measure.smul_absolutelyContinuous).ae_le ?_
    filter_upwards [Measure.rnDeriv_smul_right_of_ne_top P R₀ h0 hQA_top] with ω hω
    rw [hω, Pi.smul_apply, smul_eq_mul]
  have h2 (P : Measure Ω) (hP : P ∈ effectiveSet S) :
      ∫⁻ ω in A, P.rnDeriv (Q A • R₀) ω ∂Q = ∫⁻ ω, P.rnDeriv R₀ ω ∂Q[|A] := by
    rw [lintegral_congr_ae (h_rnDeriv P hP), lintegral_const_mul _ (by fun_prop), cond,
      lintegral_smul_measure, smul_eq_mul]
  have h3 (P : Measure Ω) (hP : P ∈ effectiveSet S) :
      ∫ᵉ ω in A, ENNReal.log (Q A * P.rnDeriv (Q A • R₀) ω) ∂Q ≤ 0 ↔
        ∫ᵉ ω, ENNReal.log (P.rnDeriv R₀ ω) ∂Q[|A] ≤ 0 := by
    have h_eq : ∫ᵉ ω in A, ENNReal.log (Q A * P.rnDeriv (Q A • R₀) ω) ∂Q =
        ∫ᵉ ω in A, ENNReal.log (P.rnDeriv R₀ ω) ∂Q := by
      refine eintegral_congr_ae ?_
      filter_upwards [h_rnDeriv P hP] with ω hω
      rw [hω, ← mul_assoc, ENNReal.mul_inv_cancel h0 hQA_top, one_mul]
    have h_pos : (0 : EReal) < ((Q A)⁻¹ : ℝ≥0∞) :=
      EReal.coe_ennreal_pos.mpr (ENNReal.inv_pos.mpr hQA_top)
    rw [h_eq, cond, eintegral_smul_measure (ENNReal.inv_ne_top.mpr h0), EReal.mul_nonpos_iff]
    simp [h_pos.le, h_pos.not_ge]
  rw [h1, forall₂_congr fun P hP ↦ by rw [h2 P hP], forall₂_congr h3]
  exact tfae_eq_ripr hS hR₀ hR₀Q hQR₀


/-! ### With a reference measure -/

/-- **The reverse information projection with a reference measure** [LRR25, Theorem 4.7]. Let the
members of a null `S` have mass at most one and be absolutely continuous with respect to a
σ-finite measure `μ`, and let `R` be a member of the effective null equivalent to the probability
measure `Q`. With `p` and `r` the densities of `P ∈ S` and `R` with respect to `μ`, the following
are equivalent: `R` is the reverse information projection; `∫⁻ p / r ∂Q ≤ 1` for every `P ∈ S`
[LRR25, (4.3)]; and `∫ log (((1 - t) r + t p) / r) ∂Q ≤ 0` for every `t ∈ (0, 1)` and every
`P ∈ S` [LRR25, (4.4)]. The conditions need only be checked on `S`, not on the effective null as
in `ProbabilityTheory.tfae_eq_ripr`. The paper's hypotheses that `Q ≪ μ` and that `Q` is
absolutely continuous with respect to `S` follow from `Q ≪ R`. -/
lemma tfae_eq_ripr_of_dominated [IsProbabilityMeasure Q] [SigmaFinite μ] (hS : ∀ P ∈ S, P univ ≤ 1)
    (hSμ : ∀ P ∈ S, P ≪ μ) (hR : R ∈ effectiveSet S) (hRQ : R ≪ Q) (hQR : Q ≪ R) :
    List.TFAE [R = ripr Q S,
      ∀ P ∈ S, ∫⁻ ω, P.rnDeriv μ ω / R.rnDeriv μ ω ∂Q ≤ 1,
      ∀ P ∈ S, ∀ t ∈ Ioo (0 : ℝ≥0∞) 1,
        ∫ᵉ ω, ENNReal.log (((1 - t) * R.rnDeriv μ ω + t * P.rnDeriv μ ω) / R.rnDeriv μ ω) ∂Q
          ≤ 0] := by
  have := isFiniteMeasure_of_mem_effectiveSet hS hR
  have hRμ : R ≪ μ := absolutelyContinuous_of_mem_effectiveSet hR hSμ
  have hQμ : Q ≪ μ := hQR.trans hRμ
  have hQS : Q.AbsolutelyContinuousSet S :=
    hQR.trans_absolutelyContinuousSet (absolutelyContinuousSet_of_mem_effectiveSet hR)
  -- `p / r` is `Q`-almost surely the density `dP/dR`
  have h_div (P : Measure Ω) (hP : P ∈ S) :
      (fun ω ↦ P.rnDeriv μ ω / R.rnDeriv μ ω) =ᵐ[Q] P.rnDeriv R :=
    have : IsFiniteMeasure P := ⟨(hS P hP).trans_lt ENNReal.one_lt_top⟩
    hQR.ae_le (Measure.rnDeriv_eq_div (hSμ P hP) hRμ).symm
  tfae_have 1 → 2 := by
    rintro rfl P hP
    rw [lintegral_congr_ae (h_div P hP)]
    exact lintegral_rnDeriv_ripr_le_one hS hQS (subset_effectiveSet hP)
  tfae_have 2 → 1 := fun h ↦ by
    have hX := (isNumeraire_div_rnDeriv_iff hS hSμ hQμ hR hQR).mpr h
    have h_eq : (fun ω ↦ Q.rnDeriv μ ω / R.rnDeriv μ ω) =ᵐ[Q] Q.rnDeriv R :=
      hQR.ae_le (Measure.rnDeriv_eq_div hQμ hRμ).symm
    rw [hX.ripr_eq hS]
    calc R = Q.withDensity (R.rnDeriv Q) := (Measure.withDensity_rnDeriv_eq R Q hRQ).symm
    _ = Q.withDensity fun ω ↦ (Q.rnDeriv μ ω / R.rnDeriv μ ω)⁻¹ := by
      refine withDensity_congr_ae ?_
      filter_upwards [h_eq, Measure.inv_rnDeriv hQR] with ω hω h_inv
      rw [hω, ← h_inv, Pi.inv_apply]
  tfae_have 2 ↔ 3 := by
    have hr_pos : ∀ᵐ ω ∂Q, R.rnDeriv μ ω ≠ 0 := by
      filter_upwards [hQR.ae_le (Measure.rnDeriv_pos hRμ)] with ω hω using hω.ne'
    have hr_top : ∀ᵐ ω ∂Q, R.rnDeriv μ ω ≠ ∞ := hQμ.ae_le (Measure.rnDeriv_ne_top R μ)
    refine forall₂_congr fun P hP ↦ ?_
    rw [lintegral_le_one_iff_forall_eintegral_log_nonpos (by fun_prop)]
    refine forall₂_congr fun t ht ↦ ?_
    rw [eintegral_congr_ae ?_]
    filter_upwards [hr_pos, hr_top] with ω h0 htop
    rw [ENNReal.add_div, mul_div_assoc, ENNReal.div_self h0 htop, mul_one, mul_div_assoc]
  tfae_finish

end ProbabilityTheory
