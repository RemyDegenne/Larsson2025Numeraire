/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Statlib.EValues.NumeraireExistence

/-!
# Log-optimal e-variables are numeraires, for any expected logarithm

Let `S` be a null and `Q` a finite measure. An e-variable `X` for `S` is log-optimal under `Q`
when `∫ᵉ ω in {X ≠ ∞}, log (Y / X) ∂Q ≤ 0` for every e-variable `Y`: the expected logarithm of the
ratio of any e-variable to `X` is nonpositive on the event where `X` is finite. A `Q`-almost
surely positive e-variable is log-optimal exactly when it is a numeraire, and log-optimal
e-variables are `Q`-almost surely unique [LRR25, Proposition 2.4]. Unlike
`ProbabilityTheory.IsEVar.isNumeraire_of_maxEPower_le`, this assumes nothing on the expected
logarithm of `X`, which may be infinite, and `X` may be infinite with positive `Q`-probability.

The restriction to `{X ≠ ∞}` replaces the convention `∞ / ∞ = 1` of [LRR25, (1.1)]: with the
division of `ℝ≥0∞`, the ratio `Y / X` vanishes where `X` is infinite, and the expected logarithm
over the whole space would be `⊥` as soon as `Q (X = ∞) > 0`.

The uniqueness compares two log-optimal e-variables `X` and `X'` with their midpoint
`Z = (X + X') / 2`, which is an e-variable: the logarithms of `Z / X` and `Z / X'` are at least
`log (1 / 2)`, their sum `log (Z² / (X X'))` is nonnegative by the inequality of arithmetic and
geometric means, and it has a nonpositive expectation, so that it vanishes almost surely, which
forces `X = X'`. A log-optimal e-variable is then `Q`-almost surely the numeraire, which exists
and is log-optimal by Jensen's inequality.

## Main statements

* `ProbabilityTheory.IsNumeraire.setEIntegral_log_div_nonpos`: a numeraire is log-optimal.
* `ProbabilityTheory.ae_eq_of_setEIntegral_log_div_nonpos`: two `Q`-almost surely positive
  log-optimal e-variables are `Q`-almost surely equal [LRR25, Proposition 2.4].
* `ProbabilityTheory.isNumeraire_of_setEIntegral_log_div_nonpos`,
  `ProbabilityTheory.isNumeraire_iff_setEIntegral_log_div_nonpos`: a `Q`-almost surely positive
  e-variable is a numeraire exactly when it is log-optimal [LRR25, Proposition 2.4].

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

/-! ### The inequality of arithmetic and geometric means for the midpoint -/

namespace ENNReal

variable {x y : ℝ≥0∞}

/-- The midpoint `z = (x + y) / 2` of two positive finite numbers satisfies `x y ≤ z²`, in the
form `1 ≤ (z / x) (z / y)`, and the equality holds only when `x = y`. -/
private lemma one_le_midpoint_div_mul_midpoint_div_and (hx0 : x ≠ 0) (hx : x ≠ ∞) (hy0 : y ≠ 0)
    (hy : y ≠ ∞) :
    1 ≤ (2⁻¹ * x + 2⁻¹ * y) / x * ((2⁻¹ * x + 2⁻¹ * y) / y) ∧
      ((2⁻¹ * x + 2⁻¹ * y) / x * ((2⁻¹ * x + 2⁻¹ * y) / y) = 1 → x = y) := by
  lift x to ℝ≥0 using hx
  lift y to ℝ≥0 using hy
  have hx0' : x ≠ 0 := by exact_mod_cast hx0
  have hy0' : y ≠ 0 := by exact_mod_cast hy0
  have ha : (0 : ℝ) < x := by positivity
  have hb : (0 : ℝ) < y := by positivity
  rw [show 2⁻¹ * (x : ℝ≥0∞) + 2⁻¹ * y = ((2⁻¹ * x + 2⁻¹ * y : ℝ≥0) : ℝ≥0∞) by push_cast; rfl,
    ← coe_div hx0', ← coe_div hy0', ← coe_mul, ← coe_one, coe_le_coe, coe_inj, coe_inj,
    ← NNReal.coe_le_coe, ← NNReal.coe_inj, ← NNReal.coe_inj]
  push_cast
  rw [div_mul_div_comm, one_le_div (by positivity), div_eq_one_iff_eq (by positivity)]
  exact ⟨by nlinarith [sq_nonneg ((x : ℝ) - y)], fun h ↦ by nlinarith [sq_nonneg ((x : ℝ) - y)]⟩

/-- The midpoint `z = (x + y) / 2` of two positive finite numbers satisfies
`1 ≤ (z / x) (z / y)`. -/
lemma one_le_midpoint_div_mul_midpoint_div (hx0 : x ≠ 0) (hx : x ≠ ∞) (hy0 : y ≠ 0)
    (hy : y ≠ ∞) :
    1 ≤ (2⁻¹ * x + 2⁻¹ * y) / x * ((2⁻¹ * x + 2⁻¹ * y) / y) :=
  (one_le_midpoint_div_mul_midpoint_div_and hx0 hx hy0 hy).1

/-- The midpoint `z = (x + y) / 2` of two positive finite numbers satisfies `(z / x) (z / y) = 1`
only when `x = y`. -/
lemma eq_of_midpoint_div_mul_midpoint_div_eq_one (hx0 : x ≠ 0) (hx : x ≠ ∞) (hy0 : y ≠ 0)
    (hy : y ≠ ∞) (h : (2⁻¹ * x + 2⁻¹ * y) / x * ((2⁻¹ * x + 2⁻¹ * y) / y) = 1) : x = y :=
  (one_le_midpoint_div_mul_midpoint_div_and hx0 hx hy0 hy).2 h

/-- For positive `x` and `y`, possibly infinite, with midpoint `z = (x + y) / 2`, the product of
`z / x` on `{x ≠ ∞}` (and `1` elsewhere) and of `z / y` on `{y ≠ ∞}` is at least `1`, and it is
`1` only when `x = y`. -/
lemma one_le_ite_midpoint_div_mul_ite_midpoint_div (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    1 ≤ (if x = ∞ then 1 else (2⁻¹ * x + 2⁻¹ * y) / x) *
        (if y = ∞ then 1 else (2⁻¹ * x + 2⁻¹ * y) / y) ∧
      ((if x = ∞ then 1 else (2⁻¹ * x + 2⁻¹ * y) / x) *
        (if y = ∞ then 1 else (2⁻¹ * x + 2⁻¹ * y) / y) = 1 → x = y) := by
  rcases eq_or_ne x ∞ with rfl | hx <;> rcases eq_or_ne y ∞ with rfl | hy
  · simp
  · simp [mul_top, top_div_of_ne_top hy, hy]
  · simp [mul_top, top_div_of_ne_top hx, hx]
  · simpa [hx, hy] using one_le_midpoint_div_mul_midpoint_div_and hx0 hx hy0 hy

end ENNReal

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {f : α → EReal}

/-- The extended integral of a function bounded below by a real constant, for a finite measure,
is not `⊥`. -/
lemma eintegral_ne_bot_of_ae_ge [IsFiniteMeasure μ] {c : ℝ} (hf : ∀ᵐ x ∂μ, (c : EReal) ≤ f x) :
    ∫ᵉ x, f x ∂μ ≠ ⊥ := by
  refine ne_bot_of_le_ne_bot ?_ (eintegral_mono_ae hf)
  rw [eintegral_const, ← EReal.coe_ennreal_toReal (measure_ne_top μ univ), ← EReal.coe_mul]
  exact EReal.coe_ne_bot _

end MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {S : Set (Measure Ω)}
  {X X' Y : Ω → ℝ≥0∞}

/-- An e-variable `Y` modified to be `∞` where another e-variable `X` is infinite is an
e-variable: the event `{X = ∞}` is null for every member of the null. -/
lemma IsEVar.ite_eq_top (hY : IsEVar Y S) (hX : IsEVar X S) :
    IsEVar (fun ω ↦ if X ω = ∞ then ∞ else Y ω) S :=
  hY.congr (Measurable.ite ((measurableSet_singleton ∞).preimage hX.measurable) measurable_const
    hY.measurable) fun P hP ↦ by
    filter_upwards [hX.ae_ne_top hP] with ω hω
    simp [hω]

/-- The expected logarithm of `Y / X` on the event `{X ≠ ∞}` is the expected logarithm over the
whole space of the ratio that is `Y / X` on this event and `1` elsewhere. -/
lemma setEIntegral_ne_top_log_div (hX : Measurable X) (Y : Ω → ℝ≥0∞) :
    ∫ᵉ ω in {ω | X ω ≠ ∞}, ENNReal.log (Y ω / X ω) ∂Q =
      ∫ᵉ ω, ENNReal.log (if X ω = ∞ then 1 else Y ω / X ω) ∂Q := by
  have hs : MeasurableSet {ω | X ω ≠ ∞} := (measurableSet_singleton ∞).compl.preimage hX
  rw [eintegral_eq_setEIntegral_of_eq_zero (μ := Q) hs (ae_of_all _ fun ω hω ↦ by
    simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hω
    simp [hω])]
  refine eintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem hs] with ω hω
  simp [hω]

/-- A numeraire under a finite measure `Q` is a numeraire under the restriction of `Q` to the
event where it is finite. -/
lemma IsNumeraire.restrict_ne_top [IsFiniteMeasure Q] (hX : IsNumeraire X S Q) :
    IsNumeraire X S (Q.restrict {ω | X ω ≠ ∞}) := by
  have h_fs : Q.restrict {ω | X ω ≠ ∞} X.fsupport = Q X.fsupport := by
    rw [Measure.restrict_apply hX.isEVar.measurable_fsupport, inter_eq_left.mpr]
    exact fun ω hω ↦ hω.1
  refine isNumeraire_of_lintegral_div_le hX.isEVar (measure_ne_top _ _) fun Y hY ↦ ?_
  rw [h_fs]
  exact (setLIntegral_le_lintegral _ _).trans (hX.lintegral_div_le_measure_fsupport hY)

/-- **Numeraires are log-optimal** [LRR25, Proposition 2.4]. For a finite measure `Q` and any null,
the expected logarithm of the ratio of an e-variable `Y` to a numeraire `X`, on the event where
`X` is finite, is nonpositive. -/
lemma IsNumeraire.setEIntegral_log_div_nonpos [IsFiniteMeasure Q] (hX : IsNumeraire X S Q)
    (hY : IsEVar Y S) :
    ∫ᵉ ω in {ω | X ω ≠ ∞}, ENNReal.log (Y ω / X ω) ∂Q ≤ 0 :=
  hX.restrict_ne_top.eintegral_log_div_nonpos hY

/-- **Uniqueness of log-optimal e-variables** [LRR25, Proposition 2.4]. For a finite measure `Q`
and any null, two `Q`-almost surely positive e-variables `X` and `X'` that are log-optimal,
`∫ᵉ ω in {X ≠ ∞}, log (Y / X) ∂Q ≤ 0` for every e-variable `Y` and likewise for `X'`, are
`Q`-almost surely equal. Only the log-optimality against their midpoint `(X + X') / 2` is used. -/
lemma ae_eq_of_setEIntegral_log_div_nonpos [IsFiniteMeasure Q] (hX : IsEVar X S)
    (hX' : IsEVar X' S) (hX0 : ∀ᵐ ω ∂Q, X ω ≠ 0) (hX'0 : ∀ᵐ ω ∂Q, X' ω ≠ 0)
    (h : ∀ Y, IsEVar Y S → ∫ᵉ ω in {ω | X ω ≠ ∞}, ENNReal.log (Y ω / X ω) ∂Q ≤ 0)
    (h' : ∀ Y, IsEVar Y S → ∫ᵉ ω in {ω | X' ω ≠ ∞}, ENNReal.log (Y ω / X' ω) ∂Q ≤ 0) :
    X =ᵐ[Q] X' := by
  -- Step 1: the midpoint `Z` is an e-variable, and the ratios `u = Z / X` and `v = Z / X'`,
  -- replaced by `1` where the denominator is infinite, have nonpositive expected logarithms.
  set Z : Ω → ℝ≥0∞ := fun ω ↦ 2⁻¹ * X ω + 2⁻¹ * X' ω with hZ_def
  have hZ : IsEVar Z S := by
    have hZ_eq : Z = (2⁻¹ : ℝ≥0∞) • X + (2⁻¹ : ℝ≥0∞) • X' := by ext ω; simp [hZ_def]
    rw [hZ_eq]
    exact convex_isEVar S hX hX' (by norm_num) (by norm_num) ENNReal.inv_two_add_inv_two
  set u : Ω → ℝ≥0∞ := fun ω ↦ if X ω = ∞ then 1 else Z ω / X ω with hu_def
  set v : Ω → ℝ≥0∞ := fun ω ↦ if X' ω = ∞ then 1 else Z ω / X' ω with hv_def
  have hu_meas : Measurable u := Measurable.ite
    ((measurableSet_singleton ∞).preimage hX.measurable) measurable_const
    (hZ.measurable.div hX.measurable)
  have hv_meas : Measurable v := Measurable.ite
    ((measurableSet_singleton ∞).preimage hX'.measurable) measurable_const
    (hZ.measurable.div hX'.measurable)
  have hu : ∫ᵉ ω, ENNReal.log (u ω) ∂Q ≤ 0 := by
    simpa only [setEIntegral_ne_top_log_div hX.measurable] using h Z hZ
  have hv : ∫ᵉ ω, ENNReal.log (v ω) ∂Q ≤ 0 := by
    simpa only [setEIntegral_ne_top_log_div hX'.measurable] using h' Z hZ
  -- Step 2: `v ≥ 1 / 2`, so that the expected logarithm of `v` is not `⊥`.
  have hv_ge : ∀ᵐ ω ∂Q, ((Real.log 2⁻¹ : ℝ) : EReal) ≤ ENNReal.log (v ω) := by
    filter_upwards [hX'0] with ω hω
    rw [← ENNReal.log_ofReal_of_pos (by norm_num), ENNReal.log_le_log_iff,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    simp only [hv_def]
    split_ifs with h_top
    · norm_num
    · calc (2 : ℝ≥0∞)⁻¹ = 2⁻¹ * X' ω / X' ω := by
            rw [mul_div_assoc, ENNReal.div_self hω h_top, mul_one]
        _ ≤ Z ω / X' ω := by gcongr; exact le_add_self
  have hv_bot : ∫ᵉ ω, ENNReal.log (v ω) ∂Q ≠ ⊥ := eintegral_ne_bot_of_ae_ge hv_ge
  -- Step 3: the expected logarithm of `u v` is nonpositive, while `u v ≥ 1`, so `u v = 1`.
  have h_pt : ∀ᵐ ω ∂Q, 1 ≤ u ω * v ω ∧ (u ω * v ω = 1 → X ω = X' ω) := by
    filter_upwards [hX0, hX'0] with ω h0 h0'
    exact ENNReal.one_le_ite_midpoint_div_mul_ite_midpoint_div h0 h0'
  have h_nonneg : ∀ᵐ ω ∂Q, 0 ≤ ENNReal.log (u ω * v ω) := by
    filter_upwards [h_pt] with ω hω
    rw [← ENNReal.log_one, ENNReal.log_le_log_iff]
    exact hω.1
  have h_int : ∫ᵉ ω, ENNReal.log (u ω * v ω) ∂Q ≤ 0 := by
    simp only [ENNReal.log_mul_add]
    rw [eintegral_add hu_meas.ennreal_log.aemeasurable hv_meas.ennreal_log.aemeasurable
      (eintegrable_of_eintegral_ne_bot hv_bot) (.inr (ne_top_of_le_ne_top (by simp) hv))
      (.inl (ne_top_of_le_ne_top (by simp) hu))]
    exact add_nonpos hu hv
  have h_meas : Measurable fun ω ↦ (ENNReal.log (u ω * v ω)).toENNReal :=
    (hu_meas.mul hv_meas).ennreal_log.ereal_toENNReal
  rw [eintegral_eq_lintegral_of_nonneg_ae h_nonneg, ← EReal.coe_ennreal_zero,
    EReal.coe_ennreal_le_coe_ennreal_iff, nonpos_iff_eq_zero, lintegral_eq_zero_iff h_meas]
    at h_int
  filter_upwards [h_int, h_pt] with ω h0 hω
  refine hω.2 (le_antisymm ?_ hω.1)
  simpa [EReal.toENNReal_eq_zero_iff, ← ENNReal.log_one, ENNReal.log_le_log_iff] using h0

/-- **Log-optimal e-variables are numeraires** [LRR25, Proposition 2.4]. For a finite measure `Q`
and a null `S` of measures of mass at most one, a `Q`-almost surely positive e-variable `X` with
`∫ᵉ ω in {X ≠ ∞}, log (Y / X) ∂Q ≤ 0` for every e-variable `Y` is a numeraire. Nothing is assumed
on the expected logarithm of `X`. -/
lemma isNumeraire_of_setEIntegral_log_div_nonpos [IsFiniteMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hX : IsEVar X S) (hX0 : ∀ᵐ ω ∂Q, X ω ≠ 0)
    (h : ∀ Y, IsEVar Y S → ∫ᵉ ω in {ω | X ω ≠ ∞}, ENNReal.log (Y ω / X ω) ∂Q ≤ 0) :
    IsNumeraire X S Q := by
  obtain ⟨N, hN⟩ := exists_isNumeraire Q S hS
  exact hN.congr hX <| ae_eq_of_setEIntegral_log_div_nonpos hX hN.isEVar hX0 (hN.ae_ne_zero hS) h
    fun _ hY ↦ hN.setEIntegral_log_div_nonpos hY

/-- **Numeraires are the log-optimal e-variables** [LRR25, Proposition 2.4]. For a finite measure
`Q` and a null `S` of measures of mass at most one, a `Q`-almost surely positive e-variable `X` is
a numeraire exactly when `∫ᵉ ω in {X ≠ ∞}, log (Y / X) ∂Q ≤ 0` for every e-variable `Y`. -/
lemma isNumeraire_iff_setEIntegral_log_div_nonpos [IsFiniteMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hX : IsEVar X S) (hX0 : ∀ᵐ ω ∂Q, X ω ≠ 0) :
    IsNumeraire X S Q ↔
      ∀ Y, IsEVar Y S → ∫ᵉ ω in {ω | X ω ≠ ∞}, ENNReal.log (Y ω / X ω) ∂Q ≤ 0 :=
  ⟨fun hN _ hY ↦ hN.setEIntegral_log_div_nonpos hY,
    isNumeraire_of_setEIntegral_log_div_nonpos hS hX hX0⟩

end ProbabilityTheory
