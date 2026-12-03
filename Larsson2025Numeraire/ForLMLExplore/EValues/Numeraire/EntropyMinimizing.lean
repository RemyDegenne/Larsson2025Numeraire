/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Larsson2025Numeraire.ForLMLExplore.EValues.Numeraire.Duality
public import LMLExplore.EValues.EffectiveSet.Dominated
public import LMLExplore.EValues.KLInf

/-!
# Entropy minimizing sequences and the reverse information projection

# Entropy minimizing sequences and the reverse information projection

Let `S` be a convex null of measures of mass at most one, absolutely continuous with respect to a
σ-finite reference measure `μ`, and `Q` a probability measure. Harremoës, Lardy and Grünwald
define the reverse information projection of `Q` on `S` as the limit of the members `P n` of `S`
whose maximum description gains `sup_{P' ∈ S} ∫ log (p' / p_n) ∂Q` tend to `0`, and Li as the
limit of the members whose relative entropies `H(Q ∣ P n)` tend to `inf_{P ∈ S} H(Q ∣ P)`, the
limits being those of the log-densities in `L¹(Q)`. Larsson, Ramdas and Ruf show that both are
Statlib's `ProbabilityTheory.ripr Q S`, defined through the numeraire [LRR25, Corollaries 4.10
and 4.11].

## Main statements

* `Real.min_abs_log_sq_div_nine_le_log`: `min (|log t|, |log t|²) / 9 ≤ log ((2 + t + t⁻¹) / 4)`
  for `t > 0` [LRR25, (4.5)].
* `MeasureTheory.exists_tendsto_lintegral_abs_sub_of_cauchy`: a sequence of real functions that
  is Cauchy for `∫⁻ |f m - f n| ∂μ` converges for it.
* `MeasureTheory.eintegral_le_liminf_eintegral`: Fatou's lemma for the extended integral of
  functions bounded below.
* `ProbabilityTheory.tendsto_lintegral_abs_log_rnDeriv_sub_log_rnDeriv_ripr`: **sequences of
  vanishing description gain** converge to the reverse information projection
  [LRR25, Corollary 4.10].
* `ProbabilityTheory.eintegral_log_rnDeriv_div_eq_klIntegral_sub`:
  `∫ log (p' / p) ∂Q = H(Q ∣ P) - H(Q ∣ P')`.
* `ProbabilityTheory.tendsto_lintegral_abs_log_rnDeriv_sub_log_rnDeriv_ripr_of_klIntegral`,
  `ProbabilityTheory.rnDeriv_ae_eq_rnDeriv_ripr_of_klIntegral_eq`,
  `ProbabilityTheory.klIntegral_ripr_eq_iInf`: **entropy minimizing sequences** converge to the
  reverse information projection, a minimizer is the reverse information projection, and the
  minimal relative entropy over `S` is that to the reverse information projection
  [LRR25, Corollary 4.11].

## Implementation notes

The proof of Corollary 4.10 follows [LRR25]. With `u = log p_m - log p_n`, the midpoint
inequality (4.5) and the convexity of `S` give `∫ min (|u|, u²) / 9 ∂Q ≤ H m + H n`, so the
log-densities are Cauchy in `L¹(Q)` and converge to some `g`, almost surely along a subsequence.
The measure with density `p* = exp g` on `{q > 0}` and `0` elsewhere is in the effective null,
whose densities are closed under almost everywhere limits (LMLExplore's
`ProbabilityTheory.withDensity_mem_effectiveSet_of_mem_closedSolidConvexHull`, [LRR25, Lemma 4.5]),
and is equivalent to `Q`. Fatou's lemma passes the description gains to the limit:
`∫ log (1 - t + t p / p*) ∂Q ≤ 0` for `t ∈ (0, 1)` and `P ∈ S`, so that `∫⁻ p / p* ∂Q ≤ 1`
(`ProbabilityTheory.lintegral_le_one_of_forall_eintegral_log_nonpos`), and `p*` is the density
of the reverse information projection by [LRR25, Theorem 4.7]
(`ProbabilityTheory.tfae_eq_ripr_of_dominated`).

The relative entropy is Statlib's `ProbabilityTheory.klIntegral`. The description gains need only
be bounded on the members `P'` with `Q ≪ P'`, for which `∫ log (p' / p_n) ∂Q` is the difference of
two relative entropies when `H(Q ∣ P n)` is finite: this gives Corollary 4.11 from Corollary 4.10.

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- The inequality [LRR25, (4.5)] in terms of `u = log t`:
`min (|u|, u²) / 9 ≤ log ((2 + eᵘ + e⁻ᵘ) / 4)`. Here `e^|u| + e^-|u| ≥ 2 + u² / 2`, and
`log (1 + y) ≥ y / (1 + y)` for `|u| ≤ 8`, `log ((2 + eᵘ + e⁻ᵘ) / 4) ≥ |u| - log 4` beyond. -/
lemma Real.min_abs_sq_div_nine_le_log (u : ℝ) :
    min |u| (u ^ 2) / 9 ≤ Real.log ((2 + Real.exp u + Real.exp (-u)) / 4) := by
  set a := |u| with ha
  have ha0 : 0 ≤ a := abs_nonneg u
  have h_sum : Real.exp u + Real.exp (-u) = Real.exp a + Real.exp (-a) := by
    rcases abs_choice u with h | h <;> simp [ha, h, add_comm]
  have hsq : u ^ 2 = a ^ 2 := (sq_abs u).symm
  rw [add_assoc, h_sum, hsq]
  have h_exp_a := Real.quadratic_le_exp_of_nonneg ha0
  have h_exp_na := Real.add_one_le_exp (-a)
  have h_pos : 0 < (2 + (Real.exp a + Real.exp (-a))) / 4 := by positivity
  rcases le_or_gt a 8 with h8 | h8
  · -- `log ((2 + e^a + e^-a) / 4) ≥ log (1 + a² / 8) ≥ a² / (8 + a²)`
    have h1 : 1 + a ^ 2 / 8 ≤ (2 + (Real.exp a + Real.exp (-a))) / 4 := by nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    have h3 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + a ^ 2 / 8 by positivity)
    refine le_trans ?_ (h3.trans h2)
    have h4 : 1 - (1 + a ^ 2 / 8)⁻¹ = a ^ 2 / (8 + a ^ 2) := by field_simp; ring
    rw [h4, div_le_div_iff₀ (by norm_num) (by positivity)]
    rcases le_or_gt a 1 with h1' | h1'
    · rw [min_eq_right (by nlinarith)]
      nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ 1 - a ^ 2 by nlinarith)]
    · rw [min_eq_left (by nlinarith)]
      nlinarith [mul_nonneg (mul_nonneg ha0 (sub_nonneg.mpr h1'.le)) (sub_nonneg.mpr h8)]
  · -- `log ((2 + e^a + e^-a) / 4) ≥ log (e^a / 4) = a - log 4 ≥ a / 9`
    have h1 : Real.exp a / 4 ≤ (2 + (Real.exp a + Real.exp (-a))) / 4 := by
      have := Real.exp_pos (-a)
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (Real.exp_pos a).ne' (by norm_num), Real.log_exp] at h2
    have h4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    refine le_trans ?_ h2
    rw [min_eq_left (by nlinarith)]
    linarith

/-- **The inequality of Harremoës, Lardy and Grünwald** [LRR25, (4.5)]: for `t > 0`,
`min (|log t|, |log t|²) / 9 ≤ log ((2 + t + t⁻¹) / 4)`. -/
lemma Real.min_abs_log_sq_div_nine_le_log {t : ℝ} (ht : 0 < t) :
    min |Real.log t| (|Real.log t| ^ 2) / 9 ≤ Real.log ((2 + t + t⁻¹) / 4) := by
  have := Real.min_abs_sq_div_nine_le_log (Real.log t)
  rw [Real.exp_log ht, Real.exp_neg, Real.exp_log ht] at this
  rwa [sq_abs]

/-- The inequality [LRR25, (4.5)] at `t = a / b`: with `m = (a + b) / 2`,
`min (|log a - log b|, (log a - log b)²) / 9 ≤ log (m / a) + log (m / b)`. -/
lemma Real.min_abs_log_sub_sq_div_nine_le_log_add_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    min |Real.log a - Real.log b| ((Real.log a - Real.log b) ^ 2) / 9 ≤
      Real.log ((a + b) / 2 / a) + Real.log ((a + b) / 2 / b) := by
  have h := Real.min_abs_log_sq_div_nine_le_log (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne', sq_abs] at h
  refine h.trans_eq ?_
  rw [← Real.log_mul (by positivity) (by positivity)]
  congr 1
  field_simp
  ring


/-- For `0 < η ≤ 1`, `|u| ≤ η + min (|u|, u²) / η`. -/
lemma Real.abs_le_add_min_abs_sq_div {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (u : ℝ) :
    |u| ≤ η + 9 / η * (min |u| (u ^ 2) / 9) := by
  rw [show 9 / η * (min |u| (u ^ 2) / 9) = min |u| (u ^ 2) / η by field_simp]
  rcases le_or_gt |u| η with h | h
  · have : 0 ≤ min |u| (u ^ 2) / η := by positivity
    linarith
  have h_sq : u ^ 2 = |u| * |u| := by rw [← sq, sq_abs]
  rcases le_or_gt |u| 1 with h1 | h1
  · rw [min_eq_right (by nlinarith [abs_nonneg u])]
    have : |u| ≤ u ^ 2 / η := by
      rw [le_div_iff₀ hη, h_sq]
      exact mul_le_mul_of_nonneg_left h.le (abs_nonneg u)
    linarith
  · rw [min_eq_left (by nlinarith [abs_nonneg u])]
    have := le_div_self (abs_nonneg u) hη hη1
    linarith

namespace ENNReal

/-- The ratio of the midpoint of `a` and `b` to `a`, for finite `a ≠ 0` and `b`, as a real
number. -/
lemma midpoint_div_eq_ofReal {a b : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ∞) (hb : b ≠ ∞) :
    (2⁻¹ * a + 2⁻¹ * b) / a = ENNReal.ofReal ((a.toReal + b.toReal) / 2 / a.toReal) := by
  rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos ha0 ha), ENNReal.ofReal_toReal ha,
    ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_add ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb,
    ENNReal.ofReal_ofNat,
    ← mul_add, ENNReal.div_eq_inv_mul (a := a + b), mul_comm]

/-- The inequality [LRR25, (4.5)] for positive finite `a` and `b` in `ℝ≥0∞`, with
`m = (a + b) / 2`: `min (|log a - log b|, (log a - log b)²) / 9 ≤ log (m / a) + log (m / b)`. -/
lemma ofReal_min_abs_log_sub_sq_div_nine_le {a b : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ∞) (hb0 : b ≠ 0)
    (hb : b ≠ ∞) :
    (ENNReal.ofReal (min |Real.log a.toReal - Real.log b.toReal|
      ((Real.log a.toReal - Real.log b.toReal) ^ 2) / 9) : EReal) ≤
      ENNReal.log ((2⁻¹ * a + 2⁻¹ * b) / a) + ENNReal.log ((2⁻¹ * a + 2⁻¹ * b) / b) := by
  have ha' := ENNReal.toReal_pos ha0 ha
  have hb' := ENNReal.toReal_pos hb0 hb
  rw [midpoint_div_eq_ofReal ha0 ha hb, add_comm (2⁻¹ * a), midpoint_div_eq_ofReal hb0 hb ha,
    ENNReal.log_ofReal_of_pos (by positivity), ENNReal.log_ofReal_of_pos (by positivity),
    EReal.coe_ennreal_ofReal, max_eq_left (by positivity), add_comm b.toReal]
  exact_mod_cast Real.min_abs_log_sub_sq_div_nine_le_log_add_log ha' hb'

/-- For positive finite `a` and `b`, `log (a / b) = log a - log b`, as a real number. -/
lemma log_div_eq_coe {a b : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ∞) (hb0 : b ≠ 0) (hb : b ≠ ∞) :
    ENNReal.log (a / b) = ((Real.log a.toReal - Real.log b.toReal : ℝ) : EReal) := by
  rw [← Real.log_div (ENNReal.toReal_pos ha0 ha).ne' (ENNReal.toReal_pos hb0 hb).ne',
    ← ENNReal.log_ofReal_of_pos (div_pos (ENNReal.toReal_pos ha0 ha) (ENNReal.toReal_pos hb0 hb)),
    ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hb0 hb), ENNReal.ofReal_toReal ha,
    ENNReal.ofReal_toReal hb]

end ENNReal

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Completeness for the `L¹` distance**: a sequence of real functions that is Cauchy for
`∫⁻ |f m - f n| ∂μ` converges for it to a strongly measurable function. The functions need not be
integrable, only their differences: the differences `f n - f N₀` are Cauchy in `L¹(μ)`, which is
complete. -/
lemma exists_tendsto_lintegral_abs_sub_of_cauchy {f : ℕ → Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∫⁻ ω, ENNReal.ofReal |f m ω - f n ω| ∂μ < ε) :
    ∃ g : Ω → ℝ, StronglyMeasurable g ∧
      Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal |f n ω - g ω| ∂μ) atTop (𝓝 0) := by
  obtain ⟨N₀, hN₀⟩ := h 1 one_pos
  -- the differences `f (n + N₀) - f N₀` are integrable, and Cauchy in `L¹(μ)`
  set F : ℕ → Ω → ℝ := fun n ↦ f (n + N₀) - f N₀ with hF_def
  have hF_mem (n : ℕ) : MemLp (F n) 1 μ := by
    rw [memLp_one_iff_integrable]
    refine ⟨(hf _).sub (hf _), ?_⟩
    simp only [HasFiniteIntegral, hF_def, Pi.sub_apply, Real.eNorm_eq_ofReal_abs]
    exact (hN₀ (n + N₀) (by omega) N₀ le_rfl).trans ENNReal.one_lt_top
  set G : ℕ → Lp ℝ 1 μ := fun n ↦ (hF_mem n).toLp (F n) with hG_def
  have h_edist (m n : ℕ) :
      edist (G m) (G n) = ∫⁻ ω, ENNReal.ofReal |f (m + N₀) ω - f (n + N₀) ω| ∂μ := by
    rw [hG_def, Lp.edist_toLp_toLp,
      eLpNorm_one_eq_lintegral_eNorm
        ((hF_mem m).aestronglyMeasurable.sub (hF_mem n).aestronglyMeasurable)]
    refine lintegral_congr fun ω ↦ ?_
    simp [hF_def, Real.eNorm_eq_ofReal_abs]
  have hG : CauchySeq G := by
    rw [EMetric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [h_edist]
    exact hN _ (by omega) _ (by omega)
  obtain ⟨G', hG'⟩ := cauchySeq_tendsto_of_complete hG
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hG'
  have hG'_meas := Lp.aestronglyMeasurable G'
  refine ⟨hG'_meas.mk _ + (hf N₀).mk _,
    hG'_meas.stronglyMeasurable_mk.add (hf N₀).stronglyMeasurable_mk, ?_⟩
  rw [← tendsto_add_atTop_iff_nat N₀]
  refine hG'.congr fun n ↦ ?_
  rw [eLpNorm_one_eq_lintegral_eNorm ((Lp.aestronglyMeasurable _).sub hG'_meas)]
  refine lintegral_congr_ae ?_
  filter_upwards [(hF_mem n).coeFn_toLp, hG'_meas.ae_eq_mk, (hf N₀).ae_eq_mk] with ω h1 h2 h3
  simp only [hG_def, Pi.sub_apply, Pi.add_apply, Real.eNorm_eq_ofReal_abs] at h1 ⊢
  rw [h1, ← h2, ← h3, hF_def]
  congr 2
  simp only [Pi.sub_apply]
  ring

/-- A sequence of real functions converging to `g` for `∫⁻ |f n - g| ∂μ` has a subsequence
converging to `g` almost everywhere. -/
lemma exists_seq_tendsto_ae_of_tendsto_lintegral_abs_sub {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : AEStronglyMeasurable g μ)
    (h : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal |f n ω - g ω| ∂μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂μ, Tendsto (fun k ↦ f (ns k) ω) atTop (𝓝 (g ω)) := by
  refine (tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_).exists_seq_tendsto_ae
  refine h.congr fun n ↦ ?_
  rw [eLpNorm_one_eq_lintegral_eNorm ((hf n).sub hg)]
  simp [Real.eNorm_eq_ofReal_abs]

/-- **Fatou's lemma for the extended integral**, for functions bounded below by a constant under
a finite measure. -/
lemma eintegral_le_liminf_eintegral [IsFiniteMeasure μ] {f : ℕ → Ω → EReal} {g : Ω → EReal}
    (hf : ∀ n, Measurable (f n)) {c : ℝ} (hc : ∀ n, ∀ᵐ ω ∂μ, (c : EReal) ≤ f n ω)
    (hfg : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) :
    ∫ᵉ ω, g ω ∂μ ≤ liminf (fun n ↦ ∫ᵉ ω, f n ω ∂μ) atTop := by
  have hg : ∀ᵐ ω ∂μ, (c : EReal) ≤ g ω := by
    filter_upwards [hfg, ae_all_iff.2 hc] with ω hω hcω
    exact ge_of_tendsto' hω hcω
  have h_bound (n : ℕ) : EReal.toENNReal ∘ (fun ω ↦ -f n ω) ≤ᵐ[μ] fun _ ↦ ENNReal.ofReal (-c) := by
    filter_upwards [hc n] with ω hω
    rw [Function.comp_apply, ← EReal.real_coe_toENNReal, EReal.coe_neg]
    exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr hω)
  have h_fatou := limsup_eintegral_le (f := fun n ω ↦ -f n ω) (fun n ↦ (hf n).neg) h_bound
    (by simp [ENNReal.mul_eq_top]) (Or.inl ?_)
  · have h_neg (n : ℕ) : ∫ᵉ ω, -f n ω ∂μ = -∫ᵉ ω, f n ω ∂μ :=
      eintegral_neg (eintegrable_of_eintegral_ne_bot (eintegral_ne_bot_of_ae_ge (hc n)))
    have h_lim : ∫ᵉ ω, limsup (fun n ↦ -f n ω) atTop ∂μ = -∫ᵉ ω, g ω ∂μ := by
      rw [← eintegral_neg (eintegrable_of_eintegral_ne_bot (eintegral_ne_bot_of_ae_ge hg))]
      refine eintegral_congr_ae ?_
      filter_upwards [hfg] with ω hω using (continuous_neg.tendsto _ |>.comp hω).limsup_eq
    simp_rw [h_neg, h_lim] at h_fatou
    rw [show (fun n ↦ -∫ᵉ ω, f n ω ∂μ) = -fun n ↦ ∫ᵉ ω, f n ω ∂μ from rfl,
      EReal.limsup_neg, EReal.neg_le_neg_iff] at h_fatou
    exact h_fatou
  · refine ne_top_of_le_ne_top (b := (∫⁻ _, ENNReal.ofReal (-c) ∂μ : EReal))
      (EReal.coe_ennreal_eq_top_iff.not.mpr (by
        rw [lintegral_const]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))) ?_
    refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
    exact_mod_cast lintegral_mono_ae (h_bound n)

end MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Set (Measure Ω)} {Q μ : Measure Ω}

/-- The density of a combination `a • ν₁ + b • ν₂` of finite measures with finite weights. -/
lemma rnDeriv_smul_add_smul [SigmaFinite μ] {ν₁ ν₂ : Measure Ω} [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    (a • ν₁ + b • ν₂).rnDeriv μ =ᵐ[μ] fun ω ↦ a * ν₁.rnDeriv μ ω + b * ν₂.rnDeriv μ ω := by
  have : IsFiniteMeasure (a • ν₁) := ⟨by simp [ENNReal.mul_lt_top_iff, ha.lt_top]⟩
  have : IsFiniteMeasure (b • ν₂) := ⟨by simp [ENNReal.mul_lt_top_iff, hb.lt_top]⟩
  filter_upwards [Measure.rnDeriv_add' (a • ν₁) (b • ν₂) μ,
    Measure.rnDeriv_smul_left_of_ne_top' ν₁ μ ha, Measure.rnDeriv_smul_left_of_ne_top' ν₂ μ hb]
    with ω h h₁ h₂
  rw [h, Pi.add_apply, h₁, h₂]
  rfl

/-- If `f` vanishes almost everywhere where `g` does, then `μ.withDensity f ≪ μ.withDensity g`. -/
lemma withDensity_absolutelyContinuous_withDensity {f g : Ω → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (h : ∀ᵐ ω ∂μ, g ω = 0 → f ω = 0) :
    μ.withDensity f ≪ μ.withDensity g := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hgs ↦ ?_
  rw [withDensity_apply _ hs, setLIntegral_eq_zero_iff hs hg] at hgs
  rw [withDensity_apply _ hs, setLIntegral_eq_zero_iff hs hf]
  filter_upwards [hgs, h] with ω hω h' hs' using h' (hω hs')

/-- **The midpoint inequality** [LRR25, proof of Corollary 4.10]. For functions `a`, `b` positive
and finite almost surely under a probability measure `Q`, with midpoint `m = (a + b) / 2` and
`u = log a - log b`, `∫ min (|u|, u²) / 9 ∂Q ≤ ∫ log (m / a) ∂Q + ∫ log (m / b) ∂Q`. -/
lemma lintegral_min_abs_log_sub_sq_div_nine_le [IsProbabilityMeasure Q] {a b : Ω → ℝ≥0∞}
    (ha : AEMeasurable a Q) (hb : AEMeasurable b Q) (ha0 : ∀ᵐ ω ∂Q, a ω ≠ 0)
    (ha_top : ∀ᵐ ω ∂Q, a ω ≠ ∞) (hb0 : ∀ᵐ ω ∂Q, b ω ≠ 0) (hb_top : ∀ᵐ ω ∂Q, b ω ≠ ∞) :
    (∫⁻ ω, ENNReal.ofReal (min |Real.log (a ω).toReal - Real.log (b ω).toReal|
      ((Real.log (a ω).toReal - Real.log (b ω).toReal) ^ 2) / 9) ∂Q : EReal) ≤
      ∫ᵉ ω, ENNReal.log ((2⁻¹ * a ω + 2⁻¹ * b ω) / a ω) ∂Q +
        ∫ᵉ ω, ENNReal.log ((2⁻¹ * a ω + 2⁻¹ * b ω) / b ω) ∂Q := by
  -- both logarithms are at least `log 2⁻¹`
  have h_ge {x y : ℝ≥0∞} (hx0 : x ≠ 0) (hx : x ≠ ∞) :
      ((Real.log 2⁻¹ : ℝ) : EReal) ≤ ENNReal.log ((2⁻¹ * x + 2⁻¹ * y) / x) := by
    rw [← ENNReal.log_ofReal_of_pos (by norm_num), ENNReal.log_le_log_iff,
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    calc (2 : ℝ≥0∞)⁻¹ = 2⁻¹ * x / x := by rw [mul_div_assoc, ENNReal.div_self hx0 hx, mul_one]
    _ ≤ (2⁻¹ * x + 2⁻¹ * y) / x := by gcongr; exact le_self_add
  have hA : ∀ᵐ ω ∂Q, ((Real.log 2⁻¹ : ℝ) : EReal) ≤
      ENNReal.log ((2⁻¹ * a ω + 2⁻¹ * b ω) / a ω) := by
    filter_upwards [ha0, ha_top] with ω h0 htop using h_ge h0 htop
  have hB : ∀ᵐ ω ∂Q, ((Real.log 2⁻¹ : ℝ) : EReal) ≤
      ENNReal.log ((2⁻¹ * a ω + 2⁻¹ * b ω) / b ω) := by
    filter_upwards [hb0, hb_top] with ω h0 htop
    rw [add_comm]
    exact h_ge h0 htop
  have hB_ne := eintegral_ne_bot_of_ae_ge hB
  rw [← eintegral_add (by fun_prop) (by fun_prop) (eintegrable_of_eintegral_ne_bot hB_ne)
    (Or.inl (eintegral_ne_bot_of_ae_ge hA)) (Or.inr hB_ne), ← eintegral_coe_ennreal]
  refine eintegral_mono_ae ?_
  filter_upwards [ha0, ha_top, hb0, hb_top] with ω ha0 ha_top hb0 hb_top
  exact ENNReal.ofReal_min_abs_log_sub_sq_div_nine_le ha0 ha_top hb0 hb_top

/-- **Sequences of vanishing description gain converge to the reverse information projection**
[LRR25, Corollary 4.10]. Let `S` be a convex null of measures of mass at most one, absolutely
continuous with respect to a σ-finite measure `μ`, and `Q` a probability measure. Let `P n ∈ S`
with `Q ≪ P n`, and `H n → 0` bound their description gains: `∫ log (p' / p_n) ∂Q ≤ H n` for every
`P' ∈ S` with `Q ≪ P'`, with `p'` and `p_n` the densities with respect to `μ`. Then
`log p_n → log p*` in `L¹(Q)`, with `p*` the density of the reverse information projection. -/
lemma tendsto_lintegral_abs_log_rnDeriv_sub_log_rnDeriv_ripr [IsProbabilityMeasure Q]
    [SigmaFinite μ] (hS : ∀ P ∈ S, P univ ≤ 1) (hSμ : ∀ P ∈ S, P ≪ μ) (hconv : Convex ℝ≥0∞ S)
    {P : ℕ → Measure Ω} (hP : ∀ n, P n ∈ S) (hQP : ∀ n, Q ≪ P n) {H : ℕ → EReal}
    (hH : ∀ n, ∀ P' ∈ S, Q ≪ P' →
      ∫ᵉ ω, ENNReal.log (P'.rnDeriv μ ω / (P n).rnDeriv μ ω) ∂Q ≤ H n)
    (hH0 : Tendsto H atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal |Real.log ((P n).rnDeriv μ ω).toReal -
      Real.log ((ripr Q S).rnDeriv μ ω).toReal| ∂Q) atTop (𝓝 0) := by
  have hS_fin (P' : Measure Ω) (hP' : P' ∈ S) : IsFiniteMeasure P' :=
    ⟨(hS P' hP').trans_lt ENNReal.one_lt_top⟩
  have := fun n ↦ hS_fin _ (hP n)
  have hQμ : Q ≪ μ := (hQP 0).trans (hSμ _ (hP 0))
  set p : ℕ → Ω → ℝ≥0∞ := fun n ↦ (P n).rnDeriv μ with hp_def
  have hp_pos (n : ℕ) : ∀ᵐ ω ∂Q, p n ω ≠ 0 := by
    filter_upwards [(hQP n).ae_le (Measure.rnDeriv_pos (hSμ _ (hP n)))] with ω hω using hω.ne'
  have hp_top (n : ℕ) : ∀ᵐ ω ∂Q, p n ω ≠ ∞ := hQμ.ae_le (Measure.rnDeriv_ne_top _ _)
  set L : ℕ → Ω → ℝ := fun n ω ↦ Real.log (p n ω).toReal with hL_def
  -- Step 1: the midpoint inequality, `∫ min (|u|, u²) / 9 ∂Q ≤ H m + H n` for `u = L m - L n`.
  have h_mid (m n : ℕ) : (∫⁻ ω, ENNReal.ofReal (min |L m ω - L n ω| ((L m ω - L n ω) ^ 2) / 9)
      ∂Q : EReal) ≤ H m + H n := by
    have hM : (2⁻¹ : ℝ≥0∞) • P m + (2⁻¹ : ℝ≥0∞) • P n ∈ S :=
      hconv (hP m) (hP n) zero_le zero_le ENNReal.inv_two_add_inv_two
    have hM_dens : ((2⁻¹ : ℝ≥0∞) • P m + (2⁻¹ : ℝ≥0∞) • P n).rnDeriv μ =ᵐ[Q]
        fun ω ↦ 2⁻¹ * p m ω + 2⁻¹ * p n ω :=
      hQμ.ae_eq (rnDeriv_smul_add_smul (ENNReal.inv_ne_top.mpr two_ne_zero)
        (ENNReal.inv_ne_top.mpr two_ne_zero))
    have hQM : Q ≪ (2⁻¹ : ℝ≥0∞) • P m + (2⁻¹ : ℝ≥0∞) • P n :=
      ((hQP m).trans (Measure.absolutelyContinuous_smul (by simp))).add_right _
    have h1 := hH m _ hM hQM
    have h2 := hH n _ hM hQM
    rw [eintegral_congr_ae (hM_dens.mono fun ω hω ↦ by rw [hω])] at h1 h2
    exact (lintegral_min_abs_log_sub_sq_div_nine_le (by fun_prop) (by fun_prop) (hp_pos m)
      (hp_top m) (hp_pos n) (hp_top n)).trans (add_le_add h1 h2)
  -- Step 2: the log-densities are Cauchy in `L¹(Q)`.
  have h_cauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      ∫⁻ ω, ENNReal.ofReal |L m ω - L n ω| ∂Q < ε := by
    intro ε hε
    obtain ⟨r, -, hr0, hr⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    have hr0 : 0 < r := ENNReal.ofReal_pos.mp hr0
    set η : ℝ := min 1 (r / 2) with hη_def
    have hη0 : 0 < η := lt_min one_pos (half_pos hr0)
    have hη1 : η ≤ 1 := min_le_left _ _
    have hηr : 2 * η ≤ r := by linarith [min_le_right 1 (r / 2)]
    set δ : ℝ := η ^ 2 / 18 with hδ_def
    have hδ : 0 < δ := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hH0.eventually (gt_mem_nhds (show (0 : EReal) < δ from mod_cast hδ)))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hΦ : ∫⁻ ω, ENNReal.ofReal (min |L m ω - L n ω| ((L m ω - L n ω) ^ 2) / 9) ∂Q ≤
        ENNReal.ofReal (2 * δ) := by
      have h := (h_mid m n).trans (add_le_add (hN m hm).le (hN n hn).le)
      rw [← EReal.coe_add, ← two_mul, ← max_eq_left (by positivity : (0 : ℝ) ≤ 2 * δ),
        ← EReal.coe_ennreal_ofReal, EReal.coe_ennreal_le_coe_ennreal_iff] at h
      exact h
    calc ∫⁻ ω, ENNReal.ofReal |L m ω - L n ω| ∂Q
    _ ≤ ∫⁻ ω, (ENNReal.ofReal η + ENNReal.ofReal (9 / η) *
          ENNReal.ofReal (min |L m ω - L n ω| ((L m ω - L n ω) ^ 2) / 9)) ∂Q :=
      lintegral_mono fun ω ↦ by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hη0.le (by positivity)]
        exact ENNReal.ofReal_le_ofReal (Real.abs_le_add_min_abs_sq_div hη0 hη1 _)
    _ = ENNReal.ofReal η + ENNReal.ofReal (9 / η) *
          ∫⁻ ω, ENNReal.ofReal (min |L m ω - L n ω| ((L m ω - L n ω) ^ 2) / 9) ∂Q := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal η + ENNReal.ofReal (9 / η) * ENNReal.ofReal (2 * δ) := by gcongr
    _ = ENNReal.ofReal (2 * η) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hη0.le (by positivity),
        hδ_def]
      congr 1
      field_simp
      ring
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hηr
    _ < ε := hr
  -- Step 3: the limit `g` of the log-densities, along a subsequence almost surely.
  obtain ⟨g, hg_meas, hg⟩ := exists_tendsto_lintegral_abs_sub_of_cauchy
    (fun n ↦ (by fun_prop : Measurable (L n)).aestronglyMeasurable) h_cauchy
  obtain ⟨ns, hns_mono, hns⟩ := exists_seq_tendsto_ae_of_tendsto_lintegral_abs_sub
    (fun n ↦ (by fun_prop : Measurable (L n)).aestronglyMeasurable) hg_meas.aestronglyMeasurable hg
  -- Step 4: the candidate `p* = exp g` on `{q ≠ 0}`, with `p (ns k) → p*` almost surely.
  set q : Ω → ℝ≥0∞ := Q.rnDeriv μ with hq_def
  have hq_meas : Measurable q := Measure.measurable_rnDeriv _ _
  have hq_set : MeasurableSet {ω | q ω ≠ 0} := (measurableSet_singleton 0).compl.preimage hq_meas
  set pstar : Ω → ℝ≥0∞ :=
    {ω | q ω ≠ 0}.indicator fun ω ↦ ENNReal.ofReal (Real.exp (g ω)) with hpstar_def
  have hpstar_meas : Measurable pstar := by
    refine Measurable.indicator ?_ hq_set
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hg_meas.measurable)
  have h_lim_Q : ∀ᵐ ω ∂Q,
      Tendsto (fun k ↦ p (ns k) ω) atTop (𝓝 (ENNReal.ofReal (Real.exp (g ω)))) := by
    filter_upwards [hns, ae_all_iff.2 hp_pos, ae_all_iff.2 hp_top] with ω hω h0 htop
    refine (ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp hω)).congr fun k ↦ ?_
    simp only [Function.comp_apply, hL_def]
    rw [Real.exp_log (ENNReal.toReal_pos (h0 _) (htop _)), ENNReal.ofReal_toReal (htop _)]
  have hQ_eq : μ.withDensity q = Q := Measure.withDensity_rnDeriv_eq Q μ hQμ
  have h_lim_μ : ∀ᵐ ω ∂μ,
      Tendsto (fun k ↦ {ω | q ω ≠ 0}.indicator (p (ns k)) ω) atTop (𝓝 (pstar ω)) := by
    have h := h_lim_Q
    rw [← hQ_eq, ae_withDensity_iff hq_meas] at h
    filter_upwards [h] with ω hω
    by_cases hq : q ω = 0
    · simp [hpstar_def, hq]
    · simpa [hpstar_def, hq] using hω hq
  -- Step 5: `P* = μ.withDensity p*` is in the effective null, whose densities are closed.
  set D : Set (Ω → ℝ≥0∞) := (fun P' ↦ P'.rnDeriv μ) '' S with hD_def
  have hD : ∀ f ∈ D, Measurable f := by
    rintro _ ⟨P', -, rfl⟩
    exact Measure.measurable_rnDeriv _ _
  have hS_eq : (fun f ↦ μ.withDensity f) '' D = S := by
    rw [hD_def, image_image]
    refine (image_congr fun P' hP' ↦ ?_).trans (image_id S)
    have := hS_fin P' hP'
    exact Measure.withDensity_rnDeriv_eq P' μ (hSμ P' hP')
  have hpstar_mem : pstar ∈ closedSolidConvexHull μ D := by
    refine isAESeqClosed_closedSolidConvexHull.mem (fun k ↦ ?_) hpstar_meas
      (ae_of_all _ fun ω ↦ ?_) h_lim_μ
    · exact isAESolid_closedSolidConvexHull.mem
        (subset_closedSolidConvexHull ⟨P (ns k), hP _, rfl⟩)
        ((Measure.measurable_rnDeriv _ _).indicator hq_set)
        (ae_of_all _ fun ω ↦ indicator_le_self _ _ ω)
    · by_cases hq : q ω = 0 <;> simp [hpstar_def, hq]
  set Pstar : Measure Ω := μ.withDensity pstar with hPstar_def
  have hPstar : Pstar ∈ effectiveSet S :=
    hS_eq ▸ withDensity_mem_effectiveSet_of_mem_closedSolidConvexHull hD hpstar_mem
  -- Step 6: `P*` is equivalent to `Q`.
  have h_zero (ω : Ω) : pstar ω = 0 ↔ q ω = 0 := by
    by_cases hq : q ω = 0 <;> simp [hpstar_def, hq, Real.exp_pos]
  have hPQ : Pstar ≪ Q := by
    rw [← hQ_eq]
    exact withDensity_absolutelyContinuous_withDensity hpstar_meas hq_meas
      (ae_of_all _ fun ω ↦ (h_zero ω).2)
  have hQP' : Q ≪ Pstar := by
    rw [← hQ_eq]
    exact withDensity_absolutelyContinuous_withDensity hq_meas hpstar_meas
      (ae_of_all _ fun ω ↦ (h_zero ω).1)
  -- Step 7: `∫⁻ p / r ∂Q ≤ 1` for `P ∈ S`, with `r = dP*/dμ`: the logarithmic condition along
  -- segments passes to the limit by Fatou's lemma.
  have hr : Pstar.rnDeriv μ =ᵐ[Q] pstar := hQμ.ae_eq (Measure.rnDeriv_withDensity μ hpstar_meas)
  have hq_pos : ∀ᵐ ω ∂Q, q ω ≠ 0 := by
    filter_upwards [Measure.rnDeriv_pos hQμ] with ω hω using hω.ne'
  have h_cond : ∀ P' ∈ S, ∫⁻ ω, P'.rnDeriv μ ω / Pstar.rnDeriv μ ω ∂Q ≤ 1 := by
    intro P' hP'
    have := hS_fin P' hP'
    refine lintegral_le_one_of_forall_eintegral_log_nonpos (by fun_prop) fun t ht ↦ ?_
    have ht_top : t ≠ ∞ := ht.2.ne_top
    have h1t : 1 - t ≠ 0 := (tsub_pos_of_lt ht.2).ne'
    have h1t_top : 1 - t ≠ ∞ := ENNReal.sub_ne_top ENNReal.one_ne_top
    set F : ℕ → Ω → EReal := fun k ω ↦
      ENNReal.log (1 - t + t * (P'.rnDeriv μ ω / p (ns k) ω)) with hF_def
    -- each term is bounded by the description gain of `P (ns k)`
    have hF_le (k : ℕ) : ∫ᵉ ω, F k ω ∂Q ≤ H (ns k) := by
      have hM : (1 - t) • P (ns k) + t • P' ∈ S :=
        hconv (hP _) hP' zero_le zero_le (tsub_add_cancel_of_le ht.2.le)
      have hQM : Q ≪ (1 - t) • P (ns k) + t • P' :=
        ((hQP _).trans (Measure.absolutelyContinuous_smul h1t)).add_right _
      refine le_trans (le_of_eq (eintegral_congr_ae ?_)) (hH (ns k) _ hM hQM)
      filter_upwards [hQμ.ae_eq (rnDeriv_smul_add_smul (μ := μ) (ν₁ := P (ns k)) (ν₂ := P')
        h1t_top ht_top), hp_pos (ns k), hp_top (ns k)] with ω hω h0 htop
      rw [hF_def, hω, ENNReal.add_div, mul_div_assoc, ENNReal.div_self h0 htop, mul_one,
        mul_div_assoc]
    -- the terms are bounded below by `log (1 - t)`
    have hc (k : ℕ) : ∀ᵐ ω ∂Q, ((Real.log (1 - t).toReal : ℝ) : EReal) ≤ F k ω := by
      refine ae_of_all _ fun ω ↦ ?_
      rw [← ENNReal.log_ofReal_of_pos (ENNReal.toReal_pos h1t h1t_top),
        ENNReal.ofReal_toReal h1t_top]
      exact ENNReal.log_le_log le_self_add
    -- and converge almost surely
    have h_tendsto : ∀ᵐ ω ∂Q, Tendsto (fun k ↦ F k ω) atTop
        (𝓝 (ENNReal.log (1 - t + t * (P'.rnDeriv μ ω / Pstar.rnDeriv μ ω)))) := by
      filter_upwards [h_lim_Q, hr, hq_pos,
        hQμ.ae_le (Measure.rnDeriv_ne_top P' μ)] with ω hω hrω hqω hp'
      have h_eq : Pstar.rnDeriv μ ω = ENNReal.ofReal (Real.exp (g ω)) := by
        simp [hrω, hpstar_def, hqω]
      rw [h_eq]
      refine (ENNReal.continuous_log.tendsto _).comp ?_
      refine tendsto_const_nhds.add (ENNReal.Tendsto.const_mul ?_ (Or.inr ht_top))
      exact ENNReal.Tendsto.div tendsto_const_nhds
        (Or.inr (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') hω (Or.inl ENNReal.ofReal_ne_top)
    calc ∫ᵉ ω, ENNReal.log (1 - t + t * (P'.rnDeriv μ ω / Pstar.rnDeriv μ ω)) ∂Q
    _ ≤ liminf (fun k ↦ ∫ᵉ ω, F k ω ∂Q) atTop :=
      eintegral_le_liminf_eintegral (fun k ↦ by fun_prop) hc h_tendsto
    _ ≤ liminf (fun k ↦ H (ns k)) atTop := liminf_le_liminf (Eventually.of_forall hF_le)
    _ = 0 := (hH0.comp hns_mono.tendsto_atTop).liminf_eq
  -- Step 8: `P*` is the reverse information projection, by `tfae_eq_ripr_of_dominated`.
  have h_eq : Pstar = ripr Q S :=
    ((tfae_eq_ripr_of_dominated hS hSμ hPstar hPQ hQP').out 1 2).mpr h_cond
  -- Step 9: its log-density is `g`, `Q`-almost surely.
  rw [← h_eq]
  refine hg.congr fun n ↦ lintegral_congr_ae ?_
  filter_upwards [hr, hq_pos] with ω hrω hqω
  simp [hrω, hpstar_def, hqω, hL_def, hp_def, ENNReal.toReal_ofReal (Real.exp_pos _).le]

section KLIntegral

variable {P P' : Measure Ω}

/-- The relative entropy as the expected logarithm of the ratio of densities. -/
lemma klIntegral_eq_eintegral_log_rnDeriv_div [IsFiniteMeasure Q] [IsFiniteMeasure P]
    [SigmaFinite μ] (hQμ : Q ≪ μ) (hPμ : P ≪ μ) (hQP : Q ≪ P) :
    klIntegral Q P = ∫ᵉ ω, ENNReal.log (Q.rnDeriv μ ω / P.rnDeriv μ ω) ∂Q := by
  rw [klIntegral_eq_eintegral_llr hQP]
  refine eintegral_congr_ae ?_
  filter_upwards [hQP.ae_le (Measure.rnDeriv_eq_div hQμ hPμ), Measure.rnDeriv_pos hQP,
    hQP.ae_le (Measure.rnDeriv_ne_top Q P)] with ω hω h0 htop
  rw [llr, ← hω]
  simp [ENNReal.log, h0.ne', htop]

/-- `∫ log (p' / p) ∂Q = H(Q ∣ P) - H(Q ∣ P')` for densities with respect to `μ`, when `Q` is
absolutely continuous with respect to `P` and `P'` and `H(Q ∣ P)` is finite. -/
lemma eintegral_log_rnDeriv_div_eq_klIntegral_sub [IsFiniteMeasure Q] [IsFiniteMeasure P]
    [IsFiniteMeasure P'] [SigmaFinite μ] (hPμ : P ≪ μ) (hP'μ : P' ≪ μ) (hQP : Q ≪ P)
    (hQP' : Q ≪ P') (hKL : klIntegral Q P ≠ ⊤) :
    ∫ᵉ ω, ENNReal.log (P'.rnDeriv μ ω / P.rnDeriv μ ω) ∂Q = klIntegral Q P - klIntegral Q P' := by
  have hQμ : Q ≪ μ := hQP.trans hPμ
  rw [klIntegral_eq_eintegral_log_rnDeriv_div hQμ hPμ hQP,
    klIntegral_eq_eintegral_log_rnDeriv_div hQμ hP'μ hQP', ← eintegral_sub (by fun_prop)
      (by fun_prop) (eintegrable_of_eintegral_ne_bot ?_) (Or.inl ?_) (Or.inl ?_)]
  · refine eintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_pos hQμ, hQμ.ae_le (Measure.rnDeriv_ne_top Q μ),
      hQP.ae_le (Measure.rnDeriv_pos hPμ), hQμ.ae_le (Measure.rnDeriv_ne_top P μ),
      hQP'.ae_le (Measure.rnDeriv_pos hP'μ), hQμ.ae_le (Measure.rnDeriv_ne_top P' μ)]
      with ω hq0 hq hp0 hp hp'0 hp'
    rw [ENNReal.log_div_eq_coe hp'0.ne' hp' hp0.ne' hp,
      ENNReal.log_div_eq_coe hq0.ne' hq hp0.ne' hp,
      ENNReal.log_div_eq_coe hq0.ne' hq hp'0.ne' hp', ← EReal.coe_sub]
    congr 1
    ring
  · rw [← klIntegral_eq_eintegral_log_rnDeriv_div hQμ hP'μ hQP']
    exact klIntegral_ne_bot _ _
  · rwa [← klIntegral_eq_eintegral_log_rnDeriv_div hQμ hPμ hQP]
  · rw [← klIntegral_eq_eintegral_log_rnDeriv_div hQμ hPμ hQP]
    exact klIntegral_ne_bot _ _

end KLIntegral

/-- **Entropy minimizing sequences** [LRR25, Corollary 4.11]. Let `S` be a convex null of measures
of mass at most one, absolutely continuous with respect to a σ-finite measure `μ`, with
`inf_{P ∈ S} H(Q ∣ P) < ∞` for the probability measure `Q`. If `P n ∈ S` have
`H(Q ∣ P n) → inf_{P ∈ S} H(Q ∣ P)`, then `log p_n → log p*` in `L¹(Q)`, with `p_n` and `p*` the
densities of `P n` and of the reverse information projection with respect to `μ`: the
description gains are at most `H(Q ∣ P n) - inf_{P ∈ S} H(Q ∣ P)`. -/
lemma tendsto_lintegral_abs_log_rnDeriv_sub_log_rnDeriv_ripr_of_klIntegral
    [IsProbabilityMeasure Q] [SigmaFinite μ] (hS : ∀ P ∈ S, P univ ≤ 1)
    (hSμ : ∀ P ∈ S, P ≪ μ) (hconv : Convex ℝ≥0∞ S) (hfin : ⨅ P ∈ S, klIntegral Q P ≠ ⊤)
    {P : ℕ → Measure Ω} (hP : ∀ n, P n ∈ S)
    (hmin : Tendsto (fun n ↦ klIntegral Q (P n)) atTop (𝓝 (⨅ P' ∈ S, klIntegral Q P'))) :
    Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal |Real.log ((P n).rnDeriv μ ω).toReal -
      Real.log ((ripr Q S).rnDeriv μ ω).toReal| ∂Q) atTop (𝓝 0) := by
  set I := ⨅ P' ∈ S, klIntegral Q P' with hI_def
  have hS_fin (P' : Measure Ω) (hP' : P' ∈ S) : IsFiniteMeasure P' :=
    ⟨(hS P' hP').trans_lt ENNReal.one_lt_top⟩
  have hI0 : 0 ≤ I := le_iInf₂ fun P' hP' ↦
    have := hS_fin P' hP'
    klIntegral_nonneg ((hS P' hP').trans_eq measure_univ.symm)
  have hI_bot : I ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) hI0
  -- the relative entropies are eventually finite
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (hmin.eventually (Iio_mem_nhds (lt_top_iff_ne_top.mpr hfin)))
  have hKL (n : ℕ) : klIntegral Q (P (n + N)) ≠ ⊤ := (hN (n + N) (by omega)).ne
  have hQP (n : ℕ) : Q ≪ P (n + N) := absolutelyContinuous_of_klIntegral_ne_top (hKL n)
  rw [← tendsto_add_atTop_iff_nat N]
  refine tendsto_lintegral_abs_log_rnDeriv_sub_log_rnDeriv_ripr hS hSμ hconv (fun n ↦ hP (n + N))
    hQP (H := fun n ↦ klIntegral Q (P (n + N)) - I) (fun n P' hP' hQP' ↦ ?_) ?_
  · have := hS_fin _ (hP (n + N))
    have := hS_fin P' hP'
    rw [eintegral_log_rnDeriv_div_eq_klIntegral_sub (hSμ _ (hP _)) (hSμ P' hP') (hQP n) hQP'
      (hKL n)]
    exact EReal.sub_le_sub le_rfl (iInf₂_le P' hP')
  · have h := (EReal.continuousAt_add (p := (I, -I)) (Or.inl hfin) (Or.inl hI_bot)).tendsto.comp
      (((tendsto_add_atTop_iff_nat N).mpr hmin).prodMk_nhds tendsto_const_nhds)
    simp only [Function.comp_def, ← sub_eq_add_neg, EReal.sub_self hfin hI_bot] at h
    exact h

/-- **A minimizer of the relative entropy is the reverse information projection**
[LRR25, Corollary 4.11]. For `S` as in
`ProbabilityTheory.tendsto_lintegral_abs_log_rnDeriv_sub_log_rnDeriv_ripr_of_klIntegral`, a member
`P'` of `S` with `H(Q ∣ P') = inf_{P ∈ S} H(Q ∣ P) < ∞` has, `Q`-almost surely, the density of the
reverse information projection. -/
lemma rnDeriv_ae_eq_rnDeriv_ripr_of_klIntegral_eq [IsProbabilityMeasure Q] [SigmaFinite μ]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hSμ : ∀ P ∈ S, P ≪ μ) (hconv : Convex ℝ≥0∞ S) {P' : Measure Ω}
    (hP' : P' ∈ S) (hfin : klIntegral Q P' ≠ ⊤) (hmin : klIntegral Q P' = ⨅ P ∈ S, klIntegral Q P) :
    P'.rnDeriv μ =ᵐ[Q] (ripr Q S).rnDeriv μ := by
  have : IsFiniteMeasure P' := ⟨(hS P' hP').trans_lt ENNReal.one_lt_top⟩
  have hQP' : Q ≪ P' := absolutelyContinuous_of_klIntegral_ne_top hfin
  have hQμ : Q ≪ μ := hQP'.trans (hSμ P' hP')
  have hQS : Q.AbsolutelyContinuousSet S := hQP'.absolutelyContinuousSet hP'
  have h := tendsto_lintegral_abs_log_rnDeriv_sub_log_rnDeriv_ripr_of_klIntegral (μ := μ) hS hSμ
    hconv (hmin ▸ hfin) (fun _ ↦ hP') (hmin ▸ tendsto_const_nhds)
  rw [tendsto_const_nhds_iff, lintegral_eq_zero_iff' (by fun_prop)] at h
  have hR : ripr Q S ≪ μ :=
    absolutelyContinuous_of_mem_effectiveSet (ripr_mem_effectiveSet Q hS) hSμ
  filter_upwards [h, hQP'.ae_le (Measure.rnDeriv_pos (hSμ P' hP')),
    hQμ.ae_le (Measure.rnDeriv_ne_top P' μ), (absolutelyContinuous_ripr hS hQS).ae_le
      (Measure.rnDeriv_pos hR), hQμ.ae_le (Measure.rnDeriv_ne_top (ripr Q S) μ)]
    with ω hω h0 htop h0' htop'
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero, abs_nonpos_iff, sub_eq_zero] at hω
  have := Real.log_injOn_pos (ENNReal.toReal_pos h0.ne' htop) (ENNReal.toReal_pos h0'.ne' htop') hω
  exact (ENNReal.toReal_eq_toReal_iff' htop htop').mp this

/-- **The minimal relative entropy** [LRR25, Corollary 4.11]: for `S` as in
`ProbabilityTheory.tendsto_lintegral_abs_log_rnDeriv_sub_log_rnDeriv_ripr_of_klIntegral`, the
relative entropy from `Q` to its reverse information projection is
`inf_{P ∈ S} H(Q ∣ P)`, the infimum over the null, not only over the effective null, when it is
finite. -/
lemma klIntegral_ripr_eq_iInf [IsProbabilityMeasure Q] [SigmaFinite μ]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hSμ : ∀ P ∈ S, P ≪ μ) (hconv : Convex ℝ≥0∞ S)
    (hfin : ⨅ P ∈ S, klIntegral Q P ≠ ⊤) :
    klIntegral Q (ripr Q S) = ⨅ P ∈ S, klIntegral Q P := by
  set I := ⨅ P ∈ S, klIntegral Q P with hI_def
  -- `≤`: the reverse information projection minimizes over the larger effective null
  refine le_antisymm ?_ ?_
  · rw [← maxUtility_eq_klIntegral_ripr hS, maxUtility_eq_iInf_klIntegral_effectiveSet hS]
    exact biInf_mono subset_effectiveSet
  -- `≥`: along a minimizing sequence, `H(Q ∣ P n) - H(Q ∣ P*) ≤ ∫ |log p_n - log p*| ∂Q → 0`
  have hne : ((fun P ↦ klIntegral Q P) '' S).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, image_eq_empty] at h
    simp [hI_def, h] at hfin
  obtain ⟨K, -, hK, hK_mem⟩ := exists_seq_tendsto_sInf hne (OrderBot.bddBelow _)
  rw [sInf_image] at hK
  choose P hP hPK using hK_mem
  have hmin : Tendsto (fun n ↦ klIntegral Q (P n)) atTop (𝓝 I) := by
    simpa only [hPK] using hK
  have hL := tendsto_lintegral_abs_log_rnDeriv_sub_log_rnDeriv_ripr_of_klIntegral (μ := μ) hS hSμ
    hconv hfin hP hmin
  have hR : ripr Q S ≪ μ :=
    absolutelyContinuous_of_mem_effectiveSet (ripr_mem_effectiveSet Q hS) hSμ
  have := isFiniteMeasure_of_mem_effectiveSet hS (ripr_mem_effectiveSet Q hS)
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (hmin.eventually (Iio_mem_nhds (lt_top_iff_ne_top.mpr hfin)))
  refine le_of_tendsto_of_tendsto (g := fun n ↦ klIntegral Q (ripr Q S) +
      (∫⁻ ω, ENNReal.ofReal |Real.log ((P n).rnDeriv μ ω).toReal -
        Real.log ((ripr Q S).rnDeriv μ ω).toReal| ∂Q : EReal)) hmin ?_
    (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  · have h := (EReal.continuousAt_add (p := (klIntegral Q (ripr Q S), 0)) (Or.inr (by simp))
      (Or.inr (by simp))).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds ((continuous_coe_ennreal_ereal.tendsto 0).comp hL))
    simpa [Function.comp_def] using h
  · have : IsFiniteMeasure (P n) := ⟨(hS _ (hP n)).trans_lt ENNReal.one_lt_top⟩
    have hKL : klIntegral Q (P n) ≠ ⊤ := (hN n hn).ne
    have hQP : Q ≪ P n := absolutelyContinuous_of_klIntegral_ne_top hKL
    have hQμ : Q ≪ μ := hQP.trans (hSμ _ (hP n))
    have hQR : Q ≪ ripr Q S := absolutelyContinuous_ripr hS (hQP.absolutelyContinuousSet (hP n))
    have h_eq := eintegral_log_rnDeriv_div_eq_klIntegral_sub (P := P n) (P' := ripr Q S)
      (hSμ _ (hP n)) hR hQP hQR hKL
    have h_bd : ∫ᵉ ω, ENNReal.log ((ripr Q S).rnDeriv μ ω / (P n).rnDeriv μ ω) ∂Q ≤
        (∫⁻ ω, ENNReal.ofReal |Real.log ((P n).rnDeriv μ ω).toReal -
          Real.log ((ripr Q S).rnDeriv μ ω).toReal| ∂Q : EReal) := by
      rw [← eintegral_coe_ennreal]
      refine eintegral_mono_ae ?_
      filter_upwards [hQP.ae_le (Measure.rnDeriv_pos (hSμ _ (hP n))),
        hQμ.ae_le (Measure.rnDeriv_ne_top (P n) μ), hQR.ae_le (Measure.rnDeriv_pos hR),
        hQμ.ae_le (Measure.rnDeriv_ne_top (ripr Q S) μ)] with ω h0 htop h0' htop'
      rw [ENNReal.log_div_eq_coe h0'.ne' htop' h0.ne' htop, EReal.coe_ennreal_ofReal,
        max_eq_left (abs_nonneg _), abs_sub_comm]
      exact_mod_cast le_abs_self _
    rw [h_eq, EReal.sub_le_iff_le_add (Or.inl (klIntegral_ne_bot _ _))
      (Or.inr (by simp)), add_comm] at h_bd
    exact h_bd

end ProbabilityTheory
