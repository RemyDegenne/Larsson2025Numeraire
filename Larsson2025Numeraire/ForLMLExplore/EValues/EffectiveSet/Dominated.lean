/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Statlib.EValues.RIPr
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Upper envelopes of the densities of the effective null

Let the members of a null `S` be absolutely continuous with respect to a σ-finite measure `μ`, and
let `f` be a measurable function that is `μ`-almost everywhere at least the density of every member
of `S`, such as the maximal likelihood `p_max = sup_{P ∈ S} dP/dμ`. Then `f` is also
`μ`-almost everywhere at least the density of every member of the effective null
[LRR25, Lemma 7.1]. In particular the density of the reverse information projection is at most
`f`, so that the numeraire `q / p*` is at least the universal inference e-variable `q / p_max` of
Wasserman, Ramdas and Balakrishnan [LRR25, §7].

The proof is direct: if the density `p` of a member of the effective null exceeds `f` on a set of
positive `μ`-measure, it does on a set `B` with `0 < μ B < ∞`, and the e-variable
`1_B / (μ B f)`, whose mean under the members of `S` is at most `1` because `f` dominates their
densities, has mean more than `1` under the member of the effective null. The paper derives the
result instead from its Lemma 4.5, the description of the effective null of a dominated null as a
closed solid convex hull.

## Main statements

* `ProbabilityTheory.isEVar_indicator_inv_mul_inv`: for an upper envelope `f` of the densities of
  the members of `S` and a measurable set `B`, `1_B / (μ B f)` is an e-variable for `S`.
* `ProbabilityTheory.rnDeriv_le_of_mem_effectiveSet`: an upper envelope of the densities of the
  members of `S` is an upper envelope of the densities of the members of the effective null
  [LRR25, Lemma 7.1].
* `ProbabilityTheory.rnDeriv_ripr_le`: it bounds the density of the reverse information projection
  [LRR25, §7].

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {S : Set (Measure Ω)}
  {f : Ω → ℝ≥0∞}

/-- For an upper envelope `f` of the densities with respect to `μ` of the members of `S`, and a
measurable set `B`, the function `1_B / (μ B f)`, infinite on `B ∩ {f = 0}`, is an e-variable for
`S`: its mean under a member `P` is `∫_B (dP/dμ) / (μ B f) dμ ≤ ∫_B 1 / μ B dμ ≤ 1`. -/
lemma isEVar_indicator_inv_mul_inv (hS : ∀ P ∈ S, SigmaFinite P) (hSμ : ∀ P ∈ S, P ≪ μ)
    [SigmaFinite μ] (hf : Measurable f) (hfS : ∀ P ∈ S, P.rnDeriv μ ≤ᵐ[μ] f) {B : Set Ω}
    (hB : MeasurableSet B) :
    IsEVar (B.indicator fun ω ↦ (μ B)⁻¹ * (f ω)⁻¹) S := by
  have hXm : Measurable (B.indicator fun ω ↦ (μ B)⁻¹ * (f ω)⁻¹) :=
    (show Measurable fun ω ↦ (μ B)⁻¹ * (f ω)⁻¹ by fun_prop).indicator hB
  refine ⟨hXm, fun P hP ↦ ?_⟩
  have : SigmaFinite P := hS P hP
  rw [← lintegral_rnDeriv_mul (hSμ P hP) hXm.aemeasurable]
  calc ∫⁻ ω, P.rnDeriv μ ω * B.indicator (fun ω ↦ (μ B)⁻¹ * (f ω)⁻¹) ω ∂μ
  _ ≤ ∫⁻ ω, B.indicator (fun _ ↦ (μ B)⁻¹) ω ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [hfS P hP] with ω hω
    by_cases hωB : ω ∈ B
    · simp only [indicator_of_mem hωB]
      calc P.rnDeriv μ ω * ((μ B)⁻¹ * (f ω)⁻¹)
      _ = (μ B)⁻¹ * (P.rnDeriv μ ω * (f ω)⁻¹) := by ring
      _ ≤ (μ B)⁻¹ * (f ω * (f ω)⁻¹) := by gcongr
      _ ≤ (μ B)⁻¹ * 1 := by gcongr; exact ENNReal.mul_inv_le_one _
      _ = (μ B)⁻¹ := mul_one _
    · simp [indicator_of_notMem hωB]
  _ = (μ B)⁻¹ * μ B := by rw [lintegral_indicator hB, setLIntegral_const]
  _ ≤ 1 := ENNReal.inv_mul_le_one _

/-- **Upper envelopes of the densities of the effective null** [LRR25, Lemma 7.1]: if the members
of `S` are σ-finite and absolutely continuous with respect to a σ-finite measure `μ`, a measurable
function `f` that is `μ`-almost everywhere at least the density of every member of `S` is
`μ`-almost everywhere at least the density of every member of the effective null. -/
lemma rnDeriv_le_of_mem_effectiveSet [SigmaFinite μ] (hS : ∀ P ∈ S, SigmaFinite P)
    (hSμ : ∀ P ∈ S, P ≪ μ) (hf : Measurable f) (hfS : ∀ P ∈ S, P.rnDeriv μ ≤ᵐ[μ] f)
    {P : Measure Ω} (hP : P ∈ effectiveSet S) :
    P.rnDeriv μ ≤ᵐ[μ] f := by
  set A := {ω | f ω < P.rnDeriv μ ω} with hA_def
  have hA : MeasurableSet A := measurableSet_lt hf (Measure.measurable_rnDeriv _ _)
  by_contra h
  have hA0 : μ A ≠ 0 := by
    rw [Filter.EventuallyLE, ae_iff] at h
    simpa only [not_le] using h
  -- a piece `B` of `A` of finite positive measure
  obtain ⟨n, hn⟩ : ∃ n, μ (A ∩ spanningSets μ n) ≠ 0 := by
    by_contra! h'
    refine hA0 ?_
    rw [← inter_univ A, ← iUnion_spanningSets μ, inter_iUnion]
    exact measure_iUnion_null h'
  set B := A ∩ spanningSets μ n with hB_def
  have hB : MeasurableSet B := hA.inter (measurableSet_spanningSets μ n)
  have hB_top : μ B ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)).ne
  -- the e-variable `1_B / (μ B f)` has mean more than `1` under `P`
  set X : Ω → ℝ≥0∞ := B.indicator fun ω ↦ (μ B)⁻¹ * (f ω)⁻¹ with hX_def
  have hX : IsEVar X S := isEVar_indicator_inv_mul_inv hS hSμ hf hfS hB
  have h_ge : ∫⁻ ω, P.rnDeriv μ ω * X ω ∂μ ≤ ∫⁻ ω, X ω ∂P := calc
    ∫⁻ ω, P.rnDeriv μ ω * X ω ∂μ
    _ = ∫⁻ ω, X ω ∂(μ.withDensity (P.rnDeriv μ)) :=
      (lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _)
        hX.measurable).symm
    _ ≤ ∫⁻ ω, X ω ∂P := lintegral_mono' (Measure.withDensity_rnDeriv_le P μ) le_rfl
  have h_gt : 1 < ∫⁻ ω, P.rnDeriv μ ω * X ω ∂μ := by
    have h_eq : ∫⁻ ω, P.rnDeriv μ ω * X ω ∂μ
        = (μ B)⁻¹ * ∫⁻ ω in B, P.rnDeriv μ ω * (f ω)⁻¹ ∂μ := by
      have hm : Measurable fun ω ↦ P.rnDeriv μ ω * (f ω)⁻¹ := by fun_prop
      rw [← lintegral_indicator hB, ← lintegral_const_mul _ (hm.indicator hB)]
      refine lintegral_congr fun ω ↦ ?_
      by_cases hωB : ω ∈ B
      · simp only [hX_def, indicator_of_mem hωB]
        ring
      · simp [hX_def, indicator_of_notMem hωB]
    have h_lt : ∫⁻ ω in B, 1 ∂μ < ∫⁻ ω in B, P.rnDeriv μ ω * (f ω)⁻¹ ∂μ := by
      refine setLIntegral_strict_mono hB hn ((Measure.measurable_rnDeriv _ _).mul hf.inv)
        (by rwa [setLIntegral_const, one_mul]) (ae_of_all _ fun ω hω ↦ ?_)
      rw [← div_eq_mul_inv, ENNReal.lt_div_iff_mul_lt (.inr ENNReal.one_ne_top)
        (.inr one_ne_zero), one_mul]
      exact hω.1
    rw [setLIntegral_const, one_mul] at h_lt
    rw [h_eq, ← ENNReal.inv_mul_cancel hn hB_top]
    exact ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.2 hB_top) (ENNReal.inv_ne_top.2 hn) h_lt
  exact (h_gt.trans_le (h_ge.trans (hP X hX))).false

/-- **The density of the reverse information projection** is at most an upper envelope `f` of the
densities of the members of the null, for a null of measures of mass at most `1` absolutely
continuous with respect to a σ-finite measure `μ` [LRR25, §7]. With the maximal likelihood
`f = p_max`, the numeraire `q / p*` is at least the universal inference e-variable `q / p_max`. -/
lemma rnDeriv_ripr_le [SigmaFinite μ] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hSμ : ∀ P ∈ S, P ≪ μ) (hf : Measurable f)
    (hfS : ∀ P ∈ S, P.rnDeriv μ ≤ᵐ[μ] f) :
    (ripr Q S).rnDeriv μ ≤ᵐ[μ] f :=
  rnDeriv_le_of_mem_effectiveSet
    (fun P hP ↦ have : IsFiniteMeasure P := ⟨(hS P hP).trans_lt ENNReal.one_lt_top⟩
      inferInstance) hSμ hf hfS (ripr_mem_effectiveSet Q hS)

end ProbabilityTheory
