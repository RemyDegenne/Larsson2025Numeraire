/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Larsson2025Numeraire.ForLMLExplore.EValues.Numeraire.Density
public import LMLExplore.EValues.Null.Involution

/-!
# The numeraire of nulls invariant under an involution

Let `T` be a measurable involution of a measurable space, such as the reflection `z ↦ -z` of the
real line, and `ν` a reference measure invariant under `T`, such as the Lebesgue measure. This file
computes the numeraire and the reverse information projection of two nulls built from `T`, for an
alternative `Q` with density `q` with respect to `ν` [LRR25, §5.1 and §5.4].

* The laws invariant under `T`, `invariantLaws T`: the numeraire is `2 q / (q + q ∘ T)` and the
  reverse information projection has density `(q + q ∘ T) / 2` on `{q ≠ 0}`: the part of the
  symmetrization `(Q + Q ∘ T⁻¹) / 2` of `Q` that is absolutely continuous with respect to `Q`
  [LRR25, §5.4].
* A pair `{P, P ∘ T⁻¹}` of laws exchanged by `T`, for an alternative invariant under `T`: the
  numeraire is `2 q / (p + p ∘ T)`, with `p` the density of `P`, and the reverse information
  projection has density `(p + p ∘ T) / 2` on `{q ≠ 0}` [LRR25, §5.1].

Both rest on the criterion for densities
`ProbabilityTheory.isNumeraire_div_of_withDensity_mem_effectiveSet`, with the mixture
`(Q + Q ∘ T⁻¹) / 2`, respectively `(P + P ∘ T⁻¹) / 2`, as the member of the effective null.

## Main statements

* `ProbabilityTheory.map_withDensity_eq_withDensity_comp`: the image under `T` of the measure of
  density `f` has density `f ∘ T`.
* `ProbabilityTheory.isNumeraire_invariantLaws`, `ProbabilityTheory.ripr_invariantLaws`: the
  numeraire and the reverse information projection of the laws invariant under `T`
  [LRR25, §5.4].
* `ProbabilityTheory.isNumeraire_pair_map`, `ProbabilityTheory.ripr_pair_map`: the numeraire and
  the reverse information projection of a pair of laws exchanged by `T` [LRR25, §5.1].

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4, §5.1 and §5.4.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q ν : Measure Ω} {q : Ω → ℝ≥0∞}

/-! ### Images under an involution -/

variable {T : Ω → Ω} {f : Ω → ℝ≥0∞}

/-- For a measurable involution `T` and a measure `ν` invariant under `T`, the image under `T` of
the measure of density `f` with respect to `ν` has density `f ∘ T`. -/
lemma map_withDensity_eq_withDensity_comp (hT : Measurable T) (hTT : Function.Involutive T)
    (hν : ν.map T = ν) (hf : Measurable f) :
    (ν.withDensity f).map T = ν.withDensity (fun ω ↦ f (T ω)) := by
  ext s hs
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs]
  conv_rhs => rw [← hν]
  rw [setLIntegral_map hs (f := fun ω ↦ f (T ω)) (hf.comp hT) hT]
  simp_rw [hTT _]

/-- For a measurable involution `T` and a measure `ν` invariant under `T`, the integral of `f ∘ T`
with respect to `ν` is that of `f`. -/
lemma lintegral_comp_eq_of_map_eq (hT : Measurable T) (hν : ν.map T = ν) (hf : Measurable f) :
    ∫⁻ ω, f (T ω) ∂ν = ∫⁻ ω, f ω ∂ν := by
  conv_rhs => rw [← hν]
  rw [lintegral_map hf hT]

/-! ### The laws invariant under an involution -/

/-- The sum of the ratios `2 a / (a + b)` and `2 b / (b + a)` is at most `2`. -/
lemma two_mul_div_add_add_two_mul_div_add_le (a b : ℝ≥0∞) :
    2 * a / (a + b) + 2 * b / (b + a) ≤ 2 := by
  rw [add_comm b a, ENNReal.div_add_div_same, ← mul_add, mul_div_assoc]
  exact mul_le_of_le_one_right zero_le ENNReal.div_self_le_one

/-- The ratio `2 a / c` is `a` divided by `c / 2`. -/
lemma two_mul_div_eq_div_div_two (a c : ℝ≥0∞) : 2 * a / c = a / (c / 2) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp)), inv_inv]
  ring

/-- The measure of density `(q + q ∘ T) / 2` is the symmetrization of `Q = ν.withDensity q`: it is
a law invariant under `T`. -/
lemma withDensity_add_comp_div_two_mem_invariantLaws [IsProbabilityMeasure Q]
    (hT : Measurable T) (hTT : Function.Involutive T) (hν : ν.map T = ν) (hq : Measurable q)
    (hQ : Q = ν.withDensity q) :
    ν.withDensity (fun ω ↦ (q ω + q (T ω)) / 2) ∈ invariantLaws T := by
  have hq1 : ∫⁻ ω, q ω ∂ν = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hQ, measure_univ]
  refine mem_invariantLaws_iff.2 ⟨⟨?_⟩, ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const _ (by fun_prop), lintegral_add_left hq,
      lintegral_comp_eq_of_map_eq hT hν hq, hq1, one_add_one_eq_two,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  · rw [map_withDensity_eq_withDensity_comp hT hTT hν (by fun_prop)]
    simp_rw [hTT _, add_comm (q (T _))]

/-- **The numeraire of the laws invariant under an involution** [LRR25, §5.4]. Let `T` be a
measurable involution, `ν` a measure invariant under `T`, and `Q` a probability measure with
density `q` with respect to `ν`. The numeraire of the laws invariant under `T` is
`2 q / (q + q ∘ T)`. -/
lemma isNumeraire_invariantLaws [IsProbabilityMeasure Q] (hT : Measurable T)
    (hTT : Function.Involutive T) (hν : ν.map T = ν) (hq : Measurable q)
    (hQ : Q = ν.withDensity q) :
    IsNumeraire (fun ω ↦ 2 * q ω / (q ω + q (T ω))) (invariantLaws T) Q := by
  have hX : IsEVar (fun ω ↦ 2 * q ω / (q ω + q (T ω))) (invariantLaws T) :=
    isEVar_invariantLaws_of_add_le hT (by fun_prop) fun ω ↦ by
      simpa [hTT ω] using two_mul_div_add_add_two_mul_div_add_le (q ω) (q (T ω))
  simp_rw [two_mul_div_eq_div_div_two] at hX ⊢
  refine isNumeraire_div_of_withDensity_mem_effectiveSet
    (fun P hP ↦ (isProbabilityMeasure_of_mem_invariantLaws hP).measure_univ.le) hq
    (by fun_prop) hQ (subset_effectiveSet
      (withDensity_add_comp_div_two_mem_invariantLaws hT hTT hν hq hQ)) ?_ hX
  filter_upwards [ae_ne_zero_ne_top_of_eq_withDensity hq hQ] with ω hω
  simp [hω.1]

/-- **The reverse information projection on the laws invariant under an involution**
[LRR25, §5.4]. Under the hypotheses of `isNumeraire_invariantLaws`, the reverse information
projection of `Q` on the laws invariant under `T` has density `(q + q ∘ T) / 2` on `{q ≠ 0}` with
respect to `ν`: it is the part of the symmetrization of `Q` absolutely continuous with respect to
`Q`. -/
lemma ripr_invariantLaws [IsProbabilityMeasure Q] (hT : Measurable T)
    (hTT : Function.Involutive T) (hν : ν.map T = ν) (hq : Measurable q)
    (hQ : Q = ν.withDensity q) :
    ripr Q (invariantLaws T) =
      ν.withDensity ({ω | q ω ≠ 0}.indicator fun ω ↦ (q ω + q (T ω)) / 2) := by
  have hX : IsEVar (fun ω ↦ q ω / ((q ω + q (T ω)) / 2)) (invariantLaws T) := by
    simp_rw [← two_mul_div_eq_div_div_two]
    exact (isNumeraire_invariantLaws hT hTT hν hq hQ).isEVar
  refine ripr_eq_withDensity_indicator
    (fun P hP ↦ (isProbabilityMeasure_of_mem_invariantLaws hP).measure_univ.le) hq
    (by fun_prop) hQ (subset_effectiveSet
      (withDensity_add_comp_div_two_mem_invariantLaws hT hTT hν hq hQ)) ?_ hX
  filter_upwards [ae_ne_zero_ne_top_of_eq_withDensity hq hQ] with ω hω
  simp [hω.1]

/-! ### A pair of laws exchanged by an involution -/

variable {P : Measure Ω} {p : Ω → ℝ≥0∞}

/-- For a measurable involution `T`, a measure `ν` invariant under `T` and `P = ν.withDensity p`,
the mixture `(P + P ∘ T⁻¹) / 2` has density `(p + p ∘ T) / 2` with respect to `ν`. -/
lemma withDensity_add_comp_div_two_eq (hT : Measurable T) (hTT : Function.Involutive T)
    (hν : ν.map T = ν) (hp : Measurable p) (hP : P = ν.withDensity p) :
    ν.withDensity (fun ω ↦ (p ω + p (T ω)) / 2) = (2⁻¹ : ℝ≥0∞) • (P + P.map T) := by
  have h : (fun ω ↦ (p ω + p (T ω)) / 2) = (2⁻¹ : ℝ≥0∞) • fun ω ↦ p ω + p (T ω) := by
    ext ω
    simp [div_eq_mul_inv, mul_comm]
  rw [h, withDensity_smul _ (by fun_prop),
    show (fun ω ↦ p ω + p (T ω)) = p + fun ω ↦ p (T ω) from rfl, withDensity_add_left hp,
    ← map_withDensity_eq_withDensity_comp hT hTT hν hp, ← hP]

/-- The mixture `(P + P ∘ T⁻¹) / 2` of a pair of laws exchanged by `T` is in their convex hull. -/
lemma smul_add_map_mem_convexHull (P : Measure Ω) (T : Ω → Ω) :
    (2⁻¹ : ℝ≥0∞) • (P + P.map T) ∈ convexHull ℝ≥0∞ {P, P.map T} := by
  rw [convexHull_pair, smul_add]
  exact ⟨2⁻¹, 2⁻¹, zero_le, zero_le, ENNReal.inv_two_add_inv_two, rfl⟩

/-- Under the hypotheses of `isNumeraire_pair_map`, `2 q / (p + p ∘ T)` is an e-variable for the
pair `{P, P ∘ T⁻¹}`. -/
lemma isEVar_pair_map [IsProbabilityMeasure Q] [SigmaFinite ν]
    (hT : Measurable T) (hTT : Function.Involutive T) (hν : ν.map T = ν)
    (hp : Measurable p) (hP : P = ν.withDensity p) (hq : Measurable q) (hQ : Q = ν.withDensity q)
    (hQT : Q.map T = Q) :
    IsEVar (fun ω ↦ 2 * q ω / (p ω + p (T ω))) {P, P.map T} := by
  set X := fun ω ↦ 2 * q ω / (p ω + p (T ω)) with hX_def
  have hX : Measurable X := by fun_prop
  -- `q` is invariant under `T`, hence so is `X`
  have hqT : (fun ω ↦ q (T ω)) =ᵐ[ν] q := by
    rw [← withDensity_eq_iff_of_sigmaFinite (by fun_prop) hq.aemeasurable,
      ← map_withDensity_eq_withDensity_comp hT hTT hν hq, ← hQ, hQT]
  have hXT : (fun ω ↦ X (T ω)) =ᵐ[ν] X := by
    filter_upwards [hqT] with ω hω
    simp [hX_def, hω, hTT ω, add_comm (p (T ω))]
  have hPν : P ≪ ν := hP ▸ withDensity_absolutelyContinuous ν p
  -- the integrals of `X` under `P` and `P ∘ T⁻¹` are equal, and their sum is at most `2`
  have h_map : ∫⁻ ω, X ω ∂(P.map T) = ∫⁻ ω, X ω ∂P := by
    rw [lintegral_map hX hT]
    exact lintegral_congr_ae (hPν.ae_le hXT)
  have h_sum : ∫⁻ ω, X ω ∂P + ∫⁻ ω, X ω ∂(P.map T) ≤ 2 := by
    rw [← lintegral_add_measure, hP, map_withDensity_eq_withDensity_comp hT hTT hν hp,
      ← withDensity_add_left hp, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hX]
    calc ∫⁻ ω, ((p + fun ω ↦ p (T ω)) * X) ω ∂ν
    _ ≤ ∫⁻ ω, 2 * q ω ∂ν := lintegral_mono fun ω ↦ ENNReal.mul_div_le
    _ = 2 := by
      rw [lintegral_const_mul _ hq, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
        ← hQ, measure_univ, mul_one]
  have h_le : ∫⁻ ω, X ω ∂P ≤ 1 := by
    rw [h_map, ← two_mul] at h_sum
    exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1
      (h_sum.trans_eq (mul_one 2).symm)
  refine ⟨hX, fun μ hμ ↦ ?_⟩
  rcases hμ with rfl | rfl
  · exact h_le
  · exact h_map ▸ h_le

/-- **The numeraire of a pair of laws exchanged by an involution** [LRR25, §5.1]. Let `T` be a
measurable involution, `ν` a σ-finite measure invariant under `T`, `P` a probability measure with
density `p` with respect to `ν`, and `Q` a probability measure invariant under `T`, with density
`q`, under which `p + p ∘ T` is almost surely positive. The numeraire of the pair
`{P, P ∘ T⁻¹}` under `Q` is `2 q / (p + p ∘ T)`. -/
lemma isNumeraire_pair_map [IsProbabilityMeasure Q] [IsProbabilityMeasure P] [SigmaFinite ν]
    (hT : Measurable T) (hTT : Function.Involutive T) (hν : ν.map T = ν)
    (hp : Measurable p) (hP : P = ν.withDensity p) (hq : Measurable q) (hQ : Q = ν.withDensity q)
    (hQT : Q.map T = Q) (hpQ : ∀ᵐ ω ∂Q, p ω + p (T ω) ≠ 0) :
    IsNumeraire (fun ω ↦ 2 * q ω / (p ω + p (T ω))) {P, P.map T} Q := by
  have hX := isEVar_pair_map hT hTT hν hp hP hq hQ hQT
  simp_rw [two_mul_div_eq_div_div_two] at hX ⊢
  refine isNumeraire_div_of_withDensity_mem_effectiveSet
    (by simp) hq (by fun_prop) hQ ?_ ?_ hX
  · rw [withDensity_add_comp_div_two_eq hT hTT hν hp hP]
    exact convexHull_subset_effectiveSet (smul_add_map_mem_convexHull P T)
  · filter_upwards [hpQ] with ω hω
    simp [hω]

/-- **The reverse information projection on a pair of laws exchanged by an involution**
[LRR25, §5.1]. Under the hypotheses of `isNumeraire_pair_map`, the reverse information projection
of `Q` on `{P, P ∘ T⁻¹}` has density `(p + p ∘ T) / 2` on `{q ≠ 0}` with respect to `ν`. -/
lemma ripr_pair_map [IsProbabilityMeasure Q] [IsProbabilityMeasure P] [SigmaFinite ν]
    (hT : Measurable T) (hTT : Function.Involutive T) (hν : ν.map T = ν)
    (hp : Measurable p) (hP : P = ν.withDensity p) (hq : Measurable q) (hQ : Q = ν.withDensity q)
    (hQT : Q.map T = Q) (hpQ : ∀ᵐ ω ∂Q, p ω + p (T ω) ≠ 0) :
    ripr Q {P, P.map T} =
      ν.withDensity ({ω | q ω ≠ 0}.indicator fun ω ↦ (p ω + p (T ω)) / 2) := by
  have hX := isEVar_pair_map hT hTT hν hp hP hq hQ hQT
  simp_rw [two_mul_div_eq_div_div_two] at hX
  refine ripr_eq_withDensity_indicator (by simp) hq (by fun_prop) hQ ?_ ?_ hX
  · rw [withDensity_add_comp_div_two_eq hT hTT hν hp hP]
    exact convexHull_subset_effectiveSet (smul_add_map_mem_convexHull P T)
  · filter_upwards [hpQ] with ω hω
    simp [hω]

end ProbabilityTheory
