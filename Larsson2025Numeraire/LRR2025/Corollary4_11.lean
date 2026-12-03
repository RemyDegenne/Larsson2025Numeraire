/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Statlib.EValues.RIPr
public import LMLExplore.MeasureTheory.Measure.AbsolutelyContinuousSet
public import Larsson2025Numeraire.ForLMLExplore.EValues.Numeraire.EntropyMinimizing

/-!
# Corollary 4.11: entropy minimizing sequences

For a convex null dominated by a probability measure `μ`, with `Q` absolutely continuous with
respect to the null and of finite relative entropy to some member, the log-densities of an entropy
minimizing sequence converge in `L¹(Q)` to the log-density of the reverse information projection;
a member attaining the infimum is the reverse information projection, up to `Q`-null sets; and the
relative entropy from `Q` to the reverse information projection is the infimum over the null
[LRR25, Corollary 4.11]. This recovers the reverse information projection of Li. The relative
entropy `H(Q ∣ P)` is Statlib's `ProbabilityTheory.klIntegral Q P`.

## Main statements

* `Larsson2025Numeraire.corollary_4_11`, `Larsson2025Numeraire.corollary_4_11_of_eq`,
  `Larsson2025Numeraire.corollary_4_11_klIntegral`: [LRR25, Corollary 4.11].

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

/-- **Corollary 4.11, entropy minimizing sequences** [LRR25, Corollary 4.11]. Let `Q` be absolutely
continuous with respect to a convex null `S` of probability measures absolutely continuous with
respect to a probability measure `μ`, with `H(Q ∣ P) < ∞` for some `P ∈ S`. If members `P n` of
`S` have `H(Q ∣ P n) → inf_{P ∈ S} H(Q ∣ P)`, then `log p_n → log p*` in `L¹(Q)`, with `p_n` and
`p*` the densities of `P n` and of the reverse information projection with respect to `μ`. The
hypothesis that `Q` is absolutely continuous with respect to `S` is not needed: it follows from a
finite relative entropy
(`ProbabilityTheory.tendsto_lintegral_abs_log_rnDeriv_sub_log_rnDeriv_ripr_of_klIntegral`, which
holds for a σ-finite `μ` and members of mass at most one). -/
theorem corollary_4_11 {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hQS : Q.AbsolutelyContinuousSet S)
    (hSμ : ∀ P ∈ S, P ≪ μ) (hconv : Convex ℝ≥0∞ S) (hfin : ∃ P ∈ S, klIntegral Q P ≠ ⊤)
    {P : ℕ → Measure Ω} (hP : ∀ n, P n ∈ S)
    (hmin : Tendsto (fun n ↦ klIntegral Q (P n)) atTop (𝓝 (⨅ P' ∈ S, klIntegral Q P'))) :
    Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal |Real.log ((P n).rnDeriv μ ω).toReal -
      Real.log ((ripr Q S).rnDeriv μ ω).toReal| ∂Q) atTop (𝓝 0) := by
  -- `hQS` follows from `hfin`; it stays in the statement, as in the paper
  have _ := hQS
  obtain ⟨P₀, hP₀, h₀⟩ := hfin
  exact tendsto_lintegral_abs_log_rnDeriv_sub_log_rnDeriv_ripr_of_klIntegral
    (fun P hP ↦ (hS P hP).measure_univ.le) hSμ hconv
    (ne_top_of_le_ne_top h₀ (iInf₂_le P₀ hP₀)) hP hmin

/-- **Corollary 4.11, attained infimum** [LRR25, Corollary 4.11]. Under the hypotheses of
`corollary_4_11`, a member of `S` that attains `inf_{P ∈ S} H(Q ∣ P)` has, `Q`-almost surely, the
density of the reverse information projection. The hypothesis that `Q` is absolutely continuous
with respect to `S` is not needed (`ProbabilityTheory.rnDeriv_ae_eq_rnDeriv_ripr_of_klIntegral_eq`).
-/
theorem corollary_4_11_of_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hQS : Q.AbsolutelyContinuousSet S)
    (hSμ : ∀ P ∈ S, P ≪ μ) (hconv : Convex ℝ≥0∞ S) (hfin : ∃ P ∈ S, klIntegral Q P ≠ ⊤)
    {P' : Measure Ω} (hP' : P' ∈ S) (hmin : klIntegral Q P' = ⨅ P ∈ S, klIntegral Q P) :
    P'.rnDeriv μ =ᵐ[Q] (ripr Q S).rnDeriv μ := by
  -- `hQS` follows from `hfin`; it stays in the statement, as in the paper
  have _ := hQS
  obtain ⟨P₀, hP₀, h₀⟩ := hfin
  exact rnDeriv_ae_eq_rnDeriv_ripr_of_klIntegral_eq (fun P hP ↦ (hS P hP).measure_univ.le) hSμ
    hconv hP' (hmin ▸ ne_top_of_le_ne_top h₀ (iInf₂_le P₀ hP₀)) hmin

/-- **Corollary 4.11, the minimal relative entropy** [LRR25, Corollary 4.11]. Under the hypotheses
of `corollary_4_11`, `H(Q ∣ P*) = inf_{P ∈ S} H(Q ∣ P)` for the reverse information projection
`P*`. The hypothesis that `Q` is absolutely continuous with respect to `S` is not needed
(`ProbabilityTheory.klIntegral_ripr_eq_iInf`). -/
theorem corollary_4_11_klIntegral {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hQS : Q.AbsolutelyContinuousSet S)
    (hSμ : ∀ P ∈ S, P ≪ μ) (hconv : Convex ℝ≥0∞ S) (hfin : ∃ P ∈ S, klIntegral Q P ≠ ⊤) :
    klIntegral Q (ripr Q S) = ⨅ P ∈ S, klIntegral Q P := by
  -- `hQS` follows from `hfin`; it stays in the statement, as in the paper
  have _ := hQS
  obtain ⟨P₀, hP₀, h₀⟩ := hfin
  exact klIntegral_ripr_eq_iInf (μ := μ) (fun P hP ↦ (hS P hP).measure_univ.le) hSμ hconv
    (ne_top_of_le_ne_top h₀ (iInf₂_le P₀ hP₀))

end Larsson2025Numeraire
