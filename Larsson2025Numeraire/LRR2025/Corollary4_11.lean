/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Statlib.EValues.RIPr
public import LMLExplore.MeasureTheory.Measure.AbsolutelyContinuousSet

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
`p*` the densities of `P n` and of the reverse information projection with respect to `μ`. -/
theorem corollary_4_11 {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hQS : Q.AbsolutelyContinuousSet S)
    (hSμ : ∀ P ∈ S, P ≪ μ) (hconv : Convex ℝ≥0∞ S) (hfin : ∃ P ∈ S, klIntegral Q P ≠ ⊤)
    {P : ℕ → Measure Ω} (hP : ∀ n, P n ∈ S)
    (hmin : Tendsto (fun n ↦ klIntegral Q (P n)) atTop (𝓝 (⨅ P' ∈ S, klIntegral Q P'))) :
    Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal |Real.log ((P n).rnDeriv μ ω).toReal -
      Real.log ((ripr Q S).rnDeriv μ ω).toReal| ∂Q) atTop (𝓝 0) := by
  sorry

/-- **Corollary 4.11, attained infimum** [LRR25, Corollary 4.11]. Under the hypotheses of
`corollary_4_11`, a member of `S` that attains `inf_{P ∈ S} H(Q ∣ P)` has, `Q`-almost surely, the
density of the reverse information projection. -/
theorem corollary_4_11_of_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hQS : Q.AbsolutelyContinuousSet S)
    (hSμ : ∀ P ∈ S, P ≪ μ) (hconv : Convex ℝ≥0∞ S) (hfin : ∃ P ∈ S, klIntegral Q P ≠ ⊤)
    {P' : Measure Ω} (hP' : P' ∈ S) (hmin : klIntegral Q P' = ⨅ P ∈ S, klIntegral Q P) :
    P'.rnDeriv μ =ᵐ[Q] (ripr Q S).rnDeriv μ := by
  sorry

/-- **Corollary 4.11, the minimal relative entropy** [LRR25, Corollary 4.11]. Under the hypotheses
of `corollary_4_11`, `H(Q ∣ P*) = inf_{P ∈ S} H(Q ∣ P)` for the reverse information projection
`P*`. -/
theorem corollary_4_11_klIntegral {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hQS : Q.AbsolutelyContinuousSet S)
    (hSμ : ∀ P ∈ S, P ≪ μ) (hconv : Convex ℝ≥0∞ S) (hfin : ∃ P ∈ S, klIntegral Q P ≠ ⊤) :
    klIntegral Q (ripr Q S) = ⨅ P ∈ S, klIntegral Q P := by
  sorry

end Larsson2025Numeraire
