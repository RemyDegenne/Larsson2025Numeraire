/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Larsson2025Numeraire.LRR2025.Defs
public import Statlib.EValues.RIPr
public import LMLExplore.MeasureTheory.Measure.AbsolutelyContinuousSet

/-!
# Corollary 4.10: description gain and the reverse information projection

For a convex null dominated by a probability measure `μ`, with `Q` absolutely continuous with
respect to the null, a sequence of members whose maximum description gain
(`Larsson2025Numeraire.maxDescriptionGain`) tends to `0` has log-densities converging in `L¹(Q)` to
the log-density of the reverse information projection [LRR25, Corollary 4.10]: the reverse
information projection of [LRR25] is that of Harremoës, Lardy and Grünwald. Convergence in `L¹(Q)`
is stated with the lower integral of the absolute difference of the real logarithms of the
densities, which are positive and finite `Q`-almost surely along the sequence.

## Main statements

* `Larsson2025Numeraire.corollary_4_10`: [LRR25, Corollary 4.10].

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

/-- **Corollary 4.10** [LRR25, Corollary 4.10]. Let `Q` be absolutely continuous with respect to a
convex null `S` of probability measures that are absolutely continuous with respect to a
probability measure `μ`. If members `P n` of `S` have maximum description gains
`H(Q ∣ p_n ⇝ S) → 0`, then `log p_n → log p*` in `L¹(Q)`, with `p_n` and `p*` the densities of
`P n` and of the reverse information projection with respect to `μ`. -/
theorem corollary_4_10 {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hQS : Q.AbsolutelyContinuousSet S)
    (hSμ : ∀ P ∈ S, P ≪ μ) (hconv : Convex ℝ≥0∞ S) {P : ℕ → Measure Ω} (hP : ∀ n, P n ∈ S)
    (hgain : Tendsto (fun n ↦ maxDescriptionGain μ Q (P n) S) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal |Real.log ((P n).rnDeriv μ ω).toReal -
      Real.log ((ripr Q S).rnDeriv μ ω).toReal| ∂Q) atTop (𝓝 0) := by
  sorry

end Larsson2025Numeraire
