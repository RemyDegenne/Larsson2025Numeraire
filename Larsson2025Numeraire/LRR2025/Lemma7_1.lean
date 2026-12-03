/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Statlib.EValues.RIPr
import Larsson2025Numeraire.ForLMLExplore.EValues.EffectiveSet.Dominated

/-!
# Lemma 7.1: upper envelopes of the null and of the effective null

With a reference measure `μ`, a function that dominates `μ`-almost everywhere the density of every
member of the null dominates the density of every member of the effective null [LRR25, Lemma 7.1].
Applied to the maximum likelihood `p_max`, it gives `p* ≤ p_max` for the density `p*` of the reverse
information projection, so that the numeraire `q / p*` is at least the universal inference
e-variable `q / p_max` of Wasserman, Ramdas and Balakrishnan, which is therefore inadmissible
[LRR25, §7].

The proof is `ProbabilityTheory.rnDeriv_le_of_mem_effectiveSet`, which needs the members of the
null to be σ-finite rather than probability measures, and does not use Lemma 4.5 of [LRR25]: an
e-variable `1_B / (μ B f)` would have mean more than `1` under a member of the effective null
whose density exceeds `f` on a set `B` with `0 < μ B < ∞`.

## Main statements

* `Larsson2025Numeraire.lemma_7_1`: [LRR25, Lemma 7.1].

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

/-- **Lemma 7.1** [LRR25, Lemma 7.1]. Let the members of `S` be absolutely continuous with respect
to a σ-finite measure `μ`, and `f` a measurable function with `p ≤ f` `μ`-almost everywhere for the
density `p` of every member of `S`. Then `p ≤ f` `μ`-almost everywhere for the density `p` with
respect to `μ` of every member of the effective null. -/
theorem lemma_7_1 {μ : Measure Ω} [SigmaFinite μ] (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hSμ : ∀ P ∈ S, P ≪ μ) {f : Ω → ℝ≥0∞} (hf_meas : Measurable f)
    (hf : ∀ P ∈ S, P.rnDeriv μ ≤ᵐ[μ] f) :
    ∀ P ∈ effectiveSet S, P.rnDeriv μ ≤ᵐ[μ] f := fun _ hP ↦
  rnDeriv_le_of_mem_effectiveSet (fun P hP ↦ have := hS P hP; inferInstance) hSμ hf_meas hf hP

end Larsson2025Numeraire
