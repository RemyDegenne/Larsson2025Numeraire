/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.Numeraire
public import Mathlib.Probability.ConditionalProbability
import Larsson2025Numeraire.ForLMLExplore.EValues.Numeraire

/-!
# Corollary 3.15: the numeraire of a point null

For a point null `{P₀}` and any alternative `Q`, let `N` be a `P₀`-null set off which `Q` is
absolutely continuous with respect to `P₀`. The numeraire is `∞` on `N` and the likelihood ratio
`dQ*/dP₀` of `Q* = Q(· ∣ Nᶜ)` off `N` [LRR25, Corollary 3.15]. The corollary also states that the
reverse information projection is the part `P₀^a` of `P₀` absolutely continuous with respect to
`Q`; it is `Q(Nᶜ) P₀^a`, as `1 / X* = Q(Nᶜ) dP₀^a/dQ` off `N` (erratum E1 of
`notes/paper-errata.md`). The statement below has the corrected form.

## Main statements

* `Larsson2025Numeraire.corollary_3_15`: the numeraire and the reverse information projection
  of a point null [LRR25, Corollary 3.15], corrected.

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

/-- **Corollary 3.15** [LRR25, Corollary 3.15], corrected. Let `N` be a measurable `P₀`-null set
such that `Q` restricted to `Nᶜ` is absolutely continuous with respect to `P₀`. The numeraire of
`{P₀}` is `∞` on `N` and the likelihood ratio of `Q(· ∣ Nᶜ)` to `P₀` off `N`, and the reverse
information projection is `Q(Nᶜ)` times the part of `P₀` absolutely continuous with respect to `Q`
(the paper omits the factor `Q(Nᶜ)`). -/
theorem corollary_3_15 {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {N : Set Ω}
    [DecidablePred (· ∈ N)] (hN : MeasurableSet N) (hPN : P₀ N = 0) (hQN : Q.restrict Nᶜ ≪ P₀) :
    IsNumeraire (N.piecewise (fun _ ↦ ∞) ((Q[|Nᶜ]).rnDeriv P₀)) {P₀} Q ∧
      ripr Q {P₀} = Q Nᶜ • Q.withDensity (P₀.rnDeriv Q) :=
  ⟨isNumeraire_piecewise_rnDeriv_cond hN hPN hQN, ripr_singleton_eq_smul_withDensity hN hPN hQN⟩

end Larsson2025Numeraire
