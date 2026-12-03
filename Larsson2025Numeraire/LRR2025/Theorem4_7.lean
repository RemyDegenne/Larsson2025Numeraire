/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Statlib.EValues.RIPr
public import LMLExplore.MeasureTheory.Measure.AbsolutelyContinuousSet
public import Larsson2025Numeraire.ForLMLExplore.EValues.Numeraire.Duality

/-!
# Theorem 4.7: finding the reverse information projection with a reference measure

When `Q` and the members of the null are absolutely continuous with respect to a probability
measure `μ`, the characterizations of the reverse information projection in Theorem 3.6 of [LRR25]
need only be checked against the members of the null, not of the effective null: a member `P*` of
the effective null equivalent to `Q`, with density `p*`, is the reverse information projection
exactly when `E_Q[p / p*] ≤ 1` for every member `P` of the null, with density `p` [LRR25, (4.3)],
and exactly when `E_Q[log (((1 - t) p* + t p) / p*)] ≤ 0` for every `t ∈ (0, 1)` and every member
`P` of the null [LRR25, (4.4)] [LRR25, Theorem 4.7].

## Main statements

* `Larsson2025Numeraire.theorem_4_7`: [LRR25, Theorem 4.7].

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

/-- **Theorem 4.7** [LRR25, Theorem 4.7]. Let `Q` be absolutely continuous with respect to `S`, and
`Q` and the members of `S` absolutely continuous with respect to a probability measure `μ`. For a
member `R` of the effective null equivalent to `Q`, the following are equivalent: `R` is the
reverse information projection; `E_Q[p / r] ≤ 1` for every `P ∈ S`; and
`E_Q[log (((1 - t) r + t p) / r)] ≤ 0` for every `t ∈ (0, 1)` and every `P ∈ S`, with `p` and `r`
the densities of `P` and `R` with respect to `μ`. The hypotheses that `Q` is absolutely continuous
with respect to `S` and to `μ` are not needed: they follow from `Q ≪ R` and `R` in the effective
null (`ProbabilityTheory.tfae_eq_ripr_of_dominated`, which holds for a σ-finite `μ`). -/
theorem theorem_4_7 {μ : Measure Ω} [IsProbabilityMeasure μ] (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hQS : Q.AbsolutelyContinuousSet S) (hQμ : Q ≪ μ) (hSμ : ∀ P ∈ S, P ≪ μ) {R : Measure Ω}
    (hR : R ∈ effectiveSet S) (hRQ : R ≪ Q) (hQR : Q ≪ R) :
    List.TFAE [R = ripr Q S,
      ∀ P ∈ S, ∫⁻ ω, P.rnDeriv μ ω / R.rnDeriv μ ω ∂Q ≤ 1,
      ∀ P ∈ S, ∀ t ∈ Ioo (0 : ℝ≥0∞) 1,
        ∫ᵉ ω, ENNReal.log (((1 - t) * R.rnDeriv μ ω + t * P.rnDeriv μ ω) / R.rnDeriv μ ω) ∂Q
          ≤ 0] := by
  -- `hQS` and `hQμ` follow from `hR` and `hQR`; they stay in the statement, as in the paper
  have _ := hQS
  have _ := hQμ
  exact tfae_eq_ripr_of_dominated (fun P hP ↦ (hS P hP).measure_univ.le) hSμ hR hRQ hQR

end Larsson2025Numeraire
