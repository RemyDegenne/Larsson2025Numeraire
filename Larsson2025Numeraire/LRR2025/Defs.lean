/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-!
# The paper's own conventions and divergences

[LRR25] works with `[0, ∞]`-valued random variables and their ratios under the convention
[LRR25, (1.1)]: `x / ∞ = 0` and `∞ / x = ∞` for finite `x`, and `∞ / ∞ = 1`. Division in `ℝ≥0∞`
agrees except at `∞ / ∞`, which it sets to `0`. The difference matters for the numeraire property
and log-optimality of an e-variable that is infinite with positive probability under the
alternative (Definition 2.1 and Proposition 2.4 of [LRR25]), so `Larsson2025Numeraire.ratio`
implements the paper's convention.

Two divergences of the paper are stated through Radon–Nikodym derivatives: the maximum description
gain of [LRR25, §4.2], defined with densities with respect to a reference measure, and the Rényi
divergence `R_α(Q ∣ P)` of [LRR25, §6], defined through the absolutely continuous part of `P` with
respect to `Q`.

## Main definitions

* `Larsson2025Numeraire.ratio x y`: `x / y` with `∞ / ∞ = 1` [LRR25, (1.1)].
* `Larsson2025Numeraire.maxDescriptionGain μ Q P S`: the maximum description gain
  `H(Q ∣ p ⇝ S) = sup_{p' ∈ S} E_Q[log (p' / p)]` of switching from `P` to another element of `S`,
  `+∞` unless `Q ≪ P` [LRR25, §4.2].
* `Larsson2025Numeraire.renyiDivAC α Q P`: the Rényi divergence
  `R_α(Q ∣ P) = (α - 1)⁻¹ log E_Q[(dP^a/dQ)^(1 - α)]` of [LRR25, §6].

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Larsson2025Numeraire

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The ratio `x / y` of `[0, ∞]`-valued quantities with the conventions of [LRR25, (1.1)]: it is
the division of `ℝ≥0∞`, in which `x / ∞ = 0` and `∞ / x = ∞` for finite `x`, except that
`∞ / ∞ = 1`. -/
noncomputable def ratio (x y : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ∞ ∧ y = ∞ then 1 else x / y

/-- The **maximum description gain** [LRR25, §4.2] of switching from `P` to some other element of
`S`, for measures with densities with respect to a reference measure `μ`:
`H(Q ∣ p ⇝ S) = sup_{p' ∈ S} E_Q[log (p' / p)]` when `Q` is absolutely continuous with respect to
`P`, and `+∞` otherwise. -/
noncomputable def maxDescriptionGain (μ Q P : Measure Ω) (S : Set (Measure Ω)) : EReal :=
  open scoped Classical in
  if Q ≪ P then ⨆ P' ∈ S, ∫ᵉ ω, ENNReal.log (P'.rnDeriv μ ω / P.rnDeriv μ ω) ∂Q else ⊤

/-- The **Rényi divergence** of order `α` of `Q` from `P` as in [LRR25, §6]:
`R_α(Q ∣ P) = (α - 1)⁻¹ log E_Q[(dP^a/dQ)^(1 - α)]`, with `P^a` the absolutely continuous part of
`P` with respect to `Q`, whose density is `P.rnDeriv Q`. -/
noncomputable def renyiDivAC (α : ℝ) (Q P : Measure Ω) : EReal :=
  (((α - 1)⁻¹ : ℝ) : EReal) * ENNReal.log (∫⁻ ω, P.rnDeriv Q ω ^ (1 - α) ∂Q)

end Larsson2025Numeraire
