# Paper roadmap: The numeraire e-variable and reverse information projection

Paper: RemyDegenne/Larsson2025Numeraire · LMLExplore eed76f75487f · LMLRoadmaps 942eb2f42a39 · Refreshed 2026-12-03

## Items

| Id | Item | Tag | Link | Status | Files |
|---|---|---|---|---|---|
| R1 | The numeraire, its existence, uniqueness and log-optimality | exists | `ProbabilityTheory.exists_isNumeraire` | – | |
| R2 | The effective null, the reverse information projection and strong duality | exists | `ProbabilityTheory.maxUtility_eq_iInf_klIntegral_effectiveSet` | – | |
| R3 | Absolute continuity with respect to a null and the finiteness of e-variables | exists | `ProbabilityTheory.absolutelyContinuousSet_iff_forall_isEVar_ae_ne_top` | – | |
| R4 | The verification theorem: numeraires as likelihood ratios against the effective null | exists | `ProbabilityTheory.isNumeraire_iff_withDensity_inv_mem_effectiveSet` | – | |
| R5 | The numeraire of a generated null | exists | `ProbabilityTheory.isNumeraire_of_lintegral_div_le_one` | – | |
| R6 | The effective null of a dominated null and of a finite null | exists | `ProbabilityTheory.mem_effectiveSet_iff_rnDeriv_mem_closedSolidConvexHull` | – | |
| R7 | The dominated criterion `E_Q[p / p*] ≤ 1` for the numeraire | exists | `ProbabilityTheory.isNumeraire_div_rnDeriv_iff` | – | |
| R8 | The power-utility duality with Rényi divergences and its attainment | exists | `ProbabilityTheory.maxUtility_powerUtility_eq_iSup_renyiDiv` | – | |
| R9 | Log-optimal e-variables are numeraires, for any alternative and any expected logarithm | target | EValues 1.2 | PR #765 | `ForLMLExplore/EValues/Numeraire/LogOptimal.lean` |
| R10 | The dual characterizations of the reverse information projection, and the description-gain criterion | target | EValues 1.2 | todo | `ForLMLExplore/EValues/Numeraire/Duality.lean` |
| R11 | The reverse information projection of a point null | target | EValues 1.2 | PR #766 | `ForLMLExplore/EValues/Numeraire.lean` |
| R12 | Entropy minimizing and description-gain sequences converge to the reverse information projection | target | EValues 1.2 | todo | `ForLMLExplore/EValues/Numeraire/EntropyMinimizing.lean` |
| R13 | Uniqueness of the power-utility maximizer and of the reverse Rényi projection | target | EValues 1.3 | proved | `ForLMLExplore/EValues/Utility/Power.lean`, `ForLMLExplore/MeasureTheory/Measure/Decomposition/RadonNikodym.lean` |
| R14 | E-variables are bounded in probability exactly when they are almost surely finite | staged | S1 | proved | `ForLMLExplore/EValues/Numeraire/BoundedInProbability.lean` |
| R15 | The numeraire under the conditional alternative and the general duality | staged | S2 | proved | `ForLMLExplore/EValues/Numeraire/Duality.lean` |
| R16 | Upper envelopes of the densities of the null bound those of the effective null | staged | S3 | proved | `ForLMLExplore/EValues/EffectiveSet/Dominated.lean` |
| R17 | The ratio convention of the paper, the paper-local divergences, Definition 2.1 and Lemma 2.3 | paper | | proved | `LRR2025/Defs.lean`, `LRR2025/Definition2_1.lean`, `LRR2025/Lemma2_3.lean` |

## Notes

- R1: Statlib's `EValues/Numeraire.lean` and `EValues/NumeraireExistence.lean` (Lemmas 2.8–2.10 of
  [LRR25]: `MeasureTheory.komlos_ennreal`, `IsEVarClass.exists_max_eintegral_utility`).
- R2: Statlib's `EValues/RIPr.lean`: `effectiveSet`, `ripr`, `ripr_mem_effectiveSet`,
  `maxUtility_eq_klIntegral_ripr`.
- R4: LMLExplore's `EValues/Numeraire.lean`: also `isNumeraire_iff_exists_ae_eq_rnDeriv`,
  `IsNumeraire.lintegral_ripr_eq_one`, `IsNumeraire.eq_withDensity_inv_of_le`,
  `isNumeraire_piecewise_rnDeriv_cond` (the numeraire of Corollary 3.15).
- R6: LMLExplore's `EValues/EffectiveSet/Dominated.lean`: also `mem_effectiveSet_range_iff`,
  `effectiveSet_range_inter_eq_convexHull` (Corollary 4.6).
- R8: LMLExplore's `EValues/Utility/Power.lean`, with Statlib's `renyiDiv`, normalized differently
  from the paper's `R_α`.
- R9: EValues 1.2, its last-but-one bullet, asks for the case of a finite largest e-power, which
  LMLExplore has (`IsEVar.isNumeraire_of_maxEPower_le`); Proposition 2.4 needs any `Q` and a
  possibly infinite e-power. The library form avoids the paper's `∞ / ∞ = 1`: log-optimality on
  `{X < ∞}`, `∫ᵉ ω in {X < ∞}, log (Y / X) ∂Q ≤ 0` for every e-variable `Y`. PR #765 ports it
  with other names for the helpers: `eq_of_midpoint_div_mul_midpoint_div_eq_one` becomes the iff
  `ENNReal.midpoint_div_mul_midpoint_div_eq_one_iff`, `eintegral_ne_bot_of_ae_ge` becomes
  `MeasureTheory.bot_lt_eintegral_of_le` and `setEIntegral_ne_top_log_div` becomes
  `MeasureTheory.setEIntegral_log_eq_eintegral_log_piecewise`. It leaves out
  `IsEVar.ite_eq_top`, which `LRR2025/Definition2_1.lean` and `LRR2025/Proposition2_4.lean` use
  and the bump keeps local, and `ENNReal.one_le_ite_midpoint_div_mul_ite_midpoint_div`, whose only
  use the port proves through the finite case.
- R10: needed by Theorem 4.7 and Corollary 4.10 (EValues 1.2, first and second bullets): for
  `Q ≪ S`, a member `R` of the effective null equivalent to `Q` is `ripr Q S` iff
  `∫⁻ dP/dR ∂Q ≤ 1` for every member `P` of the effective null, iff the logarithmic form holds, and
  with a reference measure iff the description-gain form (4.4) holds for the members of `S`. The
  dual characterizations are proved, `ProbabilityTheory.tfae_eq_ripr`, for a null of measures of
  mass at most one and without assuming `Q ≪ S`, which follows; the converse goes through the
  midpoint of `R` and `ripr Q S` (`eq_of_eintegral_log_rnDeriv_midpoint_nonpos`, with R9's
  inequality of arithmetic and geometric means) instead of the limit `t → 0`. The description-gain
  form (4.4), blueprint `lem:desc-gain`, remains.
- R11: EValues 1.2 derives [LRR25, Corollary 3.15] for the numeraire; the reverse information
  projection is `Q Nᶜ • Q.withDensity (P₀.rnDeriv Q)`, which corrects the corollary (erratum E1).
  PR #766 ports `ProbabilityTheory.ripr_singleton_eq_smul_withDensity`, the whole file, and
  derives LMLExplore's `ripr_singleton_eq` from it as the case `N = ∅`.
- R12: EValues 1.2, second bullet: at the generality it states, a convex null dominated by a
  probability measure, with the description gain of Corollary 4.10 and the `L¹(Q)` convergence of
  log-densities.
- R13: EValues 1.3, first bullet, asks for the duality and the attainment; the port adds the
  uniqueness of both optimizers and the formula (6.4). It writes the affinity under `Q`,
  `∫⁻ (dP/dQ) ^ (1 - γ⁻¹) ∂Q`, through `MeasureTheory.Measure.lintegral_rpow_rnDeriv_symm`, the
  `ℝ≥0∞` form of Statlib's `integral_rpow_rnDeriv_symm`, which belongs next to LMLExplore's
  `Measure.lintegral_rpow_rnDeriv_withDensity`; the densities use LMLExplore's form
  `c⁻¹ * Y ^ (-γ)`. The uniqueness of the reverse Rényi projection holds in any convex set of finite
  measures absolutely continuous with respect to `Q`.
- R15: proved for any finite `Q`, in `Duality.lean` (`IsNumeraire.cond_ne_top`,
  `IsNumeraire.ripr_cond_ne_top`, `IsNumeraire.ripr_eq_smul`, `IsNumeraire.tfae_eq_ripr`); it uses
  R10's `tfae_eq_ripr` and R9's `IsNumeraire.restrict_ne_top`, so it ports after them.
- R16: proved directly with the e-variable `1_B / (μ B f)`, not through Lemma 4.5 of [LRR25];
  the members of the null need only be σ-finite.

## Proposed targets

### S1. Bounded e-variables in probability

For any null `S` and any measure `Q`, the e-variables for `S` are bounded in probability under `Q`
(`⨆ X, Q {a < X} → 0` as `a → ∞`) exactly when every e-variable is `Q`-almost surely finite,
exactly when `Q ≪ S` [LRR25, Theorem 2.6]. With a finite numeraire `X*`,
`Q(X > a) ≤ 1/b + Q(X* > a/b)` uniformly in the e-variable `X`.

### S2. The conditional numeraire and the general duality

For any null and any probability measure `Q`, with `X*` the numeraire and `λ* = Q(X* < ∞) > 0`,
`X*` is the numeraire under `Q(· ∣ X* < ∞)`, whose reverse information projection is
`ripr Q S / λ*`; the reverse information projection is equivalent to `Q` on `{X* < ∞}` and lies in
`λ* • effectiveSet S`, and it is characterized by the dual conditions restricted to `{X* < ∞}`
[LRR25, Theorem 3.13].

### S3. Upper envelopes and the effective null

For a null dominated by a σ-finite measure `μ` and a measurable `f` that is `μ`-almost everywhere
at least the density of every member, `f` is `μ`-almost everywhere at least the density of every
member of the effective null [LRR25, Lemma 7.1]. With the maximum likelihood, the numeraire
dominates the universal inference e-variable [WRB20], which is then inadmissible.
