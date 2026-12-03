# Blueprint outline: Larsson, Ramdas and Ruf, *The numeraire e-variable and reverse information projection*

Source: `source/arXiv-2402.18810v4/numeraire.tex` (arXiv v4, 3 February 2025, the Annals of
Statistics version). Key `[LRR25]`. Numbering: one counter per section shared by all environments
(Definition 2.1, Example 2.2, Lemma 2.3, Proposition 2.4, ...); equations by section, (1.1) to
(6.4).

## Scope

The main text, Sections 2 to 7, with every numbered proposition, theorem, corollary and lemma as a
headline result, except Lemmas 2.7–2.10, which are the steps of the proof of Theorem 2.6 and which
Statlib already proves (Lemma 2.7 is one implication of Theorem 2.6, stated there). The worked
examples of Section 5 and the numbered examples (2.2, 3.12, 4.3, 4.4, 4.9) are blueprint items, not
headline results. Appendix A (the generalized Lebesgue decomposition) is used only inside proofs that
Statlib and LMLExplore already formalize, and Appendix B is a table: neither is formalized.

## Modelling

- **Statlib's and LMLExplore's definitions throughout.** E-variables `IsEVar X S` (Statlib), the
  numeraire `IsNumeraire X S Q` (Statlib: the first-order condition of the expected logarithm),
  the effective null `effectiveSet S` [LRR25, Definition 3.1], the reverse information projection
  `ripr Q S = Q.withDensity (numeraire Q S)⁻¹` [LRR25, Definition 3.4], the relative entropy
  `klIntegral Q P` (`H(Q ∣ P)` of (3.1): `∞` unless `Q ≪ P`), `Q ≪ 𝒫` as LMLExplore's
  `Q.AbsolutelyContinuousSet S`, the closed solid convex hull of densities
  `closedSolidConvexHull μ`, the power utility `powerUtility γ` (LMLExplore).
- **The null** is a set `S` of probability measures (`∀ P ∈ S, IsProbabilityMeasure P`), the
  alternative `Q` a probability measure.
- **Ratios.** The paper's convention (1.1) sets `∞ / ∞ = 1`; `ℝ≥0∞` sets `∞ / ∞ = 0`. The two
  differ exactly where the numeraire is infinite, which matters for Definition 2.1 and
  Proposition 2.4. With `∞ / ∞ = 0`, log-optimality holds trivially when `Q(X* = ∞) > 0`: on
  `{0, 1, 2}` with `S = {δ₀, δ₂}` and `Q = (δ₁ + δ₂)/2`, the e-variable `X = (1, ∞, 1/2)` has
  `log (Y / X) = -∞` at `1` for every `Y`, so it would be log-optimal, but the numeraire is
  `(1, ∞, 1)`. The paper-local `Larsson2025Numeraire.ratio` implements (1.1).
- **Paper-local divergences.** `maxDescriptionGain μ Q P S` (Corollary 4.10, with densities with
  respect to `μ`) and `renyiDivAC α Q P` (Section 6, `(α - 1)⁻¹ log E_Q[(dP^a/dQ)^(1 - α)]`), as the
  paper defines them; Statlib's `renyiDiv` is normalized differently.
- **Expected logarithms** are the extended integrals `∫ᵉ`, `-∞` when the negative part is not
  integrable: the paper's convention after (3.3).
- **Absolutely continuous parts.** `dP^a/dP*` is `P.rnDeriv P*`, the density of the part of `P`
  absolutely continuous with respect to `P*`; for `P*` equivalent to `Q` (or on the set where it
  is) this is the paper's `P^a`.

## Part I: the paper (`Larsson2025Numeraire/LRR2025/`, namespace `Larsson2025Numeraire`)

### Chapter "The numeraire e-variable" (Section 2) — `chapters/numeraire.tex`

- `def:ratio` (1.1): `ratio`. `Defs.lean`.
- `def:2.1` Definition 2.1, `definition_2_1_iff`: Statlib's `IsNumeraire` is the paper's
  numeraire. Uses `isNumeraire_iff` (Statlib).
- `lem:2.3` Lemma 2.3, `lemma_2_3`.
- `prop:2.4` Proposition 2.4, `proposition_2_4`, `proposition_2_4_ae_eq`. Uses `lem:logopt`.
- `thm:2.6` Theorem 2.6, `theorem_2_6_exists` (Statlib's `exists_isNumeraire`), `theorem_2_6_tfae`.
  Uses `absolutelyContinuousSet_iff_forall_isEVar_ae_ne_top` (LMLExplore), `lem:bdd-prob`.
- `lem:2.8`, `lem:2.9`, `lem:2.10`: Statlib's `komlos_ennreal`,
  `IsEVarClass.exists_max_eintegral_utility`, `exists_isNumeraire` (secondary, exist).

### Chapter "Duality and reverse information projection" (Section 3) — `chapters/duality.tex`

- `def:3.1`, `def:3.4`: `effectiveSet`, `ripr` (Statlib).
- `lem:3.3` Lemma 3.3, `lemma_3_3`. Uses `ripr_mem_effectiveSet` (Statlib), `IsNumeraire.ripr_eq`
  (LMLExplore).
- `thm:3.6` Theorem 3.6, `theorem_3_6_tfae`, `theorem_3_6_duality`. Uses `lem:ripr-dual`,
  `maxUtility_eq_iInf_klIntegral_effectiveSet`, `maxUtility_eq_klIntegral_ripr` (Statlib).
- `ex:3.12` Example 3.12 (the effective null of a simple null), secondary.
- `thm:3.13` Theorem 3.13, `theorem_3_13_ripr`, `theorem_3_13_tfae`, `theorem_3_13_duality`,
  `theorem_3_13_cond`. Uses `thm:3.6`, `lem:cond-numeraire`.
- `cor:3.15` Corollary 3.15, `corollary_3_15`, corrected (erratum E1). Uses
  `isNumeraire_piecewise_rnDeriv_cond` (LMLExplore), `lem:point-ripr`.

### Chapter "Finding the numeraire" (Section 4) — `chapters/verification.tex`

- `thm:4.1` Theorem 4.1: `theorem_4_1_iff`, `theorem_4_1_rnDeriv`, `theorem_4_1_lintegral`,
  `theorem_4_1_maximal`. Use LMLExplore's `isNumeraire_iff_withDensity_inv_mem_effectiveSet`,
  `isNumeraire_iff_exists_ae_eq_rnDeriv`, `IsNumeraire.lintegral_ripr_eq_one`,
  `IsNumeraire.eq_withDensity_inv_of_le`.
- `cor:4.2` Corollary 4.2, `corollary_4_2`. Uses `isNumeraire_of_lintegral_div_le_one`,
  `ripr_mem_of_lintegral_div_le_one`.
- `ex:4.3`, `ex:4.4`: secondary.
- `lem:4.5` Lemma 4.5, `lemma_4_5`. Uses `mem_effectiveSet_iff_rnDeriv_mem_closedSolidConvexHull`.
- `cor:4.6` Corollary 4.6, `corollary_4_6`, `corollary_4_6_inter_isProbabilityMeasure`. Uses
  `mem_effectiveSet_range_iff`, `effectiveSet_range_inter_eq_convexHull`.
- `thm:4.7` Theorem 4.7, `theorem_4_7`. Uses `isNumeraire_div_rnDeriv_iff`, `lem:desc-gain-cond`.
- `ex:4.9`: secondary.
- `cor:4.10` Corollary 4.10, `corollary_4_10` (`maxDescriptionGain`). Uses `lem:entropy-min`.
- `cor:4.11` Corollary 4.11: `corollary_4_11`, `corollary_4_11_of_eq`,
  `corollary_4_11_klIntegral`. Uses `lem:entropy-min`.

### Chapter "Examples" (Section 5) — `chapters/examples.tex`

Secondary items: the parametric null (two Gaussians, Cauchy alternative), bounded mean
(LMLExplore's `meanLeNull`, `klInf_meanLeNull`), sub-Gaussian with nonpositive mean
(`oneSidedSubgaussianNull`), symmetric laws (`invariantLaws`, `isEVar_invariantLaws_iff`), the
one-dimensional exponential family.

### Chapter "Beyond the logarithm, universal inference" (Sections 6–7) — `chapters/renyi.tex`

- `def:renyi`: `renyiDivAC`.
- `thm:6.1` Theorem 6.1: `theorem_6_1_duality`, `theorem_6_1_exists`, `theorem_6_1_ae_eq`,
  `theorem_6_1_eq`, `theorem_6_1_formula`. Uses LMLExplore's `Utility/Power.lean`, `lem:renyi-unique`.
- `lem:7.1` Lemma 7.1, `lemma_7_1`. Uses `lem:envelope`.

## Part II: prerequisites (`Larsson2025Numeraire/ForLMLExplore/`, LMLExplore's layout)

- `lem:logopt` (`ForLMLExplore/EValues/Numeraire/LogOptimal.lean`): for any `Q`, an e-variable `X`,
  `Q`-almost surely positive, is a numeraire iff `∫ᵉ log (Y / X) ≤ 0` over `{X < ∞}` for every
  e-variable `Y` (the form of Proposition 2.4 with the division of `ℝ≥0∞`); log-optimal e-variables
  are unique. Target EValues 1.2 (log-optimal bullet, generalized to infinite e-power).
- `lem:bdd-prob` (`ForLMLExplore/EValues/Numeraire.lean`): the e-variables are bounded in
  probability under `Q` iff `Q ≪ S`, through the finite numeraire. Staged.
- `lem:ripr-dual` (`ForLMLExplore/EValues/Numeraire/Duality.lean`): for `Q ≪ S`, a member `R` of
  the effective null equivalent to `Q` is `ripr Q S` iff `E_Q[dP/dR] ≤ 1` for every member `P`, iff
  `E_Q[log dP/dR] ≤ 0` for every member `P`; the description-gain form (4.4) under a reference
  measure. Target EValues 1.2.
- `lem:cond-numeraire` (same file): the numeraire under `Q(· ∣ X* < ∞)` and the general duality
  of Theorem 3.13. Staged.
- `lem:point-ripr` (`ForLMLExplore/EValues/Numeraire.lean`): the reverse information projection of
  a point null, `Q(Nᶜ) • Q.withDensity (P₀.rnDeriv Q)`. Target EValues 1.2.
- `lem:entropy-min` (`ForLMLExplore/EValues/Numeraire/EntropyMinimizing.lean`): the inequality
  `(|log t| ∧ |log t|²)/9 ≤ log((2 + t + t⁻¹)/4)`, the `L¹(Q)` Cauchy bound by description gains,
  Corollaries 4.10 and 4.11. Target EValues 1.2.
- `lem:renyi-unique` (`ForLMLExplore/EValues/Utility/Power.lean`): uniqueness of the maximizer of
  the expected power utility and of the reverse Rényi projection, and (6.4). Target EValues 1.3.
- `lem:envelope` (`ForLMLExplore/EValues/EffectiveSet/Dominated.lean`): an upper envelope of the
  densities of the null is one of the densities of the effective null. Staged.
