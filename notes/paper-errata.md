# Errata of *The numeraire e-variable and reverse information projection*

Errors found in M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse
information projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4, while formalizing it, with
their corrections. Each entry gives where the error is (the revision of the paper, the result, the
page or equation), the error, the correction, the declarations that state the corrected form, the
kind of error and when it was found. Entries are numbered `E1`, `E2`, … and never renumbered.

## E1. Corollary 3.15: the reverse information projection of a point null misses a factor `Q(Nᶜ)`

- **Where:** arXiv:2402.18810v4, Section 3, Corollary 3.15 and its proof.
- **Error:** for a point null `{P₀}` and a `P₀`-null set `N` off which `Q` is absolutely continuous
  with respect to `P₀`, the corollary states that the reverse information projection is `P₀^a`, the
  part of `P₀` absolutely continuous with respect to `Q`, and the proof says that
  `1/X* = dP₀^a/dQ` up to `Q`-null sets. With the numeraire `X* = ∞ 𝟙_N + (dQ*/dP₀) 𝟙_{Nᶜ}` of the
  corollary, `Q* = Q(· ∣ Nᶜ)`, one has `dQ*/dP₀ = Q(Nᶜ)⁻¹ dQ/dP₀` on `Nᶜ`, so
  `1/X* = Q(Nᶜ) dP₀^a/dQ` there (and `0` on `N`).
- **Correction:** the reverse information projection is `Q(Nᶜ) P₀^a`. Both agree when `Q(N) = 0`.
  Example: on `{0, 1}`, `P₀ = δ₀`, `Q = (δ₀ + δ₁)/2`, `N = {1}`: the numeraire is `(1, ∞)`, so
  `P* = δ₀/2`, while `P₀^a = δ₀`. The corrected form agrees with Theorem 3.13, by which the
  reverse information projection belongs to `λ* 𝒫_eff` with `λ* = Q(X* < ∞) = Q(Nᶜ)`. The numeraire
  stated in the corollary is correct.
- **Lean:** `Larsson2025Numeraire.corollary_3_15` states the corrected form,
  `ripr Q {P₀} = Q Nᶜ • Q.withDensity (P₀.rnDeriv Q)`, and proves it through
  `ProbabilityTheory.ripr_singleton_eq_smul_withDensity`, for any finite `Q`.
- **Kind:** wrong constant.
- **Found:** phase-1 statement check, 2026-12-03.
