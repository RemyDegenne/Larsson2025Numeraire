# Comparator setup

Machine-checkable verification, with comparator (Lean's `lake comparator`, formerly
[leanprover/comparator](https://github.com/leanprover/comparator)),
that this repository proves the headline results claimed in [`formalization.yaml`](../formalization.yaml)
without having to read or trust the Lean development in `Larsson2025Numeraire/`.

**Status.** Phase 1 (2026-12-03): 33 challenges, generated against LMLExplore `eed76f75487f`;
13 are proved in the project (those that follow from Statlib and LMLExplore), 20 are `sorry`.
`scripts/comparator-verify.sh` has not been run yet.

Each challenge is one file that imports modules of LMLExplore, LML, Tau Ceti and Mathlib only (those
the project uses), no project modules and no sibling helpers.

## The trust story

For each headline theorem `Larsson2025Numeraire.<name>` there is a challenge file `Challenge_<name>.lean` and a
config `<name>.json`; the list is `targets.txt`:

| paper result | challenge(s) |
|---|---|
| Definition 2.1 (Statlib's numeraire is the paper's) | `definition_2_1_iff` |
| Lemma 2.3 (numeraires of larger nulls) | `lemma_2_3` |
| Proposition 2.4 (numeraire iff log-optimal) | `proposition_2_4` |
| Proposition 2.4 (uniqueness) | `proposition_2_4_ae_eq` |
| Theorem 2.6 (existence) | `theorem_2_6_exists` |
| Theorem 2.6 (finite numeraire, `Q ≪ 𝒫`, boundedness in probability) | `theorem_2_6_tfae` |
| Lemma 3.3 (the RIPr is in the effective null) | `lemma_3_3` |
| Theorem 3.6 (characterization of the RIPr) | `theorem_3_6_tfae` |
| Theorem 3.6 (strong duality (3.3)) | `theorem_3_6_duality` |
| Theorem 3.13 (the RIPr in general, (3.6)) | `theorem_3_13_ripr` |
| Theorem 3.13 (characterization) | `theorem_3_13_tfae` |
| Theorem 3.13 (strong duality) | `theorem_3_13_duality` |
| Theorem 3.13 (conditional alternative, (3.7)) | `theorem_3_13_cond` |
| Corollary 3.15 (point null; corrected, erratum E1) | `corollary_3_15` |
| Theorem 4.1 (verification) | `theorem_4_1_iff` |
| Theorem 4.1 (the numeraire is the only likelihood ratio) | `theorem_4_1_rnDeriv` |
| Theorem 4.1 (`E_{P*}[X*] = 1`) | `theorem_4_1_lintegral` |
| Theorem 4.1 (maximality of the RIPr) | `theorem_4_1_maximal` |
| Corollary 4.2 (generated nulls) | `corollary_4_2` |
| Lemma 4.5 (the effective null of a dominated null) | `lemma_4_5` |
| Corollary 4.6 (finite nulls) | `corollary_4_6` |
| Corollary 4.6 (its probability measures are the convex hull) | `corollary_4_6_inter_isProbabilityMeasure` |
| Theorem 4.7 (criteria (4.3) and (4.4)) | `theorem_4_7` |
| Corollary 4.10 (vanishing description gain) | `corollary_4_10` |
| Corollary 4.11 (entropy minimizing sequences) | `corollary_4_11` |
| Corollary 4.11 (a minimizer is the RIPr) | `corollary_4_11_of_eq` |
| Corollary 4.11 (the infimum is `H(Q ∣ p*)`) | `corollary_4_11_klIntegral` |
| Theorem 6.1 (duality (6.3)) | `theorem_6_1_duality` |
| Theorem 6.1 (attainment, (6.2)) | `theorem_6_1_exists` |
| Theorem 6.1 (uniqueness of the maximizer) | `theorem_6_1_ae_eq` |
| Theorem 6.1 (uniqueness of the minimizer) | `theorem_6_1_eq` |
| Theorem 6.1 (formula (6.4)) | `theorem_6_1_formula` |
| Lemma 7.1 (envelopes of the effective null) | `lemma_7_1` |

Each challenge states the theorem with `sorry`, with every definition of the project that the
statement rests on copied verbatim from its source by
[challenge-gen](https://github.com/LeanTrustBuilders/challenge-gen); the definitions of
LMLExplore, LML, Tau Ceti and Mathlib that it uses are imported. A reader checks the *statement*
(the challenge file) by hand and lets comparator check that the project proves exactly it, with
no axioms beyond `propext`, `Classical.choice` and `Quot.sound`, the proofs replayed through the
kernel. The config also lists the lemmas the definitions use, left `sorry` in the challenge and
proved by the project, and the theorems Lean makes of the proofs inside definitions.

## Regenerating and running

`scripts/make-challenges.py` regenerates every challenge and config from `targets.txt`;
`lake build Comparator` checks that they compile; `scripts/comparator-verify.sh [--insecure]`
runs comparator on every config (see the script header for the sandbox requirements).
