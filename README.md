# Larsson2025Numeraire

A Lean 4 formalization of *The numeraire e-variable and reverse information projection* (Martin
Larsson, Aaditya Ramdas and Johannes Ruf, Annals of Statistics 53 (2025),
[arXiv:2402.18810](https://arxiv.org/abs/2402.18810)), on top of
[LMLExplore](https://github.com/LeanMachineLearning/LMLExplore), and so of
[LML](https://github.com/LeanMachineLearning/LML), [Tau Ceti](https://github.com/TauCetiProject/TauCeti)
and [Mathlib](https://github.com/leanprover-community/mathlib4). Made from
[lml-paper-template](https://github.com/LeanMachineLearning/lml-paper-template).

It covers the main text, Sections 2 to 7: the numeraire e-variable, which exists and is
log-optimal with no assumption on the null or the alternative (Proposition 2.4, Theorem 2.6), its
duality with the reverse information projection (Theorems 3.6, 3.13), the verification theorems
and the reference-measure criteria (Theorems 4.1, 4.7, Corollaries 4.2, 4.6, 4.10, 4.11), the
reverse Rényi projection (Theorem 6.1) and the inadmissibility of universal inference (Lemma 7.1),
and the examples of Sections 3 to 5. Statlib and LMLExplore's e-values library already contain much of
it.

- Website: https://RemyDegenne.github.io/Larsson2025Numeraire/, with the blueprint, the referee site and the
  literature links (which declarations formalize which results of the paper). CI builds it on each
  push to `main`. `scripts/formalize.sh` also commits the literature links, as
  `literature/annotations.jsonl`, when the paper is formalized and after the final bump.
- The paper: `source/`. Errors found in it, with their corrections: `notes/paper-errata.md`.
- The paper's results: `Larsson2025Numeraire/LRR2025/`, one file per result, listed with their status in
  `formalization.yaml`; comparator challenges in `comparator/`.
- Library-shaped material: `Larsson2025Numeraire/ForLMLExplore/`, which Tau Ceti workers port to LMLExplore;
  `PAPER_ROADMAP.md` says where each item goes.

## Building

```bash
scripts/build.sh
```

The script fetches Mathlib's and Tau Ceti's prebuilt files, then runs `lake build`; its arguments go
to `lake build`.

## Working on it

The workflow is the `formalize-paper` skill of the `lml` Claude Code plugin
([lml-claude](https://github.com/LeanMachineLearning/lml-claude)). Phase 1 (outline, blueprint,
statements) is done in a Claude Code session. After it, `scripts/formalize.sh`, in a terminal or
tmux, proves the rest and sends the reusable parts to LMLExplore, with one agent or, as the end of
phase 1 chose (`--agents N` changes it), several agents on independent areas of the blueprint, each
in its own worktree under `.tauceti/slots/`. `scripts/formalize.sh ui` follows it in the browser,
during a run or after it: the rounds and their slots, the commits, the pull requests to LMLExplore,
the Tau Ceti workers and the costs, on one timeline.
