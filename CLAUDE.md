# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What this is

A Rocq encoding of *MiniLang*, a small language of numbers and strings, with machine-checked proofs of type safety (preservation and progress). It is a companion to twelf_tutorial, meant for learning Rocq by comparing each file with its Twelf counterpart. The language is defined in the paper (rules T.1–T.6 and D.1–D.8); `len` is an extra operation from the Twelf encoding.

## Related repositories

This repo is self-contained: everything needed to build, check, and change it is here. Look at the other repos only for the purposes below, and read them from their local clones (all under `~/Documents/mywork/repos/` on the maintainer's machine; other users may not have them, so fetch a file from GitHub if needed):

- **twelf_tutorial** (github.com/jgaltidor/twelf_tutorial): the Twelf encoding this one follows. Each file's comments name its Twelf counterpart (`syntax.elf`, `preservation.elf`, ...); read it when writing or checking those comparisons.
- **typetheory_paper** (github.com/jgaltidor/typetheory_paper): the paper that defines MiniLang. Rules T.1–T.6 are in `figures/type_rules.tex`, D.1–D.8 in `figures/eval_rules.tex`.
- **minilang_lean** (github.com/jgaltidor/minilang_lean): the same encoding in Lean 4.

The three encodings are kept parallel: same rules, same proof structure, same examples, unless a difference is the point (and then a comment says so). Work on this repo alone; if a change here alters MiniLang itself (its rules, the proof structure, the examples or the exercise), don't edit the other repos, but tell the user which of them need a matching change.

## Checking the proofs

`./check.sh` compiles every file in `_CoqProject` (via `make`) and then runs `Print Assumptions` on every `Lemma`, `Theorem` and `Example` in `theories/`, `examples/` and the exercise solution, failing unless each is "Closed under the global context". The exercise starter is compiled but deliberately left `Admitted`. Rocq isn't installed on the host; there, use the pinned image (inside the devcontainer, `rocq` is on the `PATH`, so run `./check.sh` directly):

```sh
docker build --platform linux/amd64 --target check -t minilang-rocq .
docker run --rm --platform linux/amd64 -v "$PWD":/workdir minilang-rocq   # runs ./check.sh
```

`Dockerfile` has two stages: `check` (the official `rocq/rocq-prover:9.3.1` image, digest-pinned, plus `memprof-limits`; used by CI and the README) and `dev` (adds `vsrocq-language-server` via opam; used by the devcontainer, slow to build under emulation). `memprof-limits` is an optional dependency of `rocq-runtime` and a required one of the language server, so installing it recompiles Rocq; doing that in `check` (without `opam update`, so Rocq stays at the pinned version) gives both stages the same Rocq build, and each accepts the other's `.vo` files. In `dev`, a `sha256sum` test of `Prelude.vo` fails the build if installing the language server recompiles Rocq anyway. The devcontainer puts opam's `bin` on `PATH` through `remoteEnv` (the image only adds it in login shells) and runs `make clean && make` in `postCreateCommand` (beside the Claude Code install, so either can fail alone), so files open compiled. The image is `linux/amd64` only and runs as user `rocq` (uid 1000), so CI does `chmod -R a+w .` before mounting the checkout. `Makefile` wraps `rocq makefile`. The build should produce no warnings.

The README's Quick start quotes `check.sh`'s success line ("24 results checked") and the error from deleting the `step_letV` case of `preservation` (at `theories/Preservation.v` line 183 in the edited file). If a change alters them, regenerate them with the image (on a scratch copy for the broken proof) rather than editing by hand.

## Layout and conventions

- `_CoqProject` maps `theories/` to `MiniLang`, `examples/` to `MiniLang.Examples`, and `exercises/numsubtype/` to `NumSubtype`, and lists files in dependency order: `Syntax` → `Typing` → `Evaluation` → `Preservation` → `Progress`. The exercise is self-contained (it declares its own `typ`, `has_type`), like the Twelf one.
- Variables are names (`string`), not HOAS: Rocq rejects `exp -> exp` arguments. `subst` is not capture-avoiding and is only correct for closed `v`; that's enough because `step_letV` substitutes only values. Preservation therefore needs `weakening` (via `includedin`) and `substitution`; progress needs canonical forms. Comments in each file explain what Twelf does instead; keep those comparisons accurate when editing.
- `of` is a Rocq keyword, hence `has_type`. MiniLang's types are `num`/`str` (the paper's names; `string` would clash with Rocq's). Numbers are `nat`, strings `list char` with constructors `a`, `b`, `c`.
- Rule names mirror Twelf (`of/add` → `of_add`, `step/letV` → `step_letV`); each rule has a comment with its paper label. Proofs mirror the Twelf case structure, with a comment per case naming the Twelf clause or factoring lemma it corresponds to. Prefer explicit, readable tactic scripts over heavy automation: this is teaching material.
- The primitive operations stay relations (`cadd`, `ccat`, `clen`) with `*_total` lemmas, to match Twelf, even though Rocq functions would be simpler; a comment says so.
- `docs/stepping-through-proofs.md` explains stepping through proofs in VsRocq (in and outside the devcontainer), CoqIDE and Proof General. Its button/key table comes from VsRocq v2.6.1's `client/package.json` and its animations link to that tag's `gif/`; recheck both if VsRocq changes them. `docs/images/codicons/` holds VS Code's Codicons (CC BY 4.0, recoloured grey; attribution in its README).
- `tools/proof-states.sh FILE [NAME]` prints the proof state after each line of a proof (it appends `Redirect "L<line>" Show.` to each proof line of a temporary copy that ends in a period, optionally followed by a one-line comment, so error line numbers stay right; on a one-line proof such as `Proof. apply of_str. Qed.` it goes before `Qed.`; it passes `_CoqProject`'s `-Q`/`-R` and `-arg` options), using `rocq` or, without it, the `minilang-rocq` image. The `/walkthrough` skill (`.claude/skills/walkthrough/SKILL.md`) uses it to guide a learner through a proof with the real states, and, when `code` (VS Code's remote CLI, available in the devcontainer from the terminal and from the Claude Code panel) is available, runs `code -g FILE:LINE:COLUMN` to put the learner's cursor just after each step so that **Interpret to point** shows that state; README Quick start step 4 describes both. If a proof's text changes (line numbers, hypothesis names), nothing else needs updating: the skill reads states at run time. It writes locations as Markdown links (`[FILE:LINE](FILE#LLINE)`) when `CLAUDE_CODE_ENTRYPOINT` is `claude-vscode` (the Claude Code panel, which makes only those clickable) and as plain `FILE:LINE` otherwise (VS Code's terminal links those).
- Near the top, the README has a `> [!TIP]` box ("Learn with Claude: `/walkthrough`") so readers notice the walkthrough early; it links to the Quick start's walkthrough step through the `<a id="walkthrough">` anchor on that step. If the step's number, the devcontainer setup or the skill's behaviour changes, update both. The READMEs of typetheory_paper, typetheory_slides and twelf_slides also link to that anchor (`#walkthrough`), so don't rename it.
- For readers without Claude, `D2` in `examples/TestTyping.v` explains in comments how to read a tactic proof (backward, from the goal), giving the goal at each point, and `cadd_total` in `theories/Evaluation.v` (the first tactic proof in reading order) points to it and comments its steps the same way. The "How a tactic proof works" section of `docs/stepping-through-proofs.md` copies `D2` word for word; keep them in sync.
- `.vscode/tasks.json` defines the default build task "Rocq: check all proofs" with a problem matcher for Rocq's `File "...", line N, characters A-B:` / `Error: ...` lines.
- CI (`.github/workflows/check.yml`) runs `check.sh` in the `check` stage on every push and pull request, building the image with Buildx and caching its layers in the GitHub Actions cache (scope `check`) so Rocq is recompiled only when the Dockerfile changes or the cache is evicted, then checks that `tools/proof-states.sh` prints the `step_letV` goal of `preservation`; Dependabot bumps the SHA-pinned actions monthly.
