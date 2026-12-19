MiniLang in Rocq
================

This repository encodes *MiniLang*, a small language of numbers and strings,
in the [Rocq Prover][rocq] (formerly Coq), and proves its type safety
(preservation and progress). It is a companion to the Twelf tutorial:
the same language, the same rules, and the same proofs, so that you can learn
Rocq by comparing each file with its Twelf counterpart in
[twelf_tutorial][twelf_tutorial] and with the proofs on paper.

| Repository | Contents |
|---|---|
| [typetheory_paper][paper_repo] | The paper ([PDF][paper_pdf]). Sections 1–6 define MiniLang and prove its type safety on paper; section 7 is the Twelf tutorial. |
| [typetheory_slides][tt_slides_repo] | Slides for sections 1–6 of the paper ([PDF][tt_slides_pdf]). |
| [twelf_slides][twelf_slides_repo] | Slides for the Twelf tutorial ([PDF][twelf_slides_pdf]). |
| [twelf_tutorial][twelf_tutorial] | The Twelf encoding of MiniLang and its proofs. |
| minilang_rocq | **This repository**: the same encoding and proofs in Rocq. |
| [minilang_lean][minilang_lean] | The same encoding and proofs in Lean 4. |

New to type theory? Read sections 1–6 of [the paper][paper_pdf] first.
To check the proofs right away, jump to [Quick start](#quick-start).

> [!TIP]
> **Learn with Claude: `/walkthrough`.** If you use [Claude
> Code](https://claude.com/claude-code), Claude can take you through any proof
> here one step at a time: what each tactic does, the proof state before and
> after it, and why the step is there. In the devcontainer, it also moves your
> editor to each step, so you can see the same state in VS Code's goals panel.
> To start:
>
> 1. Clone this repository, open it in VS Code, and choose **Reopen in
>    Container** (you need Docker and the
>    [Dev Containers](https://marketplace.visualstudio.com/items?itemName=ms-vscode-remote.remote-containers)
>    extension).
> 2. Open Claude: click the Claude button in VS Code (the Claude Code panel),
>    or run `claude` in VS Code's terminal.
> 3. Type `/walkthrough preservation`, or just `/walkthrough` to choose.
>
> Details are in [step 4 of the Quick start](#walkthrough).

Contents
--------

### Rocq files
Read them in this order (the order of [`_CoqProject`](_CoqProject));
each depends on the ones before it.

| File | Contents | Twelf counterpart |
|---|---|---|
| [`theories/Syntax.v`](theories/Syntax.v) | Expressions `exp` and types `typ` | `syntax.elf` |
| [`theories/Typing.v`](theories/Typing.v) | Typing contexts and the typing rules `has_type G e T` (T.1–T.6, plus `len`) | `typing.elf` |
| [`theories/Evaluation.v`](theories/Evaluation.v) | The primitive operations `cadd`, `ccat`, `clen` and their `*_total` lemmas, values, substitution, and the evaluation rules `step` (D.1–D.8, plus `len`) | `evaluation.elf` |
| [`theories/Preservation.v`](theories/Preservation.v) | Weakening, the substitution lemma, and the preservation theorem | `preservation.elf` |
| [`theories/Progress.v`](theories/Progress.v) | Canonical forms and the progress theorem | `progress.elf` |
| [`examples/TestTyping.v`](examples/TestTyping.v) | Example typing derivations | `test_typing.elf` |
| [`examples/ProgressTesting.v`](examples/ProgressTesting.v) | Example evaluation steps and uses of progress | `progress_testing.elf` |
| [`examples/LetTesting.v`](examples/LetTesting.v) | Typing, substitution and evaluation of a `let` expression | `let_testing.elf` |

Rule names follow the Twelf files: Twelf's `of/add` is `of_add` here, and
`step/letV` is `step_letV`. Comments mark each rule with its label in the
paper (`T.4`, `D.8`, …).

### How the Rocq encoding differs from the Twelf one
Comments in each file point out the differences as they come up. In short:

* **Variables.** Twelf encodes `let` with higher-order abstract syntax:
  the body of a `let` is an LF function, so Twelf provides variables,
  substitution and the typing context. Rocq does not allow that encoding,
  so variables here are names (`var "x"`), substitution is a function
  (`subst`), and the typing judgment carries an explicit context `G`,
  as in the paper.
* **More lemmas.** As a result, preservation needs a substitution lemma,
  which in turn needs weakening. In Twelf, the `step/letV` case is one line.
  Progress needs canonical-forms lemmas, which Twelf's coverage checker
  handles implicitly.
* **No output factoring.** Twelf can't case-split on the result of an
  inductive call inside a clause, so `progress.elf` has helper lemmas
  (`progress-add`, …). In Rocq, the proof simply `destruct`s the induction
  hypotheses.
* **Theorems are propositions.** A Twelf proof is a relation that Twelf checks
  is a total function, and you can run it (`%solve`). A Rocq proof is checked
  by the kernel and states a `forall ... exists ...` directly, but you can't
  run a proof of a `Prop` to compute its answer.
* **Names.** `of` is a keyword in Rocq, so the typing judgment is `has_type`.
  The types are `num` and `str`, as in the paper (`syntax.elf` calls the
  second one `string`). Numbers are Rocq's `nat`, and strings are `list char`.

### Exercises
* [`exercises/numsubtype/`](exercises/numsubtype): the subtyping exercise from
  the "More Exercises" slide of [`twelf_slides.pdf`][twelf_slides_pdf]:
  add reflexive and transitive subtyping rules and a subsumption rule for a
  small language of numbers, then prove that `0` has type `num`.
  Start from [`NumSubtypeStarter.v`](exercises/numsubtype/NumSubtypeStarter.v)
  and replace its `Admitted`; a solution is in
  [`NumSubtypeSolution.v`](exercises/numsubtype/NumSubtypeSolution.v).
  It is self-contained and doesn't use the MiniLang files.

More things to try with the MiniLang files:
* Prove that evaluation is deterministic:
  `step e e1 -> step e e2 -> e1 = e2`. (You'll first need a lemma that values
  don't step.)
* Add a new expression form, such as a string-equality test. As in Twelf, this
  touches every layer: a constructor in `Syntax.v`, a typing rule, evaluation
  rules, and new cases in the preservation and progress proofs. Rocq reports
  each proof that no longer goes through.

Quick start
-----------
All you need is [Docker](https://docs.docker.com/get-docker/).
(To work in VS Code instead, see step 3; to have Claude guide you through a
proof, step 4.)

**1. Check every proof.**

```sh
git clone https://github.com/jgaltidor/minilang_rocq.git
cd minilang_rocq
docker build --platform linux/amd64 --target check -t minilang-rocq .
docker run --rm --platform linux/amd64 -v "$PWD":/workdir minilang-rocq
```

The last line printed should be

```
rocq-check: all files OK (24 results checked, none relies on an axiom or Admitted)
```

[`check.sh`](check.sh) compiles every file in `_CoqProject`, then runs
`Print Assumptions` on every `Lemma`, `Theorem` and `Example`. A result that
still depends on an `Admitted` lemma (or on an axiom) is not a proof, so the
script fails if it finds one. The exercise starter is the only exception: it
is compiled but meant to stay `Admitted` until you solve it.
If Rocq rejects anything, the script prints `rocq-check: FAILED` and exits
with status 1. After editing a `.v` file, rerun just the `docker run` line.

The first `docker build` takes several minutes, since it recompiles Rocq
(see [Running Rocq](#running-rocq)); later builds reuse Docker's cache.
The official Rocq images are `linux/amd64` only; on Apple Silicon, Docker
Desktop runs them under emulation.

**2. See Rocq reject a broken proof.** In
[`theories/Preservation.v`](theories/Preservation.v), delete the last case of
the proof of `preservation` (the two lines for `step_letV`, just before `Qed.`)
and rerun the `docker run` command. Rocq reports

```
File "./theories/Preservation.v", line 183, characters 0-4:
Error:  (in proof preservation): Attempt to save an incomplete proof
(there are remaining open goals).
...
rocq-check: FAILED
```

Unlike Twelf's coverage checker, Rocq doesn't name the missing case in the
error. To see it, step through the proof interactively (step 3, and
[Stepping through the proofs](docs/stepping-through-proofs.md#try-it-on-a-broken-proof)):
just before `Qed.`, the remaining goal is `has_type [] (subst x e1 e2) T2`.
Run `git checkout theories/Preservation.v` to restore the file.

**3. Use VS Code (optional).** With the
[Dev Containers](https://marketplace.visualstudio.com/items?itemName=ms-vscode-remote.remote-containers)
extension, open the folder and choose **Reopen in Container**.
The first time, this builds the image, including the VsRocq language
server, which takes a while (longer on Apple Silicon).

1. When the container is first created, it compiles every file (the terminal
   shows `make` running), so you can open files once that finishes. After
   editing a file, press <kbd>Cmd</kbd>/<kbd>Ctrl</kbd>+<kbd>Shift</kbd>+<kbd>B</kbd>
   to run the build task **Rocq: check all proofs**. It runs `check.sh`, which
   recompiles the files that later files import; errors appear in the
   Problems tab.
2. Open [`theories/Preservation.v`](theories/Preservation.v) and step
   through a proof with the down-arrow (**Step Forward**), up-arrow (**Step
   Backward**) and right-arrow (**Interpret to point**) buttons at the top
   right of the editor, or with <kbd>Alt</kbd>+<kbd>↓</kbd>/<kbd>↑</kbd>/<kbd>→</kbd>
   (<kbd>Ctrl</kbd>+<kbd>Option</kbd>+<kbd>↓</kbd>/<kbd>↑</kbd>/<kbd>→</kbd>
   on macOS). The goals panel shows the hypotheses and the goal at each step.
   [Stepping through the proofs](docs/stepping-through-proofs.md) explains
   the buttons, keys and settings, with pictures, and how to step through the
   proofs outside the devcontainer (VS Code, CoqIDE or Proof General).

VsRocq reads `_CoqProject` to find the logical names (`MiniLang`, …), and
loads the compiled `.vo` files of the files a file imports. If it reports that
it can't find a library, run the build task. If it reports that a compiled
library "makes inconsistent assumptions", the `.vo` files were built by a
different Rocq build: run `make clean`, then the build task.

<a id="walkthrough"></a>**4. Let Claude walk you through a proof (optional).** The repository
includes a [Claude Code](https://claude.com/claude-code) skill,
[`/walkthrough`](.claude/skills/walkthrough/SKILL.md), in which Claude guides
you through a proof one step at a time: the tactic, the proof state before
and after it, why the step is there, and which paper rule and Twelf clause it
corresponds to. It's easiest in the devcontainer (step 3), which installs
Claude Code and Rocq:

1. Open Claude in the container: click the Claude button in VS Code, which
   opens the Claude Code panel, or run `claude` in VS Code's terminal
   (<kbd>Ctrl</kbd>+<kbd>&#96;</kbd>). The first time, it asks you to log in;
   the login is kept in a Docker volume, so you won't be asked again when the
   container is rebuilt.
2. Type `/walkthrough` and Claude asks which proof you'd like and what you
   already know, or name a proof: `/walkthrough preservation`,
   `/walkthrough D2`. You can also just ask, say, "walk me through the proof
   of progress".
3. Say "next" to go on, or ask about anything along the way. At each step,
   Claude moves your editor's cursor to the end of the step (when it runs in
   VS Code) and tells you which button to press, usually → (**Interpret to
   point**) at the top right of the editor, so the goals panel shows the state
   it's explaining.

**What's clickable.** Locations that Claude writes, such as
`theories/Preservation.v:156`, are links: click one in the Claude Code panel,
or <kbd>Ctrl</kbd>+click it (<kbd>Cmd</kbd>+click on a Mac) in the terminal,
to open the file at that line, for example to go back to an earlier step.
Claude moves your cursor without asking; tell it if you'd rather it didn't.
Buttons it names, such as →, are at the top right of the editor, not in
Claude's output.

Outside the devcontainer, you need Claude Code and the `minilang-rocq` image
from step 1 (or Rocq itself); run `claude` in the repository's folder.

Claude gets the proof states from Rocq with
[`tools/proof-states.sh`](tools/proof-states.sh), never from memory. You can
run it yourself: `tools/proof-states.sh theories/Preservation.v preservation`
prints the state after each line of that proof. It uses `rocq` if it's
installed and the `minilang-rocq` image if not.

**Next steps:** read the Rocq files in order alongside their Twelf
counterparts and the [paper][paper_pdf], then try the
[exercises](#exercises).

Running Rocq
------------
The pinned toolchain is in [`Dockerfile`](Dockerfile): the official
`rocq/rocq-prover` image, pinned by digest. Its `check` stage is all you need
to check the proofs, and its `dev` stage adds the VsRocq language server for
the devcontainer. The `check` stage also installs `memprof-limits`, which
the language server needs and which makes opam recompile Rocq, so both
stages run the same Rocq build and accept each other's compiled files.
GitHub Actions runs `check.sh` in the `check` stage on every push and pull
request ([`.github/workflows/check.yml`](.github/workflows/check.yml)), and
checks that `tools/proof-states.sh` still prints proof states.
The [`.devcontainer/`](.devcontainer) folder opens the `dev` stage in VS Code
with the [VsRocq](https://marketplace.visualstudio.com/items?itemName=rocq-prover.vsrocq)
extension. It also installs Claude Code (the VS Code extension and the
`claude` CLI), whose login and settings persist in a Docker volume, and the
GitHub Actions extension for editing the CI workflow.

With Rocq installed locally (version 9.3 or later, for example with
`opam install rocq-prover`), run `./check.sh`, or `make` to compile only.
`make theories/Progress.vo` compiles one file and the files it depends on,
and `make clean` removes the build outputs. To step through the proofs with a
local Rocq, see
[Stepping through the proofs](docs/stepping-through-proofs.md#outside-the-devcontainer).

License
-------
Released under the MIT License; see [LICENSE](LICENSE).


[rocq]: https://rocq-prover.org/
[twelf_tutorial]: https://github.com/jgaltidor/twelf_tutorial
[minilang_lean]: https://github.com/jgaltidor/minilang_lean
[paper_repo]: https://github.com/jgaltidor/typetheory_paper
[paper_pdf]: https://jgaltidor.github.io/typetheory_paper/typetheory_paper.pdf
[tt_slides_repo]: https://github.com/jgaltidor/typetheory_slides
[twelf_slides_repo]: https://github.com/jgaltidor/twelf_slides
[tt_slides_pdf]: https://jgaltidor.github.io/typetheory_slides/typetheory_slides.pdf
[twelf_slides_pdf]: https://jgaltidor.github.io/twelf_slides/twelf_slides.pdf
