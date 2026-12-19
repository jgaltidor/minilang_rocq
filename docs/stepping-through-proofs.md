# Stepping through the proofs

You'll learn the most from these files by running each proof one tactic at a
time and watching the goal change, as you would in CoqIDE or Proof General.
There are two ways to do that:

* [In VS Code, in the devcontainer](#in-vs-code-in-the-devcontainer). Nothing
  to install except Docker, VS Code and its Dev Containers extension.
* [Outside the devcontainer](#outside-the-devcontainer). Install Rocq on your
  machine, then use VS Code, CoqIDE or Proof General.

Either way, [try it on a broken proof](#try-it-on-a-broken-proof) at the end.

To have Claude Code explain each step as you go, type `/walkthrough` in
`claude` (step 4 of the [Quick start](../README.md#quick-start)). Run in
VS Code's terminal, Claude moves your cursor to each step it explains, so
you only have to press **Interpret to point**.
`tools/proof-states.sh theories/Preservation.v preservation` prints the same
states as the goals panel, for a whole proof at once, in a terminal.

## How a tactic proof works

A tactic proof works **backward**, from what you want to prove toward what
you can assume; this is also called goal-directed reasoning. The proof state
has two parts:

* the **goal**, below the `====` line: what is left to prove;
* the **hypotheses**, above it: what you may assume, because the statement
  assumes it (for `preservation`, that `e` has type `T` and that `e` steps
  to `e'`) or because an earlier step established it.

Each tactic either proves the goal outright or replaces it with goals that
are easier to prove, and the proof is complete when no goals are left.
`apply` shows this most clearly. Here is the proof of `D2` in
[`examples/TestTyping.v`](../examples/TestTyping.v), whose comments give the
goal at each point:

```
Example D2 : has_type [] (add (enat 1) (enat 0)) num.
Proof.
  (* Goal: has_type [] (add (enat 1) (enat 0)) num *)
  apply of_add.
  (* [apply of_add] matched the conclusion of rule [of_add] (T.4) against
     the goal and left one goal per premise of the rule:
       has_type [] (enat 1) num
       has_type [] (enat 0) num *)
  - apply of_nat.  (* T.1, which has no premises: this goal is done *)
  - apply of_nat.  (* likewise; no goals are left *)
Qed.
```

`apply of_add` matches the conclusion of the typing rule `of_add` (T.4)
against the goal and replaces the goal with the rule's premises: that each
operand has type `num`. Each `apply of_nat` (T.1) proves one of them; that
rule has no premises, so no goals are left. Together, the `apply`s build the
same derivation tree as on paper, but from the bottom up: from the conclusion
toward the axioms at the leaves.

Other tactics fit the same picture: `intros` turns an assumption in the goal
(`A -> B`) into a hypothesis and leaves `B` to prove; `induction` and
`inversion` split the goal into one goal per case, each with the hypotheses
of its case.

## In VS Code, in the devcontainer

The devcontainer installs the [VsRocq](https://github.com/rocq-prover/vsrocq)
extension, and its image includes VsRocq's language server
(`vsrocq-language-server`), so stepping works with no setup.

1. Open the repository in VS Code and choose **Reopen in Container** (see
   step 3 of the [Quick start](../README.md#quick-start)). The first time,
   wait for `make` to finish in the terminal.
2. Open a file, say [`theories/Preservation.v`](../theories/Preservation.v).
3. Step through the file with the buttons, keys or commands below. The first
   step opens the **goals panel**, a tab named **Rocq Goals** beside the
   editor; until then there is none. The commands checked so far are
   highlighted in the editor. The goals panel shows the hypotheses and the
   goal(s) after the last command checked, and any messages, such as the
   output of `Check` or an error.

### Buttons, keys and commands

When a `.v` file is open, VsRocq adds these buttons to the editor's title bar
(top right, next to VS Code's own **Split Editor** button):

| Button | Command | Linux / Windows | macOS | What it does |
| :---: | --- | --- | --- | --- |
| <img src="images/codicons/arrow-down.svg" width="20" alt="down arrow"> | **Rocq: Step Forward** | <kbd>Alt</kbd>+<kbd>↓</kbd> | <kbd>Ctrl</kbd>+<kbd>Option</kbd>+<kbd>↓</kbd> | Check the next command (one tactic, or one `Lemma`, `Proof.` or `Qed.`) |
| <img src="images/codicons/arrow-up.svg" width="20" alt="up arrow"> | **Rocq: Step Backward** | <kbd>Alt</kbd>+<kbd>↑</kbd> | <kbd>Ctrl</kbd>+<kbd>Option</kbd>+<kbd>↑</kbd> | Undo the last command checked |
| <img src="images/codicons/arrow-right.svg" width="20" alt="right arrow"> | **Rocq: Interpret to point** | <kbd>Alt</kbd>+<kbd>→</kbd> | <kbd>Ctrl</kbd>+<kbd>Option</kbd>+<kbd>→</kbd> | Check (or undo) up to the cursor: CoqIDE's "go to cursor" |
| <img src="images/codicons/fold-down.svg" width="20" alt="arrow to a line below"> | **Rocq: Interpret to end** | <kbd>Alt</kbd>+<kbd>End</kbd> | <kbd>Ctrl</kbd>+<kbd>Option</kbd>+<kbd>End</kbd> | Check the whole file |
| <img src="images/codicons/fold-up.svg" width="20" alt="arrow to a line above"> | **Rocq: Reset** | | | Undo everything: back to the top of the file |
| <img src="images/codicons/stop-circle.svg" width="20" alt="stop sign in a circle"> | **Rocq: Interrupt** | | | Stop a command that's taking too long |

The commands are also in the Command Palette
(<kbd>Ctrl</kbd>/<kbd>Cmd</kbd>+<kbd>Shift</kbd>+<kbd>P</kbd>, then type
"Rocq"), and **Interpret to point** is in the editor's right-click menu. The
keys apply only when the cursor is in a Rocq file. The quickest way to look
at one step of a proof is to click just after a tactic and press **Interpret
to point**.

These are VsRocq's default keys and buttons. To change a key, search for
"Rocq" in **Keyboard Shortcuts**; to hide the buttons, turn off the setting
**Vsrocq › Proof: Display-buttons**. (The icons above come from VS Code's
Codicons; see [their licence](images/codicons/README.md).)

This animation, from VsRocq's own README, shows stepping in a different
Rocq file: the toolbar buttons at the top right, the highlighted commands, and
the goals panel on the right.

![VsRocq stepping through a proof in Manual mode](https://raw.githubusercontent.com/rocq-prover/vsrocq/v2.6.1/gif/manual-mode.gif)

### Manual and Continuous modes

By default, VsRocq runs in **Manual** mode, which works like CoqIDE and Proof
General: Rocq checks only as far as you step. In **Continuous** mode, it
checks the whole file as you type, and the goals panel follows your cursor:
click anywhere in a proof to see the goal at that point, with no stepping. To
switch, change the setting **Vsrocq › Proof: Mode** (`vsrocq.proof.mode`: `0`
is Manual, `1` is Continuous). VsRocq's README has
[an animation of Continuous mode](https://raw.githubusercontent.com/rocq-prover/vsrocq/v2.6.1/gif/continuous-mode.gif).

### If it doesn't work

* **"Cannot find a physical path bound to logical path MiniLang..."** (or
  similar): the files this one imports aren't compiled yet. Run the build task
  (<kbd>Ctrl</kbd>/<kbd>Cmd</kbd>+<kbd>Shift</kbd>+<kbd>B</kbd>). VsRocq checks
  the open file itself but loads the compiled `.vo` files of the files it
  imports, so after editing, say, `Typing.v`, rebuild before stepping through
  `Preservation.v`.
* **"Compiled library ... makes inconsistent assumptions"**: the `.vo` files
  were compiled by a different Rocq build, perhaps a Rocq outside the
  container. Run `make clean`, then the build task.
* **No goals panel**: it opens at the first step, so click in the `.v` file
  and press → (or ↓) first. (**Rocq: Display Proof View** in the Command
  Palette does nothing before the first step.) If VsRocq says it
  can't start, run **Rocq: Troubleshooting: Show Log Output**.

## Outside the devcontainer

Rocq isn't needed on your machine for the devcontainer or for `check.sh` in
Docker, but you can install it to step through the proofs with an editor
you run locally. The proofs are checked with Rocq 9.3.1 (pinned in the
[`Dockerfile`](../Dockerfile)); other 9.3 releases should work too. The easiest way is
[opam](https://opam.ocaml.org/doc/Install.html), OCaml's package manager:

```sh
opam install rocq-core.9.3.1 rocq-stdlib
eval $(opam env)
make        # compile every file, as the devcontainer does
```

`.vo` files compiled by one Rocq build can't be loaded by another, and the
devcontainer works on this same folder, so whenever you switch between your
own Rocq and the container's, run `make clean && make` first.

Then pick an editor:

* **VS Code.** Install the language server with
  `opam install vsrocq-language-server`, and the
  [VsRocq extension](https://marketplace.visualstudio.com/items?itemName=rocq-prover.vsrocq).
  Everything in [the section above](#in-vs-code-in-the-devcontainer) then
  applies. VsRocq looks for the server, `vsrocqtop`, on your `PATH`: start
  VS Code from a shell where you've run `eval $(opam env)` (with `code .`), or
  set the extension's **Vsrocq: Path** setting to the output of
  `which vsrocqtop`. (On macOS, VS Code started from the Dock or Finder
  doesn't see the `PATH` your shell sets.)
* **CoqIDE** (now RocqIDE). Install it with `opam install rocqide.9.3.1` and
  run `rocqide theories/Preservation.v` from the repository's root, so that it
  reads `_CoqProject`. Its toolbar has the same buttons (forward, backward,
  go to cursor, go to end, ...), and the **Navigation** menu lists their keys.
* **Proof General** in Emacs. Install it from
  [MELPA](https://proofgeneral.github.io/#quick-installation-guide), with
  Emacs started from a shell where you've run `eval $(opam env)`. Open a `.v`
  file and step with <kbd>C-c C-n</kbd> (next), <kbd>C-c C-u</kbd> (undo) and
  <kbd>C-c C-RET</kbd> (go to the cursor). It reads `_CoqProject` too.

## Try it on a broken proof

The [Quick start](../README.md#quick-start) shows how Rocq reports a broken
proof: delete the two lines of the `step_letV` case in the proof of
`preservation` in [`theories/Preservation.v`](../theories/Preservation.v),
and `Qed.` fails. Stepping shows what's missing:

1. Make the change, then put the cursor on the `Qed.` line and press
   **Interpret to point**. Rocq checks up to the end of the last tactic.
2. The goals panel shows one remaining goal, `has_type [] (subst x e1 e2) T2`:
   the `step_letV` case. Above it are the hypotheses the deleted lines used,
   among them `Ht1` and `Ht2`, the typings of `e1` and `e2` that
   `apply substitution with T1; assumption` passes to the substitution lemma.
   Restore the two lines, step backward and forward over them, and watch the
   goal disappear.
3. If you didn't put the lines back by hand, run
   `git checkout theories/Preservation.v` to restore the file.
