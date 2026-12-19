(** * Example evaluation steps and uses of progress

    The counterpart of [progress_testing.elf]. *)

From Stdlib Require Import String List.
Import ListNotations.
From MiniLang Require Import Syntax Typing Evaluation Progress.

(** [%solve _ : step (add (enat (s z)) (enat (s z))) E.]
    Twelf answers [E = enat (s (s z))]. In Rocq we can state the step with
    the answer, or with [exists] and let [eauto] find it. *)
Example step_1_plus_1 : step (add (enat 1) (enat 1)) (enat 2).
Proof.
  apply step_cadd. apply cadd_s. apply cadd_z.
Qed.

Example step_1_plus_1' : exists e', step (add (enat 1) (enat 1)) e'.
Proof. eexists. eauto. Qed.

(** [%solve _ : progress (of/add (of/len of/str) of/nat) NS.]
    In Twelf, running the progress proof on a typing derivation computes
    a [not_stuck] derivation. In Rocq, [progress] is a theorem: applying it
    proves that the expression is not stuck. *)
Example progress_example : not_stuck (add (len (estr [a; b])) (enat 3)).
Proof.
  apply progress with num.
  apply of_add.
  - apply of_len. apply of_str.
  - apply of_nat.
Qed.

(** Unlike in Twelf, we cannot run [progress] to see which step it found:
    [progress] proves a [Prop], and Rocq treats proofs of propositions as
    irrelevant to computation: Rocq forbids case analysis on a proof of a
    [Prop] to produce data, so even a transparent [progress] could not hand
    us the expression it steps to. To compute, we would write a function,
    for example an evaluator returning [option exp]. *)
