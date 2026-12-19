(** * Example typing derivations

    The counterpart of [test_typing.elf]. Twelf's [%solve] searches for a
    derivation and prints it. In Rocq we state the judgment as an
    [Example], build the derivation with tactics, and [Print] it to see the
    proof term the tactics built. *)

From Stdlib Require Import String List.
Import ListNotations.
From MiniLang Require Import Syntax Typing.

(** [%solve D1 : of (estr (a , b , c , a , eps)) string.] *)
Example D1 : has_type [] (estr [a; b; c; a]) str.
Proof. apply of_str. Qed.

(** [%solve D2 : of (add (enat (s z)) (enat z)) num.]

    How to read a tactic proof: it works backward, from the goal (what is
    left to prove) toward what may be assumed. Each tactic proves the goal
    or replaces it with simpler goals, and the proof is done when no goals
    are left. The comments below give the goal at each point. To watch the
    goals change, step through the proof (see
    [docs/stepping-through-proofs.md]). *)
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

Print D2.
(* D2 = of_add [] (enat 1) (enat 0) (of_nat [] 1) (of_nat [] 0)
      : has_type [] (add (enat 1) (enat 0)) num *)

(** Twelf's [%solve] can also find the type: [of E T] with [T] unknown.
    In Rocq, ask for a type with [exists], and let [eexists] and [eauto]
    find it (the [Hint Constructors] in [Typing.v] tell [eauto] to use the
    typing rules). *)
Example D3 : exists T, has_type [] (len (estr [a; b])) T.
Proof. eexists. eauto. Qed.

(** [auto] cannot prove an expression ill-typed, but [inversion] can:
    no typing rule gives [add] the type [str]. *)
Example not_D4 : ~ has_type [] (add (enat 1) (estr [a])) num.
Proof.
  intros H. inversion H; subst.
  match goal with H : has_type _ (estr _) num |- _ => inversion H end.
Qed.
