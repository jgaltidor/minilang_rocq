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

(** [%solve D2 : of (add (enat (s z)) (enat z)) num.] *)
Example D2 : has_type [] (add (enat 1) (enat 0)) num.
Proof.
  apply of_add.
  - apply of_nat.
  - apply of_nat.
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
