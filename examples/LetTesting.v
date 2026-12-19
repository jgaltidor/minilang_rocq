(** * Example queries on a [let] expression

    The counterpart of [let_testing.elf], on [let x = 1 in x + 0]. *)

From Stdlib Require Import String List.
Import ListNotations.
From MiniLang Require Import Syntax Typing Evaluation Progress.
Open Scope string_scope.

Definition let_ex : exp := elet "x" (enat 1) (add (var "x") (enat 0)).

(** Typing: [of_let] types the body in the context extended with
    [x : num]. (In Twelf, the body is typed under the hypothesis
    [of x num] instead.) *)
Example D_let : has_type [] let_ex num.
Proof.
  unfold let_ex.
  apply of_let with num.
  - apply of_nat.
  - apply of_add.
    + apply of_var. reflexivity.  (* lookup [("x", num)] "x" = Some num *)
    + apply of_nat.
Qed.

(** Substitution is a function, so Rocq can compute it. *)
Compute subst "x" (enat 1) (add (var "x") (enat 0)).
(* = add (enat 1) (enat 0) : exp *)

(** Evaluation: [step_letV] substitutes the value [1] for [x]. *)
Example let_step : step let_ex (add (enat 1) (enat 0)).
Proof.
  unfold let_ex.
  apply step_letV with (x := "x") (v := enat 1) (e2 := add (var "x") (enat 0)).
  apply value_nat.
Qed.

(** Progress applied to the typing derivation above. *)
Example let_not_stuck : not_stuck let_ex.
Proof. apply progress with num. exact D_let. Qed.
