(** * Static semantics (typing rules)

    The judgment [has_type G e T] is the paper's [G |- e : T].
    Compare with [typing.elf], whose judgment [of E T] has no context [G]:
    Twelf keeps the typing assumptions for [let]-bound variables in LF's own
    context, through the hypothetical premise of [of/let]
    ([{x:exp} of x T1 -> of (E2 x) T2]). With explicit variable names we
    carry the context ourselves, as the paper does. ([of] is a keyword in
    Rocq, hence the name [has_type].) *)

From Stdlib Require Import String List.
Import ListNotations.
From MiniLang Require Import Syntax.

(** A typing context maps variables to types. The most recent binding comes
    first, so it shadows earlier bindings of the same name. *)
Definition ctx := list (ident * typ).

Fixpoint lookup (G : ctx) (x : ident) : option typ :=
  match G with
  | [] => None
  | (y, T) :: G' => if String.eqb x y then Some T else lookup G' x
  end.

Inductive has_type : ctx -> exp -> typ -> Prop :=
  (* T.1 *)
  | of_nat : forall G n,
      has_type G (enat n) num
  (* T.2 *)
  | of_str : forall G s,
      has_type G (estr s) str
  (* T.3 *)
  | of_var : forall G x T,
      lookup G x = Some T ->
      has_type G (var x) T
  (* T.4 *)
  | of_add : forall G e1 e2,
      has_type G e1 num ->
      has_type G e2 num ->
      has_type G (add e1 e2) num
  (* T.5 *)
  | of_cat : forall G e1 e2,
      has_type G e1 str ->
      has_type G e2 str ->
      has_type G (cat e1 e2) str
  (* [len], as in [typing.elf] *)
  | of_len : forall G e,
      has_type G e str ->
      has_type G (len e) num
  (* T.6 *)
  | of_let : forall G x e1 e2 T1 T2,
      has_type G e1 T1 ->
      has_type ((x, T1) :: G) e2 T2 ->
      has_type G (elet x e1 e2) T2.

(** Let [auto] and [eauto] search for typing derivations. *)
#[global] Hint Constructors has_type : core.
