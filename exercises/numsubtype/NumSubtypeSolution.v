(** * Solution: subtyping and subsumption

    See [NumSubtypeStarter.v] for the exercise. *)

(** Terms *)
Inductive trm : Type :=
  | zero
  | pi
  | img.

(** Types *)
Inductive typ : Type :=
  | num
  | real
  | complex
  | int.

(** Subtyping rules *)
Inductive subtype : typ -> typ -> Prop :=
  | subtype_complex_num : subtype complex num
  | subtype_real_num : subtype real num
  | subtype_int_real : subtype int real
  | subtype_refl : forall T, subtype T T
  | subtype_trans : forall T1 T2 T3,
      subtype T1 T2 ->
      subtype T2 T3 ->
      subtype T1 T3.

(** Typing rules *)
Inductive has_type : trm -> typ -> Prop :=
  | of_zero : has_type zero int
  | of_pi : has_type pi real
  | of_img : has_type img complex
  | of_subsumption : forall e T1 T2,
      has_type e T1 ->
      subtype T1 T2 ->
      has_type e T2.

(** With tactics: each step applies one rule, and [with] supplies the
    intermediate type that the rule's conclusion does not determine. *)
Example zero_num : has_type zero num.
Proof.
  apply of_subsumption with int.
  - apply of_zero.
  - apply subtype_trans with real.
    + apply subtype_int_real.
    + apply subtype_real_num.
Qed.

(** As a proof term, like the Twelf solution
    [D : of zero num = of/subsumption of/zero (subtype/trans ...)]. *)
Definition D : has_type zero num :=
  of_subsumption zero int num
    of_zero
    (subtype_trans int real num subtype_int_real subtype_real_num).
