(** * Exercise: subtyping and subsumption

    From the "More Exercises" slide of twelf_slides.pdf, in Rocq.

    A small language of numbers has the terms [zero] (0), [pi] and [img]
    (the square root of -1), and the types [num], [real], [complex] and
    [int]. Some subtyping and typing rules are given below.

    1. Add reflexivity and transitivity rules to [subtype].
    2. Add a subsumption rule to [has_type]: if [e] has type [T1] and
       [T1] is a subtype of [T2], then [e] has type [T2].
    3. Prove [zero_num] ([0 : num]) by replacing [Admitted] with a proof.

    This file is self-contained: it does not use the MiniLang files.
    A solution is in [NumSubtypeSolution.v]. *)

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
  | subtype_int_real : subtype int real.
  (* TODO: add reflexivity and transitivity rules *)

(** Typing rules *)
Inductive has_type : trm -> typ -> Prop :=
  | of_zero : has_type zero int
  | of_pi : has_type pi real
  | of_img : has_type img complex.
  (* TODO: add a subsumption rule *)

Example zero_num : has_type zero num.
Proof.
  (* TODO *)
Admitted.
