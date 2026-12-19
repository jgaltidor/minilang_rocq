(** * Syntax of MiniLang

    MiniLang is the small language of numbers and strings defined in
    sections 1-6 of the type theory paper, plus the [len] operation of the
    Twelf encoding (twelf_tutorial/syntax.elf).

    Compare with [syntax.elf]:
    - Twelf declares its own [nat] ([z], [s]); here we reuse Rocq's [nat]
      ([O], [S]), whose literals [0], [1], [2], ... are easier to read.
    - Twelf declares its own [str] ([eps], infix [,]); here a MiniLang string
      is a [list char], written [[a; b; c]].
    - Twelf encodes [let] with higher-order abstract syntax (HOAS):
      [let : exp -> (exp -> exp) -> exp], so variables and substitution come
      from LF itself. Rocq rejects that encoding (an [exp -> exp] argument
      would be a non-strictly-positive occurrence of [exp]), so here variables
      are explicit names ([var "x"]) and substitution is a function we
      define ourselves, in [Evaluation.v]. *)

From Stdlib Require Import String List.
Import ListNotations.

(** Characters. *)
Inductive char : Type :=
  | a
  | b
  | c.

(** Variable names. *)
Definition ident := string.

(** Expressions (paper, Figure 1; [len] is an extra operation). *)
Inductive exp : Type :=
  | enat (n : nat)                           (* num[n]             *)
  | estr (s : list char)                     (* str[s]             *)
  | var  (x : ident)                         (* x                  *)
  | add  (e1 e2 : exp)                       (* +(e1; e2)          *)
  | cat  (e1 e2 : exp)                       (* ^(e1; e2)          *)
  | len  (e : exp)                           (* |e|                *)
  | elet (x : ident) (e1 e2 : exp).          (* let(x; e1; e2)     *)

(** Types. The paper calls them [num] and [str]; [syntax.elf] calls the
    second one [string], a name Rocq already uses for its own strings. *)
Inductive typ : Type :=
  | num
  | str.
