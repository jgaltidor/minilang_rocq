(** * Dynamic semantics (evaluation rules)

    Small-step, left-to-right, eager evaluation, as in [evaluation.elf]. *)

From Stdlib Require Import String List.
Import ListNotations.
From MiniLang Require Import Syntax.

(** ** Primitive operations

    As in [evaluation.elf], addition, concatenation and length are
    relations. Each comes with a [*_total] lemma: for all inputs there
    exists an output. In Twelf, a total relation must be checked with
    [%worlds] and [%total]; in Rocq, the lemma is an ordinary theorem whose
    statement says [forall ..., exists ...].

    (Rocq also has functions, which are total by construction: we could
    just as well write [enat (n1 + n2)] in rule [step_cadd]. The relations
    are kept here to match the Twelf encoding and the paper.) *)

Inductive cadd : nat -> nat -> nat -> Prop :=
  | cadd_z : forall n, cadd 0 n n
  | cadd_s : forall m n p, cadd m n p -> cadd (S m) n (S p).

Inductive ccat : list char -> list char -> list char -> Prop :=
  | ccat_eps : forall s, ccat [] s s
  | ccat_cons : forall ch s1 s2 s3, ccat s1 s2 s3 -> ccat (ch :: s1) s2 (ch :: s3).

Inductive clen : list char -> nat -> Prop :=
  | clen_eps : clen [] 0
  | clen_cons : forall ch s n, clen s n -> clen (ch :: s) (S n).

#[global] Hint Constructors cadd ccat clen : core.

(** Compare with [cadd-total] in [evaluation.elf]: the Twelf lemma is a
    relation whose clauses are the two cases of this induction.

    This is the first tactic proof in these files. Like every proof here, it
    works backward from the goal; if tactic proofs are new to you, read [D2]
    in [examples/TestTyping.v] first. The comments give the goal at each
    point. *)
Lemma cadd_total : forall n1 n2, exists n3, cadd n1 n2 n3.
Proof.
  (* Goal: forall n1 n2, exists n3, cadd n1 n2 n3 *)
  intros n1 n2.
  (* Goal: exists n3, cadd n1 n2 n3, for arbitrary n1 and n2 *)
  induction n1 as [| n1 IH].
  - (* n1 = 0. Goal: exists n3, cadd 0 n2 n3.
       Pick n3 = n2: rule cadd_z proves cadd 0 n2 n2. *)
    exists n2. apply cadd_z.
  - (* n1 = S n1. Goal: exists n3, cadd (S n1) n2 n3. The induction
       hypothesis IH : exists n3, cadd n1 n2 n3 may be assumed; destruct
       names its witness n3 and its proof H. *)
    destruct IH as [n3 H].
    (* Pick S n3: apply cadd_s reduces cadd (S n1) n2 (S n3) to the rule's
       premise, cadd n1 n2 n3, which is H. *)
    exists (S n3). apply cadd_s. exact H.
Qed.

Lemma ccat_total : forall s1 s2, exists s3, ccat s1 s2 s3.
Proof.
  intros s1 s2.
  induction s1 as [| ch s1 IH].
  - exists s2. apply ccat_eps.
  - destruct IH as [s3 H].
    exists (ch :: s3). apply ccat_cons. exact H.
Qed.

Lemma clen_total : forall s, exists n, clen s n.
Proof.
  induction s as [| ch s IH].
  - exists 0. apply clen_eps.
  - destruct IH as [n H].
    exists (S n). apply clen_cons. exact H.
Qed.

(** ** Values *)

Inductive value : exp -> Prop :=
  | value_nat : forall n, value (enat n)
  | value_str : forall s, value (estr s).

#[global] Hint Constructors value : core.

(** ** Substitution

    [subst x v e] is the paper's [[v/x]e]. In [evaluation.elf] there is no
    such definition: with HOAS, substitution is LF application ([E2 E1] in
    [step/letV]).

    This definition does not avoid variable capture: it is correct only
    when [v] has no free variables. That is enough here, because rule
    [step_letV] only ever substitutes values, and values ([enat n],
    [estr s]) are closed. *)
Fixpoint subst (x : ident) (v : exp) (e : exp) : exp :=
  match e with
  | enat n => enat n
  | estr s => estr s
  | var y => if String.eqb x y then v else var y
  | add e1 e2 => add (subst x v e1) (subst x v e2)
  | cat e1 e2 => cat (subst x v e1) (subst x v e2)
  | len e1 => len (subst x v e1)
  | elet y e1 e2 =>
      (* If [y] is [x], it shadows [x] in the body [e2]. *)
      elet y (subst x v e1) (if String.eqb x y then e2 else subst x v e2)
  end.

(** ** Evaluation step *)

Inductive step : exp -> exp -> Prop :=
  (* D.1 *)
  | step_add1 : forall e1 e1' e2,
      step e1 e1' ->
      step (add e1 e2) (add e1' e2)
  (* D.2 *)
  | step_add2 : forall n1 e2 e2',
      step e2 e2' ->
      step (add (enat n1) e2) (add (enat n1) e2')
  (* D.3 *)
  | step_cadd : forall n1 n2 n3,
      cadd n1 n2 n3 ->
      step (add (enat n1) (enat n2)) (enat n3)
  (* D.4 *)
  | step_cat1 : forall e1 e1' e2,
      step e1 e1' ->
      step (cat e1 e2) (cat e1' e2)
  (* D.5 *)
  | step_cat2 : forall s1 e2 e2',
      step e2 e2' ->
      step (cat (estr s1) e2) (cat (estr s1) e2')
  (* D.6 *)
  | step_ccat : forall s1 s2 s3,
      ccat s1 s2 s3 ->
      step (cat (estr s1) (estr s2)) (estr s3)
  (* [len], as in [evaluation.elf] *)
  | step_lenE : forall e e',
      step e e' ->
      step (len e) (len e')
  | step_lenV : forall s n,
      clen s n ->
      step (len (estr s)) (enat n)
  (* D.7 *)
  | step_letE : forall x e1 e1' e2,
      step e1 e1' ->
      step (elet x e1 e2) (elet x e1' e2)
  (* D.8 *)
  | step_letV : forall x v e2,
      value v ->
      step (elet x v e2) (subst x v e2).

#[global] Hint Constructors step : core.
