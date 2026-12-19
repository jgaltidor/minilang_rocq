(** * Progress: a closed, well-typed expression is a value or can step.

    Compare with [progress.elf]. *)

From Stdlib Require Import String List.
Import ListNotations.
From MiniLang Require Import Syntax Typing Evaluation.

(** As in [progress.elf], an expression is "not stuck" if it is a value or
    it can take a step. *)
Inductive not_stuck : exp -> Prop :=
  | not_stuck_val : forall e, value e -> not_stuck e
  | not_stuck_step : forall e e', step e e' -> not_stuck e.

(** ** Canonical forms

    A value of type [num] is a number, and a value of type [str] is a
    string. In Twelf these lemmas are implicit: the coverage checker sees
    that the only typing rule that gives a value type [num] is [of/nat]. *)
Lemma canonical_num : forall v,
  value v -> has_type [] v num -> exists n, v = enat n.
Proof.
  intros v Hv Ht.
  destruct Hv as [n | s].
  - exists n. reflexivity.
  - inversion Ht.
Qed.

Lemma canonical_str : forall v,
  value v -> has_type [] v str -> exists s, v = estr s.
Proof.
  intros v Hv Ht.
  destruct Hv as [n | s].
  - inversion Ht.
  - exists s. reflexivity.
Qed.

(** ** The progress theorem

    By induction on the typing derivation, as in [progress.elf]. Twelf
    cannot case-split on the result of an inductive call inside a single
    clause, so [progress.elf] moves each such case analysis into a separate
    "output factoring" lemma ([progress-add], [progress-cat], ...). In Rocq,
    we simply [destruct] the induction hypotheses inside the proof. *)
Theorem progress : forall e T,
  has_type [] e T -> not_stuck e.
Proof.
  intros e T Ht.
  remember [] as G eqn:HG.
  induction Ht as [G n | G s | G x T Hlook | G e1 e2 Ht1 IH1 Ht2 IH2
                  | G e1 e2 Ht1 IH1 Ht2 IH2 | G e Ht IH
                  | G x e1 e2 T1 T2 Ht1 IH1 Ht2 IH2];
    subst.
  - (* of_nat *) apply not_stuck_val. apply value_nat.
  - (* of_str *) apply not_stuck_val. apply value_str.
  - (* of_var: impossible, the empty context has no variables *)
    discriminate Hlook.
  - (* of_add: this case is [progress-add] in progress.elf *)
    destruct (IH1 eq_refl) as [e1 Hv1 | e1 e1' Hs1].
    + (* e1 is a value, so a number *)
      destruct (canonical_num e1 Hv1 Ht1) as [n1 ->].
      destruct (IH2 eq_refl) as [e2 Hv2 | e2 e2' Hs2].
      * (* both are numbers: add them *)
        destruct (canonical_num e2 Hv2 Ht2) as [n2 ->].
        destruct (cadd_total n1 n2) as [n3 Hadd].
        apply not_stuck_step with (enat n3). apply step_cadd. exact Hadd.
      * (* e2 steps *)
        apply not_stuck_step with (add (enat n1) e2').
        apply step_add2. exact Hs2.
    + (* e1 steps *)
      apply not_stuck_step with (add e1' e2). apply step_add1. exact Hs1.
  - (* of_cat: [progress-cat] *)
    destruct (IH1 eq_refl) as [e1 Hv1 | e1 e1' Hs1].
    + destruct (canonical_str e1 Hv1 Ht1) as [s1 ->].
      destruct (IH2 eq_refl) as [e2 Hv2 | e2 e2' Hs2].
      * destruct (canonical_str e2 Hv2 Ht2) as [s2 ->].
        destruct (ccat_total s1 s2) as [s3 Hcat].
        apply not_stuck_step with (estr s3). apply step_ccat. exact Hcat.
      * apply not_stuck_step with (cat (estr s1) e2').
        apply step_cat2. exact Hs2.
    + apply not_stuck_step with (cat e1' e2). apply step_cat1. exact Hs1.
  - (* of_len: [progress-len] *)
    destruct (IH eq_refl) as [e Hv | e e' Hs].
    + destruct (canonical_str e Hv Ht) as [s ->].
      destruct (clen_total s) as [n Hlen].
      apply not_stuck_step with (enat n). apply step_lenV. exact Hlen.
    + apply not_stuck_step with (len e'). apply step_lenE. exact Hs.
  - (* of_let: [progress-let] *)
    destruct (IH1 eq_refl) as [e1 Hv1 | e1 e1' Hs1].
    + apply not_stuck_step with (subst x e1 e2). apply step_letV. exact Hv1.
    + apply not_stuck_step with (elet x e1' e2). apply step_letE. exact Hs1.
Qed.
