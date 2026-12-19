(** * Preservation: a well-typed expression steps to an expression of the
      same type.

    Compare with [preservation.elf]. The Twelf proof needs no lemmas: its
    [step/letV] case is a single line, because with HOAS the typing
    derivation of the [let] body is a function, and applying it to the
    typing derivation of the value ([E2-T2 E1 E1-T1]) gives the typing
    derivation of the substituted body. With explicit names, we prove that
    fact ourselves: the substitution lemma below, which in turn needs a
    weakening lemma. *)

From Stdlib Require Import String List.
Import ListNotations.
From MiniLang Require Import Syntax Typing Evaluation.

(** ** Weakening

    [includedin G G'] says that every binding visible in [G] is also
    visible in [G']. *)
Definition includedin (G G' : ctx) : Prop :=
  forall x T, lookup G x = Some T -> lookup G' x = Some T.

Lemma includedin_extend : forall G G' x T,
  includedin G G' ->
  includedin ((x, T) :: G) ((x, T) :: G').
Proof.
  unfold includedin. simpl. intros G G' x T Hin y U Hlook.
  destruct (String.eqb y x).
  - exact Hlook.
  - apply Hin. exact Hlook.
Qed.

(** Typing is preserved by moving to a context with more bindings. *)
Lemma weakening : forall G G' e T,
  includedin G G' ->
  has_type G e T ->
  has_type G' e T.
Proof.
  intros G G' e T Hin Ht.
  generalize dependent G'.
  induction Ht as [G n | G s | G x T Hlook | G e1 e2 Ht1 IH1 Ht2 IH2
                  | G e1 e2 Ht1 IH1 Ht2 IH2 | G e Ht IH
                  | G x e1 e2 T1 T2 Ht1 IH1 Ht2 IH2];
    intros G' Hin.
  - apply of_nat.
  - apply of_str.
  - apply of_var. apply Hin. exact Hlook.
  - apply of_add; auto.
  - apply of_cat; auto.
  - apply of_len; auto.
  - apply of_let with T1.
    + apply IH1. exact Hin.
    + apply IH2. apply includedin_extend. exact Hin.
Qed.

(** A closed expression can be typed in any context. *)
Lemma weakening_empty : forall G e T,
  has_type [] e T ->
  has_type G e T.
Proof.
  intros G e T Ht.
  apply weakening with []; [| exact Ht].
  unfold includedin. simpl. discriminate.
Qed.

(** A binding of [x] hides any earlier binding of [x]. *)
Lemma includedin_shadow : forall G x T1 T2,
  includedin ((x, T1) :: (x, T2) :: G) ((x, T1) :: G).
Proof.
  unfold includedin. simpl. intros G x T1 T2 y U Hlook.
  destruct (String.eqb y x).
  - exact Hlook.
  - exact Hlook.
Qed.

(** Bindings of different variables can be swapped. *)
Lemma includedin_swap : forall G x y T1 T2,
  x <> y ->
  includedin ((y, T1) :: (x, T2) :: G) ((x, T2) :: (y, T1) :: G).
Proof.
  unfold includedin. simpl. intros G x y T1 T2 Hneq z U Hlook.
  destruct (String.eqb_spec z y) as [Hzy | Hzy];
    destruct (String.eqb_spec z x) as [Hzx | Hzx].
  - (* z = y and z = x: impossible *)
    subst. contradiction.
  - exact Hlook.
  - exact Hlook.
  - exact Hlook.
Qed.

(** ** Substitution lemma

    Substituting a closed expression of type [U] for a variable of type
    [U] preserves typing. The proof is by induction on the expression [e],
    not on the typing derivation, because in the [let] case we must
    rearrange the context before using the induction hypothesis. *)
Lemma substitution : forall G x U e T v,
  has_type ((x, U) :: G) e T ->
  has_type [] v U ->
  has_type G (subst x v e) T.
Proof.
  intros G x U e.
  generalize dependent G.
  induction e as [n | s | y | e1 IH1 e2 IH2 | e1 IH1 e2 IH2 | e1 IH1
                 | y e1 IH1 e2 IH2];
    intros G T v He Hv; simpl; inversion He; subst.
  - (* enat *) apply of_nat.
  - (* estr *) apply of_str.
  - (* var y *)
    match goal with H : lookup _ _ = _ |- _ => rename H into Hlook end.
    simpl in Hlook.
    destruct (String.eqb_spec x y) as [Hxy | Hxy].
    + (* y is x: the variable is replaced by v, which has type U = T *)
      subst. rewrite String.eqb_refl in Hlook.
      injection Hlook as HUT. subst.
      apply weakening_empty. exact Hv.
    + (* y is another variable: its type comes from G *)
      apply String.eqb_neq in Hxy. rewrite String.eqb_sym in Hxy.
      rewrite Hxy in Hlook.
      apply of_var. exact Hlook.
  - (* add *) apply of_add; eauto.
  - (* cat *) apply of_cat; eauto.
  - (* len *) apply of_len; eauto.
  - (* elet y e1 e2 *)
    match goal with
    | H1 : has_type _ e1 _, H2 : has_type _ e2 _ |- _ =>
        rename H1 into He1; rename H2 into He2
    end.
    apply of_let with T1.
    + apply IH1; assumption.
    + destruct (String.eqb_spec x y) as [Hxy | Hxy].
      * (* y is x: x is shadowed in e2, which is left unchanged *)
        subst.
        apply weakening with ((y, T1) :: (y, U) :: G).
        -- apply includedin_shadow.
        -- exact He2.
      * (* y is another variable: substitute in e2 too *)
        apply IH2; [| exact Hv].
        apply weakening with ((y, T1) :: (x, U) :: G).
        -- apply includedin_swap. exact Hxy.
        -- exact He2.
Qed.

(** ** The preservation theorem

    By induction on the typing derivation, as in [preservation.elf]; each
    bullet is one [- :] clause of the Twelf proof. Since the theorem is
    about closed expressions (empty context), we first name the context
    [G] and remember that it is empty, so that [induction] can work on a
    derivation whose context is a variable. *)
Theorem preservation : forall e e' T,
  has_type [] e T ->
  step e e' ->
  has_type [] e' T.
Proof.
  intros e e' T Ht.
  remember [] as G eqn:HG.
  generalize dependent e'.
  induction Ht as [G n | G s | G x T Hlook | G e1 e2 Ht1 IH1 Ht2 IH2
                  | G e1 e2 Ht1 IH1 Ht2 IH2 | G e Ht IH
                  | G x e1 e2 T1 T2 Ht1 IH1 Ht2 IH2];
    intros e' Hs; subst.
  - (* of_nat: values do not step *) inversion Hs.
  - (* of_str *) inversion Hs.
  - (* of_var: variables do not step *) inversion Hs.
  - (* of_add *)
    inversion Hs; subst.
    + (* step_add1 *) apply of_add; eauto.
    + (* step_add2 *) apply of_add; eauto.
    + (* step_cadd *) apply of_nat.
  - (* of_cat *)
    inversion Hs; subst.
    + (* step_cat1 *) apply of_cat; eauto.
    + (* step_cat2 *) apply of_cat; eauto.
    + (* step_ccat *) apply of_str.
  - (* of_len *)
    inversion Hs; subst.
    + (* step_lenE *) apply of_len; eauto.
    + (* step_lenV *) apply of_nat.
  - (* of_let *)
    inversion Hs; subst.
    + (* step_letE *) apply of_let with T1; eauto.
    + (* step_letV: the substitution lemma does the work *)
      apply substitution with T1; assumption.
Qed.
