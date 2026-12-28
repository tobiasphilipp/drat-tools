(******************************************************************************)
(*  Verified DRAT checker: check_a_rat_refutation and its soundness theorem   *)
(*  check_rat_implies_unsat (Rocq 9.1).                                       *)
(******************************************************************************)

(** printing |= %\ensuremath{\models}% *)
(** printing > %\ensuremath{>}% *)



Require Import Stdlib.Logic.Classical_Prop.

Require Import Classical_Pred_Type.

Require Import  Recdef.

Require Import Arith Lia.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Init.Peano.
Require Import Classical.
Require Import Stdlib.Bool.Bool.

Require Stdlib.Arith.Compare_dec.

Import ListNotations.

Open Scope nat_scope.
Open Scope list_scope.

Set Implicit Arguments.

Require Extraction.
Extraction Language Haskell.

Section MyList.
  Variable A:Type.
  Variable B:Type.


  Variable A_eq_dec: forall x y : A, {x = y}+{x <> y}.

  Fixpoint remove_one_occ (x : A) (l : list A) : list A :=
    match l with
      | [] => []
      | y::tl => if (A_eq_dec x y) then tl else y::(remove_one_occ x tl)
    end.

  Fixpoint remove_all_occ (x : A) (l : list A) : list A :=
    match l with
      | [] => []
      | y::tl => if (A_eq_dec x y) then (remove_all_occ x tl) else y::(remove_all_occ x tl)
    end.

  Lemma remove_all_occ_spec:
    forall l e d, In e (remove_all_occ d l) -> In e l.
  Proof.
    induction l.
    intros e d H.
    simpl in H; exfalso; assumption.

    intros e d H.
    simpl in H.
    destruct (A_eq_dec d a).
    apply IHl in H.
    simpl; right; assumption.

    simpl in H.
    destruct H.
    rewrite H; simpl; left; reflexivity.
    apply IHl in H; simpl; right; assumption.
  Qed.

  Lemma remove_one_occ_spec:
    forall l e d,  In e (remove_one_occ d l) -> In e l.
  Proof.
    induction l.
    intros e d H.
    inversion H.

    intros e d H.
    simpl in H.
    destruct ( A_eq_dec d a).
    simpl.
    right; assumption.
    simpl in H.
    destruct H.
    rewrite H.
    simpl.
    left; reflexivity.
    apply IHl in H.
    simpl.
    right; assumption.
  Qed.

  Lemma remove_all_occ_spec_2:
    forall l d, ~ In d (remove_all_occ d l).
  Proof.
    induction l.
    intros d H.
    simpl in H.
    assumption.

    intros d.
    simpl.

    destruct (A_eq_dec d a).

    apply IHl.
    simpl.

    intro H.
    destruct H.
    intuition.

    apply IHl in H.
    assumption.
  Qed.

  Lemma remove_all_occ_spec_3:
    forall l c d, In c l -> c <> d -> In c (remove_all_occ d l).
  Proof.
    induction l.
    intros c d H1 H2.
    inversion H1.

    intros c d H1 H2.
    simpl in H1.
    destruct H1.
    rewrite H.
    simpl.
    destruct ( A_eq_dec d c).
    rewrite e in H2.
    exfalso; intuition.

    clear n.
    simpl.
    left; reflexivity.
    
    simpl.
    destruct (A_eq_dec d a).
    apply IHl; assumption.

    simpl.
    right.
    apply IHl; assumption.
  Qed.

  Lemma remove_all_occ_sem:
    forall l e1 e2 , In e1 (remove_all_occ e2 l) -> (In e1 l /\ e1 <> e2).
  Proof.
    induction l.
    intros.
    simpl.
    simpl in H.
    intuition.

    intros.
    simpl in H.
    destruct (A_eq_dec e2 a).
    apply IHl in H.
    destruct H.
    split.
    intuition.
    assumption.

    simpl in H.
    destruct H.
    rewrite H in n.
    rewrite <- H.
    split.
    simpl.
    left.
    reflexivity.
    rewrite <- H in n.
    intuition.

    apply IHl in H.
    destruct H.
    intuition.
  Qed.


  Lemma In_different:
    forall (d e : A) (l : list A), In d l -> ~ In e l -> e <> d.
  Proof.
    intros d e.
    induction l.
    simpl.
    intuition.

    simpl.
    intros H1 H2.
    destruct H1.

    apply not_or_and in H2.
    destruct H2.
    rewrite <- H.
    intuition.

    apply not_or_and in H2.
    destruct H2.

    apply IHl; intuition.
  Qed.

  Lemma remove_one_occ_spec_2:
    forall l e d,  In e (remove_all_occ d l) -> d <> e.
  Proof.
    intros l e d H.
    assert (~ In d (remove_all_occ d l)). 
    apply remove_all_occ_spec_2.
    apply In_different with (l:=(remove_all_occ d l)); intuition.
  Qed.


  Lemma map_preserves_length:
    forall l:list A, forall func:A->B,
      length (map func l) = length l.
  Proof.
    induction l.
    intros func.
    simpl.
    reflexivity.
    intros func.
    simpl.
    rewrite IHl.
    reflexivity.
  Qed.

  Lemma filter_monotone:
    forall l:list A, forall func:A->bool, forall e:A, In e (filter func l) -> In e l.
  Proof.
    induction l.
    intros.
    inversion H.


    intros.
    simpl.
    simpl in H.
    destruct (func a).
    simpl in H.
    destruct H.
    left.
    assumption.
    apply IHl in H.
    right.
    assumption.
    apply IHl in H.
    right.
    assumption.
  Qed.

  Lemma x1:
    forall (f:A->bool) (l : list A) (a:A),
    filter f (a :: l) = (filter f [a]) ++ (filter f l).
  Proof.
    intro f.
    induction l.
    intro a.
    simpl.
    destruct (f a).
    simpl.
    reflexivity.
    simpl.
    reflexivity.


    intros.
    simpl.

    destruct (f a).
    destruct (f a0).
    simpl.
    reflexivity.
    simpl.
    reflexivity.
    destruct (f a0).
    simpl.
    reflexivity.
    simpl.
    reflexivity.
  Qed.

  Lemma filter_xxx:
    forall (l : list A) (f : A -> bool), length (filter f l) < S (length l).
  Proof.
    induction l.
    intros f.
    simpl.
    lia.

    intros f.
    simpl.
    destruct (f a).
    simpl.
    apply le_n_S.
    apply Nat.le_succ_l.
    apply IHl.

    assert (length (filter f l) < S (length l)).
    apply IHl.
    lia.
 Qed.


  Lemma filter_reduces_length:
    forall (l : list A) (func : A -> bool), (exists e:A, In e l /\ func e = false) -> length (filter func l) < length l.
  Proof.
    induction l.
    intros f H1.
    destruct H1 as [e [H1 H2]].
    inversion H1.

    intros f H1.
    destruct H1 as [e [H1 H2]].
    simpl in H1.
    simpl.

    case_eq (f a).
    intro.

    destruct H1.

    rewrite H0 in H.
    rewrite H2 in H.
    inversion H.

    simpl.
    apply (proj1 (Nat.succ_lt_mono _ _)).
    apply IHl.
    exists e; intuition.
    intro.
    apply filter_xxx.
  Qed.
  





  Lemma In_remove:
    forall l:list A, forall elem1 elem2:A,
      elem1 <> elem2 -> (In elem1 l <-> In elem1 (remove A_eq_dec elem2 l)).
  Proof.
    induction l.
    intros e1 e2 H.
    simpl.
    intuition.
    
    intros e1 e2 H.
    simpl.
    split.
    intro.
    destruct H0.
    destruct (A_eq_dec e2 a).
    exfalso.
    rewrite <- H0 in H.
    rewrite e in H.
    apply H.
    reflexivity.
    rewrite H0.
    intuition.

    destruct (A_eq_dec e2 a).
    apply IHl.
    assumption.
    assumption.
    simpl.
    classical_right.

    apply IHl.
    assumption.
    assumption.

    (* ? *)
    intro.

    destruct (A_eq_dec e2 a).
    apply IHl in H0.
    right; assumption.
    assumption.

    simpl in H0.
    destruct H0.
    left.
    assumption.
    apply IHl in H0.
    right.
    assumption.
    assumption.
  Qed.


  (*
  This lemma tells you that an element is in (map ...)
   *)
  Lemma g_InMap:
    forall func:A->B, forall l:list A, forall i:A,
      In i l -> In (func i) (map func l).
  Proof.
    intros.
    induction l.
    simpl.
    simpl in H.
    assumption.
    simpl.
    simpl in H.
    destruct H.
    left.
    auto.
    rewrite H.
    reflexivity.
    right.
    apply IHl.
    assumption.
  Qed.


  Lemma g_In_map_rev:
    forall func:A->B, forall lis:list A, forall elem:B,
      In elem (map func lis) -> exists i':A, In i' lis /\ (func i' = elem).
  Proof.
    intros f.
    induction lis.
    intros.
    simpl in H.
    exfalso; assumption.

    intros.
    simpl in H.
    destruct H.
    exists a.
    simpl.
    split.
    left; reflexivity.
    assumption.
    apply IHlis in H.
    destruct H.
    exists x.
    simpl.
    split.
    destruct H.
    right.
    assumption.
    destruct H.
    assumption.
 Qed.

End MyList.

Section SAT.  
  (* Parameters *)
(*
  Variable R : Type.
  Variable R_eq_dec: forall x y : R, {x = y}+{x <> y}.
*)

  Definition R := nat.

  (* Syntax *)
  Inductive  literal := litp : R -> literal | litn : R -> literal.
  Definition interpretation := list R.
  Definition clause := list literal.
  Definition formula := list clause.

  (* Semantics *)
  Definition satV (I : interpretation) (V : R) : Prop := In V I.
  Definition satL (I : interpretation) (L : literal) : Prop :=
    match L with
        litp v => satV I v
      | litn v => ~satV I v                         
    end.
  Definition satC (i : interpretation) (c:clause) : Prop :=
    exists l:literal, In l c /\ satL i l.
  Definition satF (i : interpretation) (f:formula) : Prop := 
    forall C:clause, In C f -> satC i C.

  Hint Unfold satV.
  Hint Unfold satL.
  Hint Unfold satC.
  Hint Unfold satF.


  (* Relations *)

  Definition satisfiable (F : formula) : Prop := exists I:interpretation, satF I F.

  (* Notation *)
  Class Satisfaction (X:Type) := { satisfies : interpretation -> X -> Prop }.

  Instance AX1 : Satisfaction R := { satisfies := satV }.
  Instance AX2 : Satisfaction literal := { satisfies := satL }.
  Instance AX3 : Satisfaction clause := { satisfies := satC }.
  Instance AX4 : Satisfaction formula := { satisfies := satF }.

  Notation "i |= x" := (satisfies i x) (at level 20).

  Class Entailment (X:Type) := { entails : formula -> X -> Prop }.

  Definition entailsV (f : formula) (v : R) : Prop :=
    forall i:interpretation, i |= f -> i |= v.
  Definition entailsL (f : formula) (l : literal) : Prop :=
    forall i:interpretation, i |= f -> i |= l.
  Definition entailsC (f : formula) (c : clause) : Prop :=
    forall i:interpretation, i |= f -> i |= c.
  Definition entailsF (f g : formula) : Prop :=
    forall i:interpretation, i |= f -> i |= g.

  Instance Entailment1 : Entailment R := { entails := entailsV }.
  Instance Entailment2 : Entailment literal := { entails := entailsL }.
  Instance Entailment3 : Entailment clause := { entails := entailsC }.
  Instance Entailment4 : Entailment formula := { entails := entailsF }.

  Hint Unfold entailsV.
  Hint Unfold entailsL.
  Hint Unfold entailsC.
  Hint Unfold entailsF.


  (* Decidablity *)
  Lemma lit_eq_dec : forall x y : literal, {x = y}+{x <> y}.
    repeat decide equality; apply R_eq_dec.
  Qed.

  Lemma clause_eq_dec : forall x y : clause, {x = y}+{x <> y}.
    decide equality.
    apply lit_eq_dec.
  Defined.

  Lemma satV_dec : forall i:interpretation, forall v:R, {satV i v}+{~satV i v}.
  Proof.
    intros i v.
    apply In_dec.
    repeat decide equality; apply R_eq_dec.
  Defined.

  Lemma satL_dec : forall i:interpretation, forall l:literal, {satL i l}+{~satL i l}.
  Proof.
    intros i l.
    unfold satL.
    destruct l.
    apply satV_dec.
    unfold satV.
    intuition.
    assert ({In r i} + {(In r i -> False)}).
    apply In_dec.
    decide equality.
    intuition.
  Defined.
  

  Notation "'Decide_left'" := (left _ _).
  Notation "'Decide_right'" := (right _ _).
  Notation "'Decide_with' x" :=
    (if x then Decide_left else Decide_right) (at level 42).



  Definition satC_dec :  forall i:interpretation, forall c:clause, {satC i c} + {~satC i c}.
    refine (fix f (i : interpretation) (c:clause) : {satC i c} + {~satC i c} :=
              match c with
                | [] => Decide_right
                | (l::lits) => if (satL_dec i l) then Decide_left else Decide_with (f i lits)
              end).

    unfold satC.
    simpl.
    intuition.
    destruct H.
    destruct H.
    assumption.

    unfold satC.
    exists l.

    intuition.

    unfold satC in s.
    destruct s.
    destruct H.
    unfold satC.
    exists x.
    simpl.
    split.
    right.
    assumption.
    assumption.


    intuition.
    unfold satC in H.
    destruct H.
    destruct H.

    simpl in H.
    destruct H.
    rewrite <- H in H0.
    intuition.
    firstorder.
  Defined.

  Definition satF_dec :  forall i:interpretation, forall f:formula, {satF i f} + {~satF i f}.
    refine (fix f (i : interpretation) (f':formula) : {satF i f'} + {~satF i f'} :=
              match f' with
                | [] => Decide_left
                | (c::cs) => if (satC_dec i c) then (Decide_with (f i cs)) else Decide_right
              end).

    unfold satF.
    simpl.
    intuition.
    unfold satF.
    intro.
    simpl.
    intro.
    destruct H.
    rewrite <- H.
    firstorder.
    firstorder.
    firstorder.
    firstorder.
  Defined.

  (* ************************************************************************** *)
  (* Partial Interpretations *)
  (* ************************************************************************** *)
  
  Definition pinterpretation := list literal.

  Definition psatV  (i : pinterpretation) (r:R) : Prop := In (litp r) i.

  Definition psatL  (i : pinterpretation) (l:literal) : Prop := In l i.

  Definition psatC (i : pinterpretation) (c:clause) : Prop :=
    exists l:(literal), In l c /\ psatL i l.


  Definition psatV_dec :  forall i:pinterpretation, forall r:R, {psatV i r} + {~psatV i r}.
  intros.
  unfold psatV.
  apply In_dec.
  intros.
  decide equality.
  decide equality.
  decide equality.
  Defined.


  Lemma psatL_dec : forall i:pinterpretation, forall l:literal, {psatL i l}+{~psatL i l}.
  Proof.
    intros i l.
    unfold psatL.
    apply In_dec.
    intros.
    decide equality.
    decide equality.
    decide equality.
  Defined.


  Definition psatC_dec : forall i:pinterpretation, forall c:clause, {psatC i c}+{~psatC i c}.
  refine (fix f (i' : pinterpretation) (c:clause) : {psatC i' c} + {~psatC i' c} :=
    match c with
      | [] => Decide_right
      | (l::ls) => if (psatL_dec i' l) then Decide_left else  (Decide_with (f i' ls)) 
    end).
  unfold psatC.
  intuition.
  destruct H.
  destruct H.
  unfold In in H.
  assumption.
  (* *)
  unfold psatC.
  exists l.
  simpl.
  split.
  left.
  reflexivity.
  (* *)
  assumption.
  (* *)
  unfold psatC in p.
  destruct p.
  destruct H.
  unfold psatC.
  exists x.
  intuition.
  (* *)
  intuition.
  firstorder.
  congruence.
  Defined.

  (* Reduct *)

  

  Definition compl (L : literal) : literal :=
    match L with
        litp v => litn v
      | litn v => litp v                         
    end.

  Definition pfalL (i : pinterpretation) (l:literal) : Prop := In (compl l) i.
  Lemma pfalL_dec : forall i:pinterpretation, forall l:literal, {pfalL i l}+{~pfalL i l}.
  Proof.
    intros i l.
    unfold pfalL.
    apply In_dec.
    intros.
    decide equality.
    decide equality.
    decide equality.
  Defined.

  (* Reduct *)

  Function removeFalsifiedLiterals  (c:clause) (i:pinterpretation) : clause :=
    filter (fun l => if pfalL_dec i l then false else true) c.

  Function reduct (f:formula) (i:pinterpretation) : formula :=
    map (fun c => removeFalsifiedLiterals c i)
    (filter (fun c => if (psatC_dec i c) then false else true) f).


  Lemma conv_satisfaction_v2lp:
    forall i, forall v:R, i |= v <-> i |= (litp v).
  Proof.
    intros i v.    
    simpl.
    intuition.
  Qed.

  Lemma conv_satisfaction_v2ln:
    forall i, forall v:R, ~ i |= v <-> i |= (litn v).
  Proof.
    intros i v.
    simpl.
    intuition.
  Qed.

  Lemma conv_satisfaction_l2c:
    forall i, forall lit:literal, i |= lit <-> i |= [lit].
  Proof.
    intros i lit.
    simpl.
    destruct lit.
    simpl.
    split.
    intro H.
    unfold satC.
    exists (litp r).
    simpl.
    split.
    left.
    reflexivity.
    assumption.
    intro H.
    simpl in H.
    destruct H.
    destruct H.
    simpl in H.
    destruct H.
    rewrite <- H in H0.
    simpl in H0.
    assumption.
    exfalso; assumption.

    split.
    intro H.
    exists (litn r).
    split.
    simpl.
    left.
    reflexivity.
    assumption.
    
    intro H.
    destruct H as [x [H2 H3]].
    simpl in H2.
    destruct H2.
    rewrite <- H in H3.
    assumption.
    exfalso; assumption.
  Qed.

  Lemma conv_satisfaction_c2f:
    forall i, forall c:clause, i |= c <-> i |= [c].
  Proof.
    intros i c.
    simpl.

    split.
    intros H d.    
    simpl.

    intro.
    destruct H0.
    rewrite H0 in H.
    assumption.
    exfalso; assumption.

    intro H.
    intuition.
  Qed.


  Lemma units_are_entailed:
    forall f:formula, forall lit:literal, In [lit] f -> entails f lit.
  Proof.
    intros f l pre i m.
    rewrite conv_satisfaction_l2c.
    apply m.
    assumption.
  Qed.

  Lemma model_contains_entailed_variables:
    forall f:formula, forall v:R, entails f v -> forall i:interpretation, i |= f -> In v i.
  Proof.
    intuition.
  Qed.

(*
  Lemma model_contains_entailed_plit:
    forall f:formula, forall v:literal, entails f v -> forall i:interpretation, i |= f -> In v i.
  Proof.
    intuition.
  Qed.
*)

  Definition subsume (c d : clause) : Prop :=
    forall l:literal, In l c -> In l d.


  Lemma trivial_filter:
    forall a:clause,  filter (fun _ : literal => true) a = a.
  Proof.
    induction a.
    simpl.
    reflexivity.
    simpl.
    rewrite IHa.
    reflexivity.
  Qed.

(*
  Lemma trivial_map_filter:
    forall c:clause, map (fun c : clause => filter (fun _ : literal => true) c)
*)

  Lemma trivial_filter_2:
    forall f:formula,
      filter (fun c : clause => if psatC_dec [] c then false else true) f = f.
  Proof.
    induction f.
    simpl.
    reflexivity.
    
    simpl.
    destruct (psatC_dec [] a).
    
    rewrite IHf.
    exfalso.
    destruct p.
    destruct H.
    destruct H0.

    rewrite IHf.
    reflexivity.
  Qed.

  Lemma trivial_map:
    forall f:formula, map (fun c : clause => filter (fun _ : literal => true) c) f = f.
  Proof.
    induction f.
    simpl.
    reflexivity.

    simpl.
    rewrite trivial_filter.
    rewrite IHf.
    reflexivity.
  Qed.


  Lemma reduct_wrt_empty_p:
    forall f:formula, reduct f [] = f.
  Proof.
    induction f.
    unfold reduct.
    simpl.
    reflexivity.

    (* Step *)
    unfold reduct.
    simpl.
    destruct (psatC_dec [] a).
    (* conflict in p *)
    exfalso.
    unfold psatC in p.
    destruct p as [p [P1 P2]].
    simpl in P2.
    assumption.

    clear n.
    simpl.
    unfold removeFalsifiedLiterals.
    simpl.
    rewrite trivial_filter.
    rewrite trivial_filter_2.
    rewrite trivial_map.
    reflexivity.
 Qed.



(*
  Lemma reduct_applications:
    forall p:pinterpretation, forall a:literal, forall f:formula, 
      reduct (reduct f p) [a] = reduct f (a::p).
  Proof.
    induction p.
    intros a f.
    rewrite reduct_wrt_empty_p.
    reflexivity.
    
    intros b f.
    unfold reduct.
*)
    (* reduct (reduct f (a :: p)) [a0] = reduct f (a :: p ++ [a0]) *)
    (* Das linke a muss ich rausziehen *)


(*
  Lemma removeFalsifiedLiterals_mon:
    forall c d:clause,  forall p:pinterpretation, 
    removeFalsifiedLiterals d p = removeFalsifiedLiterals c p -> d = c.
  Proof.
    induction c.
    intros d p H.
    unfold removeFalsifiedLiterals in H.
    simpl in H.
    
    intros c d H.
    
    rewrite trivial_filter in H.
    rewrite trivial_filter in H.
    assumption.
    intros c d.
    unfold removeFalsifiedLiterals.
    simpl
    apply IHp.
*)  

  Lemma reduct_spec_helper:
    forall p:pinterpretation, forall f:formula, forall c:clause,
      In (removeFalsifiedLiterals c p) (reduct f p) ->
      (exists d:clause, removeFalsifiedLiterals c p = removeFalsifiedLiterals d p /\ In d f).
  Proof.
    intros p f c H.
    unfold reduct in H.
    apply g_In_map_rev in H.
    destruct H as [d [H1 H2]].
    apply filter_In in H1.
    destruct H1.
    exists d.
    intuition.
  Qed.


  Lemma reduct_spec_helper2:
    forall p:pinterpretation, forall f:formula, forall c:clause,
      In c (reduct f p) ->
      (exists d:clause, c = removeFalsifiedLiterals d p /\ In d f).
  Proof.
    intros p f c H.
    unfold reduct in H.
    apply g_In_map_rev in H.
    destruct H as [d [H1 H2]].
    apply filter_In in H1.
    destruct H1.
    exists d.
    intuition.
  Qed.


(*
  Function removeFalsifiedLiterals  (c:clause) (i:pinterpretation) : clause :=
    filter (fun l => if pfalL_dec i l then false else true) c.

  Function reduct (f:formula) (i:pinterpretation) : formula :=
    map (fun c => removeFalsifiedLiterals c i)
    (filter (fun c => if (psatC_dec i c) then false else true) f).

*)


  Lemma reduct_spec:
    forall p:pinterpretation, forall f:formula, forall c:clause,
      In c (reduct f p) -> exists d:clause, In d f /\ subsume c d /\ (removeFalsifiedLiterals d p = c).
  Proof.

    induction p.

    intros f c H.
    exists c.
    rewrite reduct_wrt_empty_p in H.
    unfold subsume.
    intuition.
    unfold removeFalsifiedLiterals.
    rewrite trivial_filter.
    reflexivity.

    intros f c H.
    apply reduct_spec_helper2 in H.
    destruct H as [d [H1 H2]].
    exists d.
    split.
    assumption.
    split.
    rewrite H1.
    unfold subsume.
    intros l I1.
    unfold removeFalsifiedLiterals in I1.
    apply filter_In in I1.
    intuition.
    rewrite H1.
    reflexivity.
    Qed.



  Lemma reduct_spec_rev:
    forall p:pinterpretation, forall f:formula, forall c:clause,
      In c f -> ~psatC p c -> In (removeFalsifiedLiterals c p) (reduct f p).
  Proof.
    induction p.
    intros f c H1 H2.
    unfold removeFalsifiedLiterals.
    unfold reduct.
    simpl.
    rewrite trivial_filter.
    rewrite trivial_map.
    rewrite trivial_filter_2.
    assumption.


    intros f c H1 H2.
    unfold psatC in H2.
    unfold reduct.
    unfold removeFalsifiedLiterals.

    apply g_InMap.
    apply filter_In.
    split.
    assumption.
    destruct (psatC_dec (a :: p) c).
    exfalso.
    intuition.
    reflexivity.
  Qed.


  Lemma sat_remove:
    forall r1 r2:R,  forall i:interpretation,
      satV i r1 -> r1 <>  r2 -> satV (remove eq_nat_dec r2 i) r1.
  Proof.
    intros r1 r2 i H1 H2.
    unfold satV.
    unfold satV in H1.
    rewrite <- In_remove.
    assumption.
    assumption.
  Qed.

  Lemma xxx:
    forall c:clause, forall r1 r2:R,
      In (litn r1) (removeFalsifiedLiterals c [litp r2]) -> r2 <> r1.
  Proof.
    intros c r1 r2 H.
    unfold removeFalsifiedLiterals in H.
    apply filter_In in H.
    destruct H.
    destruct (pfalL_dec [litp r2] (litn r1)).
    inversion H0.
    intro.
    apply n.
    rewrite H1.
    unfold pfalL.
    simpl.
    left; reflexivity.
  Qed.

Lemma xxx2:
    forall c:clause, forall r1 r2:R,
      In (litp r1) (removeFalsifiedLiterals c [litn r2]) -> r2 <> r1.
  Proof.
    intros c r1 r2 H.
    unfold removeFalsifiedLiterals in H.
    apply filter_In in H.
    destruct H.
    destruct (pfalL_dec [litn r2] (litp r1)).
    inversion H0.
    intro.
    apply n.
    rewrite H1.
    unfold pfalL.
    simpl.
    left; reflexivity.
  Qed.


 Lemma yyy:
   forall r:R, forall i:interpretation, 
     satL (remove eq_nat_dec r i) (litn r).
 Proof.
   intros r i.
   unfold satL.
   intro.
   unfold satV in H.
   assert (~ In r (remove eq_nat_dec r i)).
   apply remove_In.
   tauto.
 Qed.

 Lemma remove_monotone:
   forall i:interpretation, forall r1 : R, forall r2 : R,
     In r2 (remove eq_nat_dec r1 i) -> In r2 i.
 Proof.
   induction i.
   intros r1 r2.
   simpl.
   intuition.

   intros r1 r2 H.
   simpl in H.
   simpl.

   destruct (eq_nat_dec r1 a).
   apply IHi in H.
   right; assumption.
   simpl in H.
   
   destruct H.
   left; assumption.
   apply IHi in H.
   right; assumption.
 Qed.

 Lemma interpretation_remove_negative_literal:
   forall r1 r2 : R, forall i:interpretation,
     satL i (litn r1) -> satL (remove eq_nat_dec r2 i) (litn r1).
 Proof.
   intros r1 r2 i H.
   simpl in H.
   simpl.
   unfold satV in H.
   unfold satV.
   intro.
   apply remove_monotone in H0.
   tauto.
Qed.

(*
 Lemma yyy2:
   forall r:R, forall i:interpretation, 
     satL (remove eq_nat_dec r i) (litp r).
 Proof.
   intros r i.
   unfold satL.
   intro.
   unfold satV in H.
   assert (~ In r (remove eq_nat_dec r i)).
   apply remove_In.
   tauto.
 Qed.
*)



  Lemma reduct_sat_implies_f_sat:
    forall f:formula, forall l:literal,
      satisfiable (reduct f [l]) -> satisfiable f.
  Proof.
    intros f l H.
    destruct H as [i M].
    assert (i |= l \/ ~ i |= l) as CD.
    tauto.
    destruct CD as [C1|C2].
    exists i.
    intros c H.

    assert (psatC [l] c \/ ~psatC [l] c) as CD2.
    tauto.
    destruct CD2 as [E1|E2].
    destruct E1.
    destruct H0.
    unfold psatL in H1.
    simpl in H1.
    destruct H1.
    exists l.
    rewrite <- H1 in H0.
    intuition.
    exfalso; assumption.

    apply reduct_spec_rev with (p:=[l]) in H.
    apply M in H.
    destruct H as [lp [H1 H2]].
    unfold removeFalsifiedLiterals in H1.
    apply filter_In in H1.
    destruct H1.
    destruct (pfalL_dec [l] lp).
    inversion H0.

    exists lp.
    intuition.

    intro.
    unfold psatC in H0.
    destruct H0.
    destruct H0.
    unfold psatL in H1.
    simpl in H1.
    destruct H1.
    rewrite <- H1 in H0.
    intuition.
    apply E2.
    unfold psatC.
    exists l.
    split.
    assumption.
    unfold psatL.
    simpl.
    left.
    reflexivity.
    assumption.


    (* Next case! *)
    destruct l.
    simpl in C2.

    exists (r::i).
    intro c.
    intro H.
    
    assert (psatC [litp r] c \/ ~psatC [litp r] c) as CD2.
    tauto.
    destruct CD2 as [F1|F2].
    destruct F1 as [x [G1 G2]].
    exists (litp r).
    split.
    simpl in G2.
    destruct G2.
    rewrite <- H0 in G1.
    assumption.
    exfalso; assumption.

    simpl.
    left.
    reflexivity.

    
    apply reduct_spec_rev with (p:=[litp r]) in H.
    apply M in H.
    destruct H as [lp [I1 I2]].

    destruct lp.
    
    unfold removeFalsifiedLiterals in I1.
    apply filter_In in I1.
    destruct I1.


    destruct (pfalL_dec [litp r] (litn r0)) in H0.
    unfold pfalL in p.
    simpl in p.
    destruct p.
    injection H1.
    intro.
    clear H1.
    rewrite H2 in F2.
    unfold psatC in F2.
    destruct F2.
    exists (litp r0).
    split.
    assumption.
    simpl.
    left; reflexivity.
    exfalso; assumption.

    destruct (pfalL_dec [litp r] (litp r0)).

    inversion H0.
    clear H0.

    exists (litp r0).
    split.
    assumption.
    simpl.
    right.
    intuition.


    exists (litn r0).
    split.

    unfold removeFalsifiedLiterals in I1.
    apply filter_In in I1.
    destruct I1.
    assumption.


    assert (r <> r0).
    apply xxx with (c:=c)(r1:=r0)(r2:=r).
    assumption.
    simpl.
    intro.
    destruct H0.
    intuition.
    intuition.
    assumption.

    (* Symmetric case! *)
    (* i |= r) *)
    
    exists (remove eq_nat_dec r i).

    intros c H.
           
    assert (psatC [litn r] c \/ ~psatC [litn r] c) as CD2.
    tauto.
    destruct CD2 as [E1|E2].
    destruct E1.
    destruct H0.
    unfold psatL in H1.
    simpl in H1.
    destruct H1.
    exists (litn r).
    rewrite <- H1 in H0.
    split.
    assumption.

    apply yyy.
    
    exfalso; assumption.

    apply reduct_spec_rev with (p:=[litn r]) in H.
    apply M in H.
    destruct H as [lp [H1 H2]].
    unfold removeFalsifiedLiterals in H1.
    apply filter_In in H1.
    destruct H1.
    destruct (pfalL_dec [litn r] lp).
    inversion H0.

    exists lp.
    split.
    assumption.
    (* If lp != r, then its fine *)
    clear H0.
    assert (lp = litp r \/ lp <> litp r) as CDX.
    tauto.
    destruct CDX as [X1|X2].
    rewrite X1 in n.
    exfalso; apply n.
    unfold pfalL.
    simpl.
    left.
    reflexivity.
    
    destruct lp.
    assert (r0 <> r).
    intro.
    apply X2.
    rewrite H0.
    reflexivity.
    simpl.
    apply sat_remove.
    intuition.
    assumption.
    
    (* i |= -r0; removing doesnt change anything *)
    apply interpretation_remove_negative_literal.
    assumption.
    assumption.
Qed.    




  Lemma reduct_preserves_sat_with_unit:
    forall f:formula, forall l:literal, In [l] f -> (satisfiable f <-> satisfiable (reduct f [l])).
  Proof.
    intros f l H.
    split.
    intro sf.
    destruct sf as [i iM].


    assert (i |= l \/ ~ i|= l) as CD.
    tauto.
    destruct CD as [C1|C2].

    (* Now we show that i need to contain l (lemma) *)
    exists i.
    intros C inC.
    apply reduct_spec in inC.
    destruct inC as [d [D1 [D2 D3]]].
    apply iM in D1.
    apply units_are_entailed in H.


    

 (*    destruct l. *)
    simpl in H.
    unfold entailsL in H.
    apply H in iM.
    rewrite <- D3.
    unfold removeFalsifiedLiterals.
    destruct D1.
    exists x.
    split.
    apply filter_In.
    split.
    intuition.
    destruct (pfalL_dec [l] x).
    unfold pfalL in p.
    simpl in p.
    destruct p.
    destruct x.
    simpl in H1.
    

    rewrite H1 in D3.
    rewrite H1 in iM.
    rewrite H1 in C1.
    clear H1.
    destruct H0.
    exfalso.
    intuition.
    simpl in H1.
    exfalso.
    rewrite H1 in iM.
    intuition.
    exfalso; assumption.
    reflexivity.
    intuition.

    (* Das kann jetzt nicht sein, weil [l] in f *)
    apply iM in H.
    exfalso.
    unfold satC in H.
    destruct H.
    destruct H.
    simpl in H.
    destruct H.
    rewrite H in C2.
    intuition.
    assumption.


    intro G.
    destruct G as [i M].
    apply reduct_sat_implies_f_sat with (l:=l).
    exists i.
    assumption.
    
  Qed.

  Definition unit_rule_step (f:formula) (l:literal) : formula :=
    reduct f [l].

  Definition is_unit (c:clause) := 
    match c with
        | [l] => true
        | _ => false
    end.
                                   

  Fixpoint get_unit (f:formula) : option literal :=
    match f with
      | [] => None
      | c::cs => match c with
                     | [l] => Some l
                     | _ => get_unit cs
                 end
    end.

  Lemma get_unit_spec:
    forall f:formula, forall l:literal,
      get_unit f = Some l -> In [l] f.
  Proof.
    induction f.
    intros l H.
    inversion H.
    intros l H.
    destruct a.

    simpl.
    right.
    apply IHf.
    simpl in H.
    assumption.

    simpl.
    simpl in H.

    destruct a.
    injection H.
    clear H.
    intro.
    left.
    rewrite H.
    reflexivity.

    right.
    apply IHf.
    assumption.
 Qed.

  Definition unit_propagate_step (f:formula) : formula :=
    match (get_unit f) with
      | Some l => unit_rule_step f l
      | None => f
    end.

  Lemma unit_propagate_step_preserve_sat:
    forall f:formula, satisfiable f <-> satisfiable (unit_propagate_step f).
  Proof.
    intro f.
    split.
    intro H.
    unfold unit_propagate_step.
    case_eq (get_unit f).
    intro l.
    intro.
    apply get_unit_spec in H0.
    unfold unit_rule_step.
    apply reduct_preserves_sat_with_unit.
    assumption.
    assumption.

    intro.
    assumption.


    intro.
    unfold unit_propagate_step in H.
    destruct (get_unit f).
    unfold unit_rule_step in H.
    
    apply reduct_sat_implies_f_sat with (l:=l).
    assumption.
    assumption.
  Qed.



  Function exhaustive_unit_propagation (f:formula)  {measure length} : formula :=
    match (get_unit f) with
      | Some l => exhaustive_unit_propagation (unit_rule_step f l)
      | None => f
    end.
  Proof.
    intros f l H.
    unfold unit_rule_step.
    unfold reduct.

    assert (In [l] f).
    apply get_unit_spec; assumption.
    rewrite map_preserves_length.
    apply filter_reduces_length.
    exists [l].
    split.
    assumption.
    destruct (psatC_dec [l] [l]).
    reflexivity.
    unfold psatC in n.
    exfalso; apply n.
    exists l.
    simpl.
    tauto.
  Defined.


  Lemma exhaustive_unit_propagate_step_preserve_sat:
    forall f:formula, satisfiable f <-> satisfiable (exhaustive_unit_propagation f).
  Proof.
    intro f.
    functional induction (exhaustive_unit_propagation f).

    rewrite unit_propagate_step_preserve_sat.
    unfold unit_propagate_step.

    destruct (get_unit f).

    injection e.
    intro.
    
    rewrite H.

    apply  IHf0.

    inversion e.
    tauto.
 Qed.

Lemma unsat_two_formulas:
  forall (f g : formula), ~ satisfiable (f ++ g) -> forall i, (i |= f -> ~ i|= g) /\ (i |= g -> ~ i |= f).
Proof.
intros f g H i.
split.
intro H2.
intro H3.
apply H.
exists i.
unfold satF.
intro c.
intro H4.
apply in_app_or in H4.
destruct H4.
intuition.
intuition.

(* Reverse *)
intro H2.
intro H3.
apply H.
exists i.
unfold satF.
intro c.
intro H4.
apply in_app_or in H4.
destruct H4.
intuition.
intuition.
Qed.

Lemma ooo:
  forall r, forall i, 
    ~ i |= compl (litp r) <-> i |= litp r.
Proof.
  intros r i.
  simpl.
  split.
  intro.
  apply NNPP in H.
  assumption.
  intro.
  intro.
  apply H0.
  assumption.
Qed.

  Lemma entailsL_unsat:
    forall f:formula, forall l:literal,
      entails f l <-> ~ satisfiable ([[compl l]]++f).
  Proof.
    intros f l.
    split.
    intros H1 H2.
    destruct H2 as [i M].
    simpl in M.
    assert (i |= l).
    apply H1.
    intros C H2.
    unfold satF in M.
    apply M.
    simpl.
    right.
    assumption.

    unfold satF in M.
    assert (satC i [compl l]).
    apply M.
    simpl.
    left.
    reflexivity.
    destruct H0.
    destruct H0.
    simpl in H0.
    destruct H0.
    rewrite <- H0 in H2.
    
    destruct l.
    simpl in H2.
    simpl in H.
    tauto.

    simpl in H2.
    simpl in H.

    tauto.

    assumption.


    (* Reverse *)
    intro H.
    intros i I.
    apply unsat_two_formulas with (i:=i) in H.
    destruct H.

    apply H0 in I.
    destruct l.

    rewrite <- conv_satisfaction_c2f in I.
    rewrite <- conv_satisfaction_l2c in I.

    rewrite ooo in I.
    assumption.

    simpl in I.
    rewrite <- conv_satisfaction_c2f in I.
    rewrite <- conv_satisfaction_l2c in I.
    simpl in I.
    simpl.

    assumption. 
  Qed.

  Definition complC (c:clause) : formula := map (fun l => [compl l]) c.

  Lemma complC_spec:
    forall c:clause, forall l:literal, In l c <-> In [compl l] (complC c).
  Proof.
    induction c.
    intros.
    simpl.
    intuition.

    intros.
    simpl.

    split.
    intros.
    destruct H.
    left.
    rewrite H.
    reflexivity.
    right.
    apply IHc in H.
    assumption.

    intros.
    destruct H.
    injection H.
    intros.
    unfold compl in H0.
    destruct a.
    destruct l.
    injection H0.
    intros.
    left.
    rewrite H1.
    reflexivity.
    inversion H0.
    destruct l.
    inversion H0.
    injection H0.
    intros.
    left.
    rewrite H1.
    reflexivity.

    rewrite <- IHc in H.
    right.
    assumption.
 Qed.
  
  Lemma complC_spec_2:
    forall x c, In x (complC c) -> exists l, In l c /\ x=[compl l].
  Proof.
    intro x.
    induction c.
    intro H.
    inversion H.

    intro H.
    simpl in H.
    destruct H.
    exists a.
    simpl.
    intuition.

    apply IHc in H.
    destruct H.
    destruct H.
    exists x0.
    simpl.
    split.
    right.
    assumption.
    assumption.
  Qed.

  (* Negation sollte raus gelassen werden *)
  Lemma not_satL:
    forall i l, ~satL i l <-> satL i (compl l).
  Proof.
    intros.
    destruct l.
    simpl.
    intuition.
    simpl.
    apply  NNPP.
    intuition.
  Qed.

  Lemma formula_neg_exists_clause:
    forall (i : interpretation) (f : formula), 
      ~ i |= f <-> exists c, In c f /\ ~ i |= c.
  Proof.
    intros i f.
    split.
    intro H.
    simpl in H.
    apply not_all_ex_not in H.
    destruct H.
    exists x.
    apply imply_to_and in H.
    intuition.

    intro H.
    destruct H.
    intro.
    destruct H.
    apply H1.
    apply H0.
    assumption.
  Qed.


  Lemma complC_neg:
    forall i c,  ~ i |= complC c <-> exists l, In l c /\ i |= l.
  Proof.
    intros i c.
    split.
    intro.
    apply formula_neg_exists_clause in H.
    destruct H.
    destruct H.
    (* x is die unerfüllte klausel von complC c *)
    apply complC_spec_2 in H.
    destruct H.
    destruct H.
    (* die unerfüllte klausel ist von der form [compl x0] *)
    exists x0.
    split.
    assumption.
    rewrite H1 in H0.
    rewrite <- conv_satisfaction_l2c in H0.
    rewrite <- not_satL in H0.
    apply  NNPP in H0.
    assumption.

    (* Reverse *)

    intro H.
    destruct H.
    destruct H.
    intro.
    apply complC_spec in H.
    apply H1 in H.
    unfold satC in H.
    destruct H.
    destruct H.
    simpl in H.
    destruct H.
    rewrite <- H in H2.

    rewrite <- not_satL in H2.
    tauto.
    assumption.
  Qed.


  Lemma InClause_InNegClause:
    forall x:literal, forall c:clause,
      In x c -> In [compl x] (complC c).
  Proof.
    intro x.
    induction c.
    simpl.
    intuition.
    intros.
    destruct H.
    rewrite H.
    simpl.
    left.
    reflexivity.
    apply IHc in H.
    simpl.
    right.
    assumption.
  Qed.


  Lemma entailsC_unsat:
    forall f:formula, forall c:clause,
      entails f c <-> ~ satisfiable ((complC c)++f).
  Proof.
    intros f c.
    split.
    intros H1 H2.
    destruct H2 as [i M].

    assert (i |= c).
    apply H1.
    intros d H2.
    unfold satF in M.
    apply M.
    apply in_or_app.
    right.
    assumption.
    
    (* now this is a contradiction since i |= complC c and i |= c *)
 
    unfold satF in M.
    assert (satF i (complC c) ).
    intro e.
    intro E.
    apply M.
    apply in_or_app.
    left.
    assumption.

    destruct H.
    destruct H.
    unfold satF in H0.
    assert (In ((fun l : literal => [compl l]) x) (complC c)).
    (* holds since H: In x c *)
    apply InClause_InNegClause.
    assumption.
    simpl in H3.
    apply H0 in H3.
    rewrite <- conv_satisfaction_l2c in H3.

    destruct x.
    intuition.
    intuition.

    (* Reverse *)
    intros H i d.
    apply unsat_two_formulas with (i:=i) in H.
    destruct H.


    apply H0 in d.
    apply complC_neg in d.
    destruct d.
    destruct H1.

    exists x.
    intuition.
  Qed.

  Lemma formula_unsat_empty_clause:
    forall f, In [] f -> ~ satisfiable f.
  Proof.
    intros f H.
    unfold satisfiable.
    apply all_not_not_ex.
    intro i.
    unfold satF.
    apply ex_not_not_all.
    exists [].
    intro.
    apply H0 in H.
    unfold satC in H.
    destruct H.
    destruct H.
    inversion H.
  Qed.

    Fixpoint contains_empty_clause (f:formula) : bool :=
    match f with
      | [] => false
      | c::cs => match c with
                     | [] => true
                     | _ => contains_empty_clause cs
                 end
    end.

  (* Checks whether a claus is rup *)
  Function RUP_check (f:formula) (c:clause)  :=
    contains_empty_clause (exhaustive_unit_propagation ((complC c)++f)).

  Lemma contains_empty_clause_spec:
    forall f, contains_empty_clause f = true <-> In [] f.
  Proof.
    induction f.
    simpl.
    intuition.

    split.
    intro H.
    simpl in H.
    destruct a.
    simpl.
    left; reflexivity.

    simpl.
    apply IHf in H.
    right; assumption.

    intro H.
    simpl in H.
    destruct H.

    rewrite H.
    simpl.
    reflexivity.

    simpl.
    destruct a.
    reflexivity.


    apply IHf in H.
    assumption.
  Qed.

  Theorem rup_correct:
    forall c f,
    RUP_check  f c = true -> entails f c.
  Proof.
    intros c f H.
    unfold RUP_check in H.
    rewrite contains_empty_clause_spec in H.
    apply formula_unsat_empty_clause in H.
    apply entailsC_unsat.
    rewrite exhaustive_unit_propagate_step_preserve_sat.
    assumption.
  Qed.

  (* RUP Derivation *)

  Inductive label := add : label | del : label.
  Definition labeled_clause := (label*clause)%type.
  Definition labeled_clause_list := list labeled_clause.
(*
  Lemma clause_eq_dec : forall c d:clause, {c = d} + {c <> d}.
  Proof.
    intros c d.
    apply list_eq_dec.
    intros x y.
    apply lit_eq_dec.
  Qed.
*)
  Fixpoint associated_formula (f : formula) (d : labeled_clause_list) : formula :=
    match d with
      | [] => f
      | (add, c)::ds => c::(associated_formula f ds)
      | (del, c)::ds => remove_all_occ clause_eq_dec c (associated_formula f ds)
    end.


  Inductive rup_derivation : formula -> labeled_clause_list -> Prop :=
    empty_rup_derivation : forall f, rup_derivation f []
  | del_rup_derivation : forall f d c, rup_derivation f d -> rup_derivation f (d++[(del, c)])
  | add_rup_derivation : forall f d c, rup_derivation f d -> RUP_check (associated_formula f d) c = true -> rup_derivation f (d++[(add, c)]).

  Inductive a_rup_derivation : formula -> labeled_clause_list -> Prop :=
    a_empty_rup_derivation : forall f,   a_rup_derivation f []
  | a_del_rup_derivation : forall f d c, a_rup_derivation f d -> a_rup_derivation f ((del, c)::d)
  | a_add_rup_derivation : forall f d c, a_rup_derivation f d -> RUP_check (associated_formula f d) c = true -> a_rup_derivation f ((add, c)::d).


  Lemma entail_x:
    forall (f : formula) (c d : clause), entails f d ->  entails (d :: f) c ->  entails f c.
  Proof.
    intros f c d H1 H2.
    unfold entails in H1.
    simpl in H1.
    unfold entails in H2.
    simpl in H2.
    unfold entails.
    simpl.

    unfold entailsC in H1.
    unfold entailsC in H2.
    unfold entailsC.

    intros i H.
    apply H2.
    assert (H3:=H).
    apply H1 in H.
    simpl.
    unfold satF.
    intros C H4.
    simpl in H4.
    destruct H4.
    rewrite H0 in H.
    assumption.
    intuition.
  Qed.

  Lemma lem4:
    forall (f : formula) (c e : clause) d, 
      entailsC (remove_all_occ clause_eq_dec c (associated_formula f d)) e ->
      entails (associated_formula f d) e.
  Proof.
    intros f c e d H.
    unfold entailsC in H.
    intros i H2.
    apply H.
    intros x G.
    apply remove_all_occ_spec in G.
    apply H2 in G.
    assumption.
  Qed.

  Lemma lem4_general:
    forall (f : formula) (c : clause), 
      ~satisfiable (remove_all_occ clause_eq_dec c f) ->
      ~satisfiable f.
  Proof.
    intros f c H.
    unfold satisfiable.
    intro.
    destruct H0.
    apply H.
    exists x.
    intro.
    intro.
    apply remove_all_occ_spec in H1.
    intuition.
  Qed.


  Lemma rup_derivation_invariant:
    forall (f : formula) (deriv : labeled_clause_list), a_rup_derivation f deriv -> forall c : clause,  entails (associated_formula f deriv) c -> entails f c.
  Proof.
    intros f deriv H.

    induction H.

    (* Base Case *)
    intros c H.
    simpl in H.
    assumption.

    (* Deletion *)
    intros e G.
    simpl in G.
    apply IHa_rup_derivation.
    apply lem4 in G.
    assumption.

    (* Addition *)
    intros e G.

    apply IHa_rup_derivation.
    simpl in G.
    apply rup_correct in H0.

    apply entail_x with (f:=(associated_formula f d))(d:=c) (c:=e) in H0.
    assumption.
    assumption.
  Qed.

  Definition a_rup_refutation (f:formula) (deriv : labeled_clause_list) : Prop :=
    a_rup_derivation f deriv /\ In [] (associated_formula f deriv).





  
  Lemma In_is_entailed:
    forall f c, In c f -> entails f c.
  Proof.
    intros f c H.
    unfold entails.
    simpl.
    unfold entailsC.
    intros i H1.
    apply H1 in H.
    assumption.
  Qed.

  Lemma entails_empty_clause:
    forall f, entailsC f [] -> ~ satisfiable f.
  Proof.
    intros f H.
    unfold entailsC in H.
    

    unfold satisfiable.
    apply all_not_not_ex.
    intro n.
    intro.
    apply H in H0.

    simpl in H0.
    unfold satC  in H0.
    destruct H0.
    destruct H0.
    simpl in H0.
    assumption.
  Qed.



  Lemma a_rup_refutation_implies_unsat:
    forall f deriv, a_rup_refutation f deriv -> ~satisfiable f.
  Proof.
    unfold a_rup_refutation.
    intros f deriv H.
    destruct H as [H1 H2].
    apply rup_derivation_invariant with (c:=[]) in H1.


    apply entails_empty_clause; assumption.
    apply In_is_entailed; assumption.

  Qed.

(* RAT Clause *)
  Function resolve (c d : clause) (l : literal) : clause :=
    (remove_all_occ lit_eq_dec l c) ++ (remove_all_occ lit_eq_dec (compl l) d).

  Definition RAT (f : formula) (c : clause) : Prop :=
    exists l:literal, In l c /\ forall d:clause, In d f -> In (compl l) d -> RUP_check f (resolve c d l)
 = true.

  Definition RAT2 (f : formula) (c : clause) (l : literal) : Prop :=
    In l c /\ forall d:clause, In d f -> In (compl l) d -> RUP_check f (resolve c d l)
 = true.

  Fixpoint all_dec (fu : clause -> bool) l : bool :=
    match l with
      | nil => true
      | e::l => ifb (fu e) (all_dec fu l) false
    end.

  Lemma all_dec_prop:
    forall fup lp, all_dec fup lp = true -> forall e, In e lp -> fup e = true.
  Proof.
    intro fup.
    induction lp.

    simpl.
    intro.
    clear H.
    intro.
    intro.
    exfalso; assumption.


    intro.
    intro.
    intro.
    simpl in H0.
    destruct H0.
    simpl in H.
    rewrite <- H0.
    clear H0.

    destruct (fup a).
    reflexivity.
    simpl in H.
    inversion H.


    apply IHlp.
    simpl in H.
    
    destruct (fup a).
    simpl in H.
    assumption.
    simpl in H.
    inversion H.
    assumption.
  Qed.

  Function RAT2_check (f:formula) (c:clause) (l:literal) :=
    ifb (if (In_dec lit_eq_dec l c) then true else false)
        (all_dec (fun d => RUP_check f (resolve c d l)) (filter (fun d => if (In_dec lit_eq_dec (compl  l) d) then true else false) f))
        false.

  Lemma RAT2_check_prop:
    forall f c l,
      RAT2_check f c l = true -> RAT2 f c l.
  Proof.
    intros.
    unfold RAT2_check in H.
    destruct (in_dec lit_eq_dec l c).
    simpl in H.

    unfold RAT2.
    split.
    assumption.
    intros.

    apply all_dec_prop with (fup:=(fun d : clause => RUP_check f (resolve c d l)))(lp:= (filter (fun d => if (In_dec lit_eq_dec (compl  l) d) then true else false) f)).
    assumption.


    apply filter_In.
    split.
    assumption.
    destruct (in_dec lit_eq_dec (compl l) d).
    reflexivity.
    exfalso; intuition.

    simpl in H.
    inversion H.
  Qed.


  Lemma neg_compl_literal:
    forall i l, satL i (compl l) <-> ~satL i l.
  Proof.
    intros i l.
    destruct l.
    simpl.
    intuition.
    simpl.
    split.
    intro.
    intro.
    tauto.

    intro.
    apply NNPP in H.
    assumption.
  Qed.

  Theorem resolvents_are_entailed:
    forall (f : formula) (c d : clause) (l : literal),
      In c f -> In d f -> In l c -> In (compl l) d -> entailsC f (resolve c d l).
  Proof.
    intros f c d l H1 H2 H3 H4 i G1.
    
    assert (satL i l \/ ~satL i l) as CD.
    tauto.
    destruct CD as [C1|C2].
    
   apply G1 in H2.
   destruct H2.
   destruct H.
   exists x.

   assert (In l d \/ ~ In l d) as CD2.
   tauto.
   destruct CD2.
   intuition.
   unfold resolve.
   apply in_or_app.
   right.
   apply remove_all_occ_spec_3.
   intuition.
   intuition.

   rewrite H5 in H0.


   apply neg_compl_literal in H0.
   tauto.

   (* Now we know that d is not tautological, i.e. l is not in there, but compl l *)
   apply G1 in H1.
   destruct H1.
   destruct H1.
   (* x0 is the literal that makes D true *)
   intuition.
   
   unfold resolve.
   apply in_or_app.
   right.
   apply remove_all_occ_spec_3.
   assumption.
   intro.
   rewrite H6 in H.
   rewrite H6 in H0.
   apply neg_compl_literal in H0.
   tauto.

   (* Symmetric case *)
   (* i models compl L, and c contains l. *)
   assert (In (compl l) c \/ ~ In (compl l) c) as CD2.
   tauto.
   destruct CD2.
   intuition.

   unfold resolve.
   simpl.
   exists (compl l).
   split.
   apply in_or_app.
   left.
   

   apply remove_all_occ_spec_3.
   intuition.
   intuition.

   destruct l.
   inversion H0.
   inversion H0.
   apply neg_compl_literal.
   assumption.

   (* Now we know that c is not tautological, i.e. l is in there, but not compl l *)
   apply G1 in H1.
   destruct H1.
   destruct H0.
   (* x is the literal that makes c true *)
   intuition.
   
   unfold resolve.
   exists x.
   split.
apply in_or_app.
left.
   apply remove_all_occ_spec_3.
   assumption.
   intro.
   rewrite H5 in H1.
   apply C2; assumption.
   assumption.
   Qed.


  Lemma monotonicity_interpretations:
    forall (x : literal) (v : R) (i : interpretation),
      satL i x -> x <> litn v -> satL (v::i) x.
  Proof.
    intros x v i H1 H2.
    destruct x.
    simpl.
    right.
    intuition.
    simpl.
    intro.
    destruct H.
    rewrite H in H2.
    apply H2.
    reflexivity.
    simpl in H1.
    tauto.
  Qed.

  Definition make_false (x:interpretation) (v:R) := remove eq_nat_dec v x.

  Lemma make_false_lem:
    forall x r, satL (make_false x r) (litn r).
  Proof.
    induction x.
    intros.
    unfold make_false.
    unfold remove.
    simpl.
    intuition.
    
    intros.
    unfold make_false.
    simpl.
    destruct (eq_nat_dec r a).
    apply IHx.
    unfold satV.
    simpl.
    apply and_not_or.
    split.
    intuition.
    apply IHx.
  Qed.

  Lemma make_false_pos_preserv:
    forall x r1 r2, r1 <> r2 -> satL x (litp r2) -> satL (make_false x r1) (litp r2).
  Proof.
    induction x.
    intros.
    simpl.
    simpl in H0.
    assumption.

    intros.
    simpl in H0.
    destruct H0.
    simpl.
    destruct (eq_nat_dec r1 a).
    exfalso.
    rewrite H0 in e.
    intuition.
    rewrite H0.
    unfold satV.
    simpl.
    left.
    reflexivity.

    simpl.
    destruct (eq_nat_dec r1 a).
    apply IHx.
    assumption.
    intuition.
    simpl.
    right.
    apply IHx; intuition.
  Qed.


  Lemma make_false_neg_preserv:
    forall x r1 r2, r1 <> r2 -> satL x (litn r2) -> satL (make_false x r1) (litn r2).
  Proof.
    induction x.
    intros.
    simpl.
    simpl in H0.
    assumption.

    intros.
    simpl in H0.
    simpl.
    destruct (eq_nat_dec r1 a).
    apply IHx.
    assumption.

    apply not_or_and in H0.
    destruct H0.
    intuition.

    simpl.
    intro.
    destruct H1.
    intuition.

    apply not_or_and in H0.
    destruct H0.
    apply IHx with (r1:=r1) in H2.
    intuition.
    assumption.
  Qed.

  Lemma In_contradict:
    forall (l1 l2 :literal ) c, In l1 c /\ ~ In l2 c -> l1 <> l2.
  Proof.
    intros.
    destruct H.
    intuition.
    apply H0.
    rewrite <- H1.
    assumption.
  Qed.

  Lemma In_contradict_2:
    forall (r1 r2 :R ) c, In (litp r1) c /\ ~ In (litp r2) c -> r1 <> r2.
  Proof.
    intros.
    destruct H.
    intuition.
    apply H0.
    rewrite <- H1.
    assumption.
  Qed.

  Definition tautology (c : clause) := exists r, In (litp r) c /\ In (litn r ) c.

  Lemma tautological_satisfied:
    forall x c, tautology c -> satC x c.
  Proof.
    intros.
    unfold tautology in H.
    destruct H.
    destruct H.

    assert (satL x (litp x0) \/ ~satL x (litp x0)).
    tauto.
    destruct H1.
    simpl in H1.
    exists (litp x0).
    intuition.
    exists (litn x0).
    intuition.
  Qed.

  Lemma list_plus:
    forall t:Type, forall (e : t) (l1 l2 : list t), In e (l1 ++ l2) -> (In e l1 \/ In e l2).
  Proof.
    intro t.
    induction l1.
    intros.
    simpl.
    right.
    simpl in H.
    assumption.

    induction l2.
    simpl.
    intro.
    destruct H.
    left.
    left.
    assumption.
    rewrite app_nil_r  in H.
    left.
    right.
    assumption.

    simpl.
    intro.

    destruct H.
    left.
    left.
    assumption.

    apply IHl1 in H.
    destruct H.
    left.
    right.
    assumption.


    simpl in H.
    destruct H.
    right.
    left.
    assumption.


    right.
    right.
    assumption.
  Qed.


  
  Theorem rat_preserve_sat:
    forall f c,  RAT f c -> (satisfiable f <-> satisfiable (c::f)).
  Proof.
    intros f c H.
    unfold RAT in H.
    destruct H as [lit H2].
    destruct H2 as [H2 H3].
    split.

    (* lit is the RAT literal, c is the RAT clause *)
    unfold satisfiable.
    intro H4.
    destruct H4.

    assert (satL x lit \/ ~satL x lit) as CD.
    tauto.
    destruct CD as [C1|C2].

    exists x.
    unfold satF.
    intros C.
    intro G1.
    simpl in G1.
    destruct G1.
    rewrite H0 in H2.
    exists lit.
    intuition.
    intuition.

    (* Now, we need to modify the interpretation x, and making l true *)
    destruct lit.

    (* TODO: Add that x does not satisfy c! *)

    assert (satC x c \/ ~satC x c) as Z.
    tauto.
    destruct Z as [Z0|Z1].
    exists x.
    intro.
    intro.
    simpl in H0.
    destruct H0.
    rewrite H0 in Z0.
    assumption.
    apply H in H0.
    assumption.
    
    (* Case lit is positive, (litp r) is the RAT literal *)
    + exists (r::x).
      intro C.
      intro K.
      (* We show the following:
         Given a formula f, c being a RAT clause wrt f, C being an arbritrary clause appeaing in (c::f), and an assignment x that falsifies the RAT variable r.

         Show that the clause C is satisfied by (r::x)
       *)
      simpl in K.
      (* Case anaylsius of C: either it is c or it appears in f *)
      destruct K.
      - (* The easy case c=C *)
        rewrite H0 in H2.
        exists (litp r).
        intuition.
      - (* C appears in the formual *)
        simpl.                             
        (* Two cases again: If (litn r) appears in C or not*)
        assert (~In (litn r) C \/ In (litn r) C) as CD3.
        tauto.
        destruct CD3.
        * (* (litn r) does not appear in C *)
          simpl.
          apply H in H0.
          destruct H0.
          (* x0 makes c satisfied, and must be different than (litn r) *)
          destruct H0.
          exists x0.
          split.
          (* First: x0 appears in C *)
          auto.
          (* Second: it is satisfied by (r::x)*)
          destruct x0.
          (* x0 is of the form (litp r0) *)
          assert (~r0 = r).
          intuition.
          rewrite H5  in H4.
          intuition.
          simpl.
          right.
          assumption.

          simpl.
          simpl in H4.
          simpl in C2.
          intro.
          destruct H5.
          rewrite H5 in H1.
          apply H1.
          assumption.

          auto.
        * (* (litn r) appears in C *)
          (* to show: r::x satisfies C *)
          (* reason: C is in f and negation of it appears in it!, H3 *)

          assert (H0R := H0).
          apply H3 in H0.
          apply rup_correct in H0.

          (* there is a literal l that is satisfied by x and occuring in C *)
          assert (exists l, In l  (resolve c C (litp r)) /\ satL x l).
          simpl in H0.
          apply H0 in H.
          intuition.
          destruct H4.
          simpl in H4.
          clear H0.

          (* x0  *)
          destruct H4.
          unfold resolve in H0.
          assert (In x0 (remove_all_occ lit_eq_dec (litp r) c) \/ In x0 (remove_all_occ lit_eq_dec (compl (litp r)) C)).
          apply list_plus.
          intuition.
          clear H0.
          destruct H5.
          simpl in C2.
          
          apply remove_all_occ_sem in H0.
          destruct H0.
          exfalso.
          apply Z1.
          exists x0.
          split.
          assumption.
          assumption.
          (* next case *)

          apply remove_all_occ_sem in H0.
          destruct H0.

          simpl in H5.
          exists x0.
          split.
          assumption.
          destruct x0.
          simpl.
          right.
          intuition.
          simpl.
          intro.
          destruct H6.

          apply H5.
          rewrite H6.
          reflexivity.
          intuition.
          simpl.
          assumption.
    + assert (satC x c \/ ~satC x c) as Z.
      tauto.
      destruct Z as [Z0|Z1].
      exists x.
      intro.
      intro.
      simpl in H0.
      destruct H0.
      rewrite H0 in Z0.
      assumption.
      apply H in H0.
      assumption.


      exists (make_false x r). (* Case lit is negative, (litn r) is the RAT literal *)
      intro C.
      intro K.
      (* We show the following:
         Given a formula f, c being a RAT clause wrt f, C being an arbritrary clause appeaing in (c::f), and an assignment x that falsifies the RAT variable r.

         Show that the clause C is satisfied by x
       *)
      simpl in K.
      (* Case anaylsius of C: either it is c or it appears in f *)
      destruct K.
      - (* The easy case c=C *)
        rewrite H0 in H2.
        exists (litn r).
        intuition.
        apply make_false_lem.
      - (* C appears in the formual *)
        simpl.                            
        (* Two cases again: If (litn r) appears in C or not*)
        assert (~In (litp r) C \/ In (litp r) C) as CD3.
        tauto.
        destruct CD3.
        * (* (litn r) does not appear in C *)
          simpl.
          apply H in H0.
          destruct H0.
          (* x0 makes c satisfied, and must be different than (litn r) *)
          destruct H0.
          exists x0.
          split.
          (* First: x0 appears in C *)
          auto.
          (* Second: it is satisfied by (r::x)*)
          destruct x0.
          (* x0 is of the form (litp r0) *)
          assert (~r0 = r).
          apply In_contradict_2 with (c:=C).
          intuition.
          (* follows by monotonicity of satL x (litp r0), and r0 <> r *)
          apply make_false_pos_preserv.
          intuition.
          assumption.
          assert (r <> r0).
          intro.
          apply C2.
          rewrite H5.
          assumption.

          apply make_false_neg_preserv.
          assumption.
          intuition.
        * (* (litp r) appears in C *)
          (* to show: r::x satisfies C *)
          assert (H0R := H).
          assert (H1R := H0).
          apply H in H0.

          destruct H0.
          destruct H0.

          assert (x0 <> litp r \/ x0 = litp r).
          tauto.
          destruct H5.
          exists x0.
          split.
          assumption.
          simpl in C2.
          destruct x0.
          apply make_false_pos_preserv.
          intro.
          rewrite H6 in H5.
          intuition.
          intuition.


          simpl in H4.

          assert (r0 = r \/ r0 <> r).
          tauto.
          destruct H6.

          rewrite H6.
          apply make_false_lem.
          apply make_false_neg_preserv.
          intuition.
          intuition.

          
          (* The diffuclt case *)

 (* (litn r) appears in C *)
          (* to show: r::x satisfies C *)
          (* reason: C is in f and negation of it appears in it!, H3 *)
          
          apply H3 in H1R.
          apply rup_correct in H1R.
          assert (exists l, In l  (resolve c C (litn r)) /\ satL x l).
          simpl in H1R.
          apply H1R in H0R.
          intuition.
          destruct H6.
          simpl in H6.
          destruct H6.

          (* x0  *)
          unfold resolve in H6. (* h0 = h6 *)
          assert (In x2 (remove_all_occ lit_eq_dec (litn r) c) \/ In x2 (remove_all_occ lit_eq_dec (compl (litn r)) C)).
          apply list_plus.
          intuition.
          clear H6.
          destruct H8.
          simpl in C2.
          
          apply remove_all_occ_sem in H6.
          destruct H6.
          exfalso.
          apply Z1.
          exists x2.
          split.
          assumption.
          assumption.
          (* next case *)

          apply remove_all_occ_sem in H6.
          destruct H6.

          simpl in H8.
          exists x2.
          split.
          assumption.
          destruct x2.
          simpl.
          apply make_false_pos_preserv.
          intro.
          apply H8.
          rewrite H9.
          reflexivity.

          simpl in C2.
          simpl.
          intuition.

          assert (r0 = r \/ r0 <> r).
          tauto.
          destruct H9.

          rewrite H9.
          simpl.

          apply make_false_lem.
          apply make_false_neg_preserv.
          intuition.
          intuition.
          simpl.

          intuition.
          
    + (* This case is a straightforward property in classical logic *)
      intro.
      destruct H.
      exists x.
      simpl in H.
      intro.
      intro.
      unfold satF in H.
      assert (In C (c :: f)).
      intuition.
      apply H in H1.
      assumption.
  Qed.



  Theorem rat2_preserve_sat:
    forall f c lit, RAT2 f c lit -> (satisfiable f <-> satisfiable (c::f)).
  Proof.
    intros f c lit H.
    unfold RAT2 in H.
    destruct H as [H2 H3].
    split.

    (* lit is the RAT literal, c is the RAT clause *)
    unfold satisfiable.
    intro H4.
    destruct H4.

    assert (satL x lit \/ ~satL x lit) as CD.
    tauto.
    destruct CD as [C1|C2].

    exists x.
    unfold satF.
    intros C.
    intro G1.
    simpl in G1.
    destruct G1.
    rewrite H0 in H2.
    exists lit.
    intuition.
    intuition.

    (* Now, we need to modify the interpretation x, and making l true *)
    destruct lit.

    (* TODO: Add that x does not satisfy c! *)

    assert (satC x c \/ ~satC x c) as Z.
    tauto.
    destruct Z as [Z0|Z1].
    exists x.
    intro.
    intro.
    simpl in H0.
    destruct H0.
    rewrite H0 in Z0.
    assumption.
    apply H in H0.
    assumption.
    
    (* Case lit is positive, (litp r) is the RAT literal *)
    + exists (r::x).
      intro C.
      intro K.
      (* We show the following:
         Given a formula f, c being a RAT clause wrt f, C being an arbritrary clause appeaing in (c::f), and an assignment x that falsifies the RAT variable r.

         Show that the clause C is satisfied by (r::x)
       *)
      simpl in K.
      (* Case anaylsius of C: either it is c or it appears in f *)
      destruct K.
      - (* The easy case c=C *)
        rewrite H0 in H2.
        exists (litp r).
        intuition.
      - (* C appears in the formual *)
        simpl.                             
        (* Two cases again: If (litn r) appears in C or not*)
        assert (~In (litn r) C \/ In (litn r) C) as CD3.
        tauto.
        destruct CD3.
        * (* (litn r) does not appear in C *)
          simpl.
          apply H in H0.
          destruct H0.
          (* x0 makes c satisfied, and must be different than (litn r) *)
          destruct H0.
          exists x0.
          split.
          (* First: x0 appears in C *)
          auto.
          (* Second: it is satisfied by (r::x)*)
          destruct x0.
          (* x0 is of the form (litp r0) *)
          assert (~r0 = r).
          intuition.
          rewrite H5  in H4.
          intuition.
          simpl.
          right.
          assumption.

          simpl.
          simpl in H4.
          simpl in C2.
          intro.
          destruct H5.
          rewrite H5 in H1.
          apply H1.
          assumption.

          auto.
        * (* (litn r) appears in C *)
          (* to show: r::x satisfies C *)
          (* reason: C is in f and negation of it appears in it!, H3 *)

          assert (H0R := H0).
          apply H3 in H0.
          apply rup_correct in H0.

          (* there is a literal l that is satisfied by x and occuring in C *)
          assert (exists l, In l  (resolve c C (litp r)) /\ satL x l).
          simpl in H0.
          apply H0 in H.
          intuition.
          destruct H4.
          simpl in H4.
          clear H0.

          (* x0  *)
          destruct H4.
          unfold resolve in H0.
          assert (In x0 (remove_all_occ lit_eq_dec (litp r) c) \/ In x0 (remove_all_occ lit_eq_dec (compl (litp r)) C)).
          apply list_plus.
          intuition.
          clear H0.
          destruct H5.
          simpl in C2.
          
          apply remove_all_occ_sem in H0.
          destruct H0.
          exfalso.
          apply Z1.
          exists x0.
          split.
          assumption.
          assumption.
          (* next case *)

          apply remove_all_occ_sem in H0.
          destruct H0.

          simpl in H5.
          exists x0.
          split.
          assumption.
          destruct x0.
          simpl.
          right.
          intuition.
          simpl.
          intro.
          destruct H6.

          apply H5.
          rewrite H6.
          reflexivity.
          intuition.
          simpl.
          assumption.
    + assert (satC x c \/ ~satC x c) as Z.
      tauto.
      destruct Z as [Z0|Z1].
      exists x.
      intro.
      intro.
      simpl in H0.
      destruct H0.
      rewrite H0 in Z0.
      assumption.
      apply H in H0.
      assumption.


      exists (make_false x r). (* Case lit is negative, (litn r) is the RAT literal *)
      intro C.
      intro K.
      (* We show the following:
         Given a formula f, c being a RAT clause wrt f, C being an arbritrary clause appeaing in (c::f), and an assignment x that falsifies the RAT variable r.

         Show that the clause C is satisfied by x
       *)
      simpl in K.
      (* Case anaylsius of C: either it is c or it appears in f *)
      destruct K.
      - (* The easy case c=C *)
        rewrite H0 in H2.
        exists (litn r).
        intuition.
        apply make_false_lem.
      - (* C appears in the formual *)
        simpl.                            
        (* Two cases again: If (litn r) appears in C or not*)
        assert (~In (litp r) C \/ In (litp r) C) as CD3.
        tauto.
        destruct CD3.
        * (* (litn r) does not appear in C *)
          simpl.
          apply H in H0.
          destruct H0.
          (* x0 makes c satisfied, and must be different than (litn r) *)
          destruct H0.
          exists x0.
          split.
          (* First: x0 appears in C *)
          auto.
          (* Second: it is satisfied by (r::x)*)
          destruct x0.
          (* x0 is of the form (litp r0) *)
          assert (~r0 = r).
          apply In_contradict_2 with (c:=C).
          intuition.
          (* follows by monotonicity of satL x (litp r0), and r0 <> r *)
          apply make_false_pos_preserv.
          intuition.
          assumption.
          assert (r <> r0).
          intro.
          apply C2.
          rewrite H5.
          assumption.

          apply make_false_neg_preserv.
          assumption.
          intuition.
        * (* (litp r) appears in C *)
          (* to show: r::x satisfies C *)
          assert (H0R := H).
          assert (H1R := H0).
          apply H in H0.

          destruct H0.
          destruct H0.

          assert (x0 <> litp r \/ x0 = litp r).
          tauto.
          destruct H5.
          exists x0.
          split.
          assumption.
          simpl in C2.
          destruct x0.
          apply make_false_pos_preserv.
          intro.
          rewrite H6 in H5.
          intuition.
          intuition.


          simpl in H4.

          assert (r0 = r \/ r0 <> r).
          tauto.
          destruct H6.

          rewrite H6.
          apply make_false_lem.
          apply make_false_neg_preserv.
          intuition.
          intuition.

          
          (* The diffuclt case *)

 (* (litn r) appears in C *)
          (* to show: r::x satisfies C *)
          (* reason: C is in f and negation of it appears in it!, H3 *)
          
          apply H3 in H1R.
          apply rup_correct in H1R.
          assert (exists l, In l  (resolve c C (litn r)) /\ satL x l).
          simpl in H1R.
          apply H1R in H0R.
          intuition.
          destruct H6.
          simpl in H6.
          destruct H6.

          (* x0  *)
          unfold resolve in H6. (* h0 = h6 *)
          assert (In x2 (remove_all_occ lit_eq_dec (litn r) c) \/ In x2 (remove_all_occ lit_eq_dec (compl (litn r)) C)).
          apply list_plus.
          intuition.
          clear H6.
          destruct H8.
          simpl in C2.
          
          apply remove_all_occ_sem in H6.
          destruct H6.
          exfalso.
          apply Z1.
          exists x2.
          split.
          assumption.
          assumption.
          (* next case *)

          apply remove_all_occ_sem in H6.
          destruct H6.

          simpl in H8.
          exists x2.
          split.
          assumption.
          destruct x2.
          simpl.
          apply make_false_pos_preserv.
          intro.
          apply H8.
          rewrite H9.
          reflexivity.

          simpl in C2.
          simpl.
          intuition.

          assert (r0 = r \/ r0 <> r).
          tauto.
          destruct H9.

          rewrite H9.
          simpl.

          apply make_false_lem.
          apply make_false_neg_preserv.
          intuition.
          intuition.
          simpl.

          intuition.
          
    + (* This case is a straightforward property in classical logic *)
      intro.
      destruct H.
      exists x.
      simpl in H.
      intro.
      intro.
      unfold satF in H.
      assert (In C (c :: f)).
      intuition.
      apply H in H1.
      assumption.
  Qed.



  Fixpoint check_a_rup_derivation (f:formula) (c:labeled_clause_list) : bool :=
    match c with
        [] => true
      | ((del, c)::d) => check_a_rup_derivation f d
      | ((add, c)::d) => if (andb (check_a_rup_derivation f d) (RUP_check (associated_formula f d) c)) then true else false
    end.




  Lemma check_a_rup_derivation_is_correct:
    forall f:formula, forall c:labeled_clause_list, 
      check_a_rup_derivation f c = true -> a_rup_derivation f c.
  Proof.
    intro f.
    induction c.
    simpl.
    intro.
    apply a_empty_rup_derivation.

    intro.
    simpl in H.
    destruct a.
    destruct l.
    apply a_add_rup_derivation.
    apply IHc.
    destruct check_a_rup_derivation.
    reflexivity.
    simpl in H.
    assumption.
    
    destruct RUP_check.
    reflexivity.
    destruct check_a_rup_derivation.
    simpl in H.
    assumption.
    simpl in H.
    assumption.
    
    apply a_del_rup_derivation.
    apply IHc in H.
    assumption.
  Qed.


  Lemma check_a_rup_derivation_is_complete:
    forall f:formula, forall c:labeled_clause_list, 
      a_rup_derivation f c -> check_a_rup_derivation f c = true.
  Proof.
    intro f.
    induction c.
    simpl.
    intuition.

    intro.

    inversion H.

    simpl.
    apply IHc.
    assumption.

    simpl.

    assert (check_a_rup_derivation f c = true \/ check_a_rup_derivation f c <> true).
    tauto.
    destruct H5.

    destruct (check_a_rup_derivation f c).
    simpl.

    assert (RUP_check (associated_formula f c) c0 = true \/ RUP_check (associated_formula f c) c0 <> true).
    tauto.

    destruct H6.

    rewrite H6.
    reflexivity.
    intuition.
    inversion H5.
    assert (check_a_rup_derivation f c = false).
    intuition.
    rewrite H6.
    simpl.
    apply IHc in H3.
    exfalso.
    intuition.
  Qed.



  Function check_a_rup_refutation (f:formula) (c:labeled_clause_list) : bool :=
    if (in_dec clause_eq_dec [] (associated_formula f c)) then
      (check_a_rup_derivation f c) else false.

  Theorem check_a_rup_refutation_is_complete:
    forall f c, a_rup_refutation f c -> check_a_rup_refutation f c = true.
  Proof.
    intros.
    unfold a_rup_refutation in H.
    destruct H.
    unfold check_a_rup_refutation.
    
    destruct (in_dec clause_eq_dec [] (associated_formula f c)).
    apply check_a_rup_derivation_is_complete.
    assumption.
    exfalso; auto.
  Qed.

  Theorem check_implies_unsat:
    forall f:formula, forall c:labeled_clause_list, 
      check_a_rup_refutation f c = true -> ~satisfiable f.
  Proof.
    intros.
    unfold check_a_rup_refutation in H.
    destruct in_dec in H.
    apply a_rup_refutation_implies_unsat with (deriv:=c).
    apply check_a_rup_derivation_is_correct in H.
    unfold a_rup_refutation.
    intuition.
    exfalso.
    inversion H.
  Qed.



  Definition  redundancy_check (f:formula) (c:clause) : bool :=
    match c with
      | nil => RUP_check f c
      | (l::ls) => orb (RUP_check f c) (RAT2_check f (l::ls) l)
    end.


  Fixpoint check_a_rat_derivation (f:formula) (c:labeled_clause_list) : bool :=
    match c with
        [] => true
      | ((del, c)::d) => check_a_rat_derivation f d
      | ((add, c)::d) => if (andb (check_a_rat_derivation f d) (redundancy_check (associated_formula f d) c)) then true else false
    end.

  Inductive a_rat_derivation : formula -> labeled_clause_list -> Prop :=
    a_empty_rat_derivation : forall f,   a_rat_derivation f []
  | a_del_rat_derivation : forall f d c, a_rat_derivation f d -> a_rat_derivation f ((del, c)::d)
  | a_add_rat_derivation : forall f d c, a_rat_derivation f d -> redundancy_check (associated_formula f d) c = true -> a_rat_derivation f ((add, c)::d).

  Definition a_rat_refutation (f:formula) (deriv : labeled_clause_list) : Prop :=
    a_rat_derivation f deriv /\ In [] (associated_formula f deriv).



  Lemma check_a_rat_derivation_is_correct:
    forall f:formula, forall c:labeled_clause_list, 
      check_a_rat_derivation f c = true -> a_rat_derivation f c.
  Proof.
    intro f.
    induction c.
    simpl.
    intro.
    apply a_empty_rat_derivation.

    intro.
    simpl in H.
    destruct a.
    destruct l.
    apply a_add_rat_derivation.
    apply IHc.
    destruct check_a_rat_derivation.
    reflexivity.
    simpl in H.
    assumption.
    
    destruct redundancy_check.
    reflexivity.
    destruct check_a_rat_derivation.
    simpl in H.
    assumption.
    simpl in H.
    assumption.
    
    apply a_del_rat_derivation.
    apply IHc in H.
    assumption.
  Qed.

  Lemma or_one_true:
    forall b1 b2, b1 || b2 = true -> b1 = true \/ b2 = true.
  Proof.
    intros.
    destruct b1.
    left.
    reflexivity.
    auto.
  Qed.



  Lemma redundancy_check_prop:
    forall f c, redundancy_check f c = true -> ~satisfiable (c::f) -> ~satisfiable f.
  Proof.
    intros.
    unfold redundancy_check in H.
    simpl in H.
    destruct c.
    apply rup_correct in H.
    apply entails_empty_clause in H.
    assumption.

    assert (RUP_check f (l :: c) = true \/ RUP_check f (l :: c) <> true).
    tauto.
    destruct H1.
    apply rup_correct in H1.
    intro.
    destruct H2.
    assert (satF x f).
    intuition.
    apply H1 in H2.
    apply H0.
    exists x.
    intro.
    intro.
    simpl in H4.
    destruct H4.
    rewrite <- H4.
    intuition.
    intuition.

    assert (RAT2_check f (l :: c) l = true \/ RAT2_check f (l :: c) l <> true).
    tauto.
    destruct H2.
    apply RAT2_check_prop in H2.
    apply rat2_preserve_sat in H2.
    rewrite H2.
    assumption.
    exfalso.

    destruct (RUP_check f (l :: c)).
    auto.
    destruct (RAT2_check f (l :: c) l ).
    auto.
    simpl in H.
    inversion H.
  Qed.

  Lemma rat_derivation_invariant:
    forall (f : formula) (deriv : labeled_clause_list),
      a_rat_derivation f deriv -> ~satisfiable (associated_formula f deriv) -> ~satisfiable f.
  Proof.
    intros f.
    induction deriv.
    intro.
   

    (* Base Case *)
    intros.
    simpl in H0.
    assumption.

    intro.
    destruct a.
    destruct l.
    
    intro.
    simpl in H0.

    inversion H.

    apply redundancy_check_prop with (f:=(associated_formula f deriv))(c:=c) in H0.
    apply IHderiv.
    assumption.
    assumption.
    assumption.

    (* deletion *)
    inversion H.
    intro.
    apply IHderiv.
    assumption.
    simpl in H4.
    apply lem4_general in H4.
    assumption.
  Qed.
  


  Lemma a_rat_refutation_implies_unsat:
    forall f deriv, a_rat_refutation f deriv -> ~satisfiable f.
  Proof.
    unfold a_rat_refutation.
    intros f deriv H.
    destruct H as [H1 H2].
    apply rat_derivation_invariant in H1. 
    assumption.
    apply In_is_entailed in H2.
    apply entails_empty_clause in H2.
    assumption.
  Qed.


  Function check_a_rat_refutation (f:formula) (c:labeled_clause_list) : bool :=
    if (in_dec clause_eq_dec [] (associated_formula f c)) then
      (check_a_rat_derivation f c) else false.
  

  Theorem check_rat_implies_unsat:
    forall f:formula, forall c:labeled_clause_list, 
      check_a_rat_refutation f c = true -> ~satisfiable f.
  Proof.
    intros.
    unfold check_a_rat_refutation in H.
    destruct in_dec in H.
    apply a_rat_refutation_implies_unsat with (deriv:=c).
    apply check_a_rat_derivation_is_correct in H.
    unfold a_rat_refutation.
    intuition.
    exfalso.
    inversion H.
  Qed.

  (* Addition: RUP_check intros  the same assumption ALA *)
  (* Two different files: one for only RAT/ALA/RUP, and one for checker *)

  (* look for all clauses: either ignore clause, add one complementary literal or add all complementary literal *)
  (* Unfinished, does not parse:
  Function ala (f : formula) (c:clause) = map (fun d => ) f
  *)

End SAT.
Recursive Extraction a_rup_derivation.
Recursive Extraction check_a_rup_refutation.
Recursive Extraction check_a_rat_refutation.
