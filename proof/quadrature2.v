(** * CFEM.quadrature2:  Computation of quadrature error bounds *)
From mathcomp Require Import boot order algebra all_classical reals all_analysis.
Import numFieldNormedType.Exports.
From mathcomp.algebra Require Import ring_tactic.
From Stdlib Require Import FunctionalExtensionality.
From mathcomp.zify Require Import ssrZ zify.
Import measurable_realfun MeasurableRopen.
Import Order.TTheory GRing.Theory Num.Theory GRing.
From mathcomp Require Import polydiv. Import Pdiv.CommonRing.

From CFEM Require Import quadrature.

(* TODO: try Set Implicit Arguments. *)
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope R_scope.
Local Open Scope order_scope.
Local Open Scope ring_scope.
Open Scope classical_set_scope.

(** ** Bound the different between g(x) and g(x+y) in the interval lo,hi. *)

Section R.
Context {R : realType}.
Context (lo hi: R).
Context (Hlo_hi: is_true (lo < hi)).

Notation mu := (@lebesgue_measure R).

Definition fbound (g: R -> R) fb := forall x : R, x \in `[lo, hi]%R -> `| g x | <= fb.
Definition deriv_bound (f: R -> R) (b: R) := forall x, x \in `[lo, hi]%R ->
   derivable f x 1 /\ (`| derive1 f x | <= b).

Lemma fine_itv (x y: R) :
  0 <= y -> fine (mu `[x, x + y]) = y.
Proof.
move=> y0.
rewrite lebesgue_measure_itv/= ltEereal/=.
move: y0; rewrite le_eqVlt => /orP[/eqP<-|y0].
  by rewrite addr0 ltxx.
by rewrite ltrDl y0 -EFinD addrAC subrr add0r.
Qed.

Let g_max_deriv_oneway (d : R) (g : R -> R) (x y : R) :
  deriv_bound g d ->
  0 < y -> x \in `[lo, hi]%R -> x + y \in `[lo, hi]%R ->
  `| g (x + y) - g x | <= `| y * d |.
Proof.
move=> Hd Hpos Hx Hy.
have H1 z : z \in `]x, x + y[%R -> is_derive z 1 g (g^`() z).
  move=> zxy.
  have /Hd[/derivableP] : z \in `[lo, hi]%R.
    by apply: subset_itv zxy; rewrite bnd_simp ?(itvP Hx) ?(itvP Hy).
  by rewrite derive1E.
have H2 : {within `[x, x + y], continuous g}.
  apply: derivable_within_continuous => /= z xzy.
  have [|//] := Hd z.
  by apply: subset_itv xzy; rewrite bnd_simp ?(itvP Hx) ?(itvP Hy).
have [|c cxy ->] := MVT _ H1 H2; first by rewrite ltrDl.
rewrite (addrC x y) addrK !normrM mulrC ler_wpM2l//.
have [|_] := Hd c.
  by apply: subset_itv cxy; rewrite bnd_simp ?(itvP Hx) ?(itvP Hy).
by move/le_trans; apply; exact: ler_norm.
Qed.

Lemma g_max_deriv (d : R) (g : R -> R) (x y : R) :
  deriv_bound g d ->
  x \in `[lo, hi]%R -> x + y \in `[lo, hi]%R ->
  `| g (x + y) - g x | <= `| y * d |.
Proof.
move=> Hd Hx Hy.
have [y0|y0|->] := ltgtP y 0.
- rewrite -[in g x](addrK y x) distrC.
  rewrite -[leRHS]normrN -mulNr.
  by rewrite (g_max_deriv_oneway _ _ _ _ Hd) ?oppr_gt0// addrK.
- exact: g_max_deriv_oneway Hd _ _ _.
- by rewrite addr0 subrr mul0r.
Qed.

End R.

Import Legendre.
Require Import Interval.Tactic.
From mathcomp Require Import Rstruct Rstruct_topology.
Import trigo.

Local Notation R := (RbaseSymbolsImpl_R__canonical__reals_Real).
(* Local Notation R := (Rdefinitions.R : realType).
   this looks better but breaks Ltac gauss_legendre_error_bounder *)

 Notation "∫" := intgal.

(* Because [derivable] is not locked, many simple kinds of proofs will tend to blow up.
  See this: https://rocq-prover.zulipchat.com/#narrow/channel/237666-math-comp-analysis/topic/very.20slow.20unification.20failure.2C.20derivable_sin.2C.20derivable_cos/with/612359969
  So at (* this line *) below, we must explicitly [apply H] instead of doing [assumption] or [auto].
  And also, Hint Resolve databases won't work.
*)


(* NB: lo = -1, hi = 1 *)
Lemma g_max_deriv_specialized (d : R) (g : R -> R) (x y : R) :
  deriv_bound lo hi g d ->
  x \in `[lo, hi]%R -> x + y \in `[lo, hi]%R -> `| g (x + y) - g x | <= `| y | * d.
Proof.
move=> Hd Hx Hy.
have [d0|d0] := ltP d 0.
  have [|g01] := Hd 0; first by rewrite /lo /hi in_itv/= lerN10 ler01.
  have /[apply] := le_lt_trans _ d0.
  by rewrite normr_lt0.
by rewrite -(ger0_norm d0) -normrM; exact: (g_max_deriv lo hi).
Qed.

Lemma derive1M (f g: R -> R) (x: R) :
  derivable f x 1 ->
  derivable g x 1 ->
  (f  \* g)^`()%classic x = f x * g^`()%classic x + f^`()%classic x * g x.
Proof.
intros.
progress simpl.
rewrite ?derive1E.
rewrite deriveM.
apply H.  (* this line *)   (* see comment above *)
apply H0.
f_equal.
rewrite mulrC.
rewrite /scale //.
Qed.

(*Definition derivable_itvoo (a b : itv_bound R) (f : R -> R) :=
  {in Interval a b, forall x, derivable f x 1}.*)

(*Definition derivable_itvoo (a b : R) (f : R -> R) :=
  {in `]a, b[%R, forall x, derivable f x 1}.*)

Definition everywhere_derivable (f : R -> R) := forall x, derivable f x 1.

Lemma derive1M_ (f g: R -> R) :
  everywhere_derivable f ->
  everywhere_derivable g ->
   (  (f \* g)^`() =  f \* g^`() \+  f^`()  \* g )%classic.
Proof.
intros.
extensionality x.
rewrite derive1M; auto.
Qed.

Lemma derive1_cst': forall {d} [V : normedModType d R] (k : V) (t : R), 
   (fun=> k)^`()%classic t = 0.
Proof. intros; apply derive1_cst. Qed.

Lemma derive1_cos : cos^`() = \- sin :> (R -> R).
Proof.
extensionality x.
rewrite derive1E.
destruct (mathcomp.analysis.elementary_functions.trigonometry_functions.is_derive_cos x).
auto.
Qed.

Lemma derive1_sin: @derive1 _ R _ sin = cos.
Proof.
extensionality x.
rewrite derive1E.  
destruct (mathcomp.analysis.elementary_functions.trigonometry_functions.is_derive_sin x).
auto.
Qed.

Lemma derive1_add: forall (f g : R -> R), 
  everywhere_derivable f ->
  everywhere_derivable g ->
  (f \+ g)^`() = f^`() \+ g^`().
Proof.
intros.
extensionality x.
rewrite /= ?derive1E.
rewrite deriveD; auto.
Qed.

Lemma derive1_opp: forall (f : R -> R), 
  everywhere_derivable f->
  @derive1 _ R _ (\- f) = \- (@derive1 _ R _ f).
Proof.
intros.
extensionality x.
rewrite /= ?derive1E.
rewrite deriveN //.
Qed.

Lemma opp_funK: forall f: R -> R, opp_fun (opp_fun f) = f.
Proof.
intros.
extensionality x.
simpl.
rewrite opprK //.
Qed.

Lemma ev_deriv_cos: everywhere_derivable cos.
Proof.
intro.
apply derivable_cos.
Qed.

Lemma ev_deriv_sin:  everywhere_derivable sin.
Proof.
intro.
apply derivable_sin.
Qed.

Lemma range_Rabs: forall x, is_true (-1 <= x <= 1) -> Rdefinitions.Rle (Rbasic_fun.Rabs x) 1.
Proof.
intros.
apply Stdlib.Rabs_def1_le; apply /RleP.
lra.
change (is_true (- 1 <= x)). lra.
Qed.

Lemma derivE_rev :
forall (p : {poly Num_RealField__to__GRing_NzSemiRing R}),
 (horner p)^`()%classic = horner p^`().
Proof. intros. symmetry. apply derivE. Qed.

Lemma ev_deriv_horner: forall p: {poly R}, everywhere_derivable (horner p).
Proof.
intros. intro. apply @derivable_horner.
Qed.

Lemma ev_derivD: forall  (f g: R -> R),
    everywhere_derivable f -> everywhere_derivable g -> everywhere_derivable (f \+ g).
Proof.
intros. intro.
exact: derivableD.
Qed.

Lemma ev_derivB: forall  (f g: R -> R),
    everywhere_derivable f -> everywhere_derivable g -> everywhere_derivable (f \- g).
Proof.
intros. intro.
exact: derivableB.
Qed.

Lemma ev_derivN: forall (f : R -> R),
    everywhere_derivable f -> everywhere_derivable (\- f).
Proof.
intros. intro. apply @derivableN; auto.
Qed.

Lemma ev_derivM: forall (f g: R -> R),
    everywhere_derivable f -> everywhere_derivable g -> everywhere_derivable (f \* g).
Proof.
intros. intro. apply @derivableM; auto.
Qed.

Lemma ev_deriv_cst: forall (c: R),
    everywhere_derivable (functions.cst c).
Proof.
intros. intro. apply derivable_cst.
Qed.

Ltac derivable := 
  with_strategy opaque [derivable]  
  solve [repeat first
    [ simple apply ev_deriv_cos
    | simple apply ev_deriv_sin
    | simple apply ev_deriv_horner
    | simple apply ev_derivD
    | simple apply ev_derivB
    | simple apply ev_derivN 
    | simple apply ev_derivM 
    | simple apply ev_deriv_cst 
   ]].


Definition r_deriv := (@deriv0, @derivMn, @derivZ, @derivMz, @deriv_mulC, @derivXn, @derivX, @derivC, @derivXsubC, @derivMXaddC, @derivMNn, @derivM, @derivD, @derivB, @derivN, @deriv_exp).

Definition r_derive1 := (derive1_cos, derive1_sin, derivE_rev, derivMXaddC, derivC,
         @horner0_ext R).

Import Rewriting. 

Ltac rewrite_derive1_bottom_up := 
 match goal with
  |  |- context [derive1 (mul_fun ?f ?g)] => 
         lazymatch f with context [derive1] => fail | _ => idtac end;
         lazymatch g with context [derive1] => fail | _ => idtac end;
         rewrite (derive1M_ f g); [ derivable .. | ]
  |  |- context [derive1 (add_fun ?f ?g)] => 
         lazymatch f with context [derive1] => fail | _ => idtac end;
         lazymatch g with context [derive1] => fail | _ => idtac end;
         rewrite (derive1_add f g); [ derivable .. | ]
  |  |- context [derive1 (opp_fun ?f)] => 
         lazymatch f with context [derive1] => fail | _ => idtac end;
         rewrite (derive1_opp f); [ derivable .. | ]
 end.

Ltac rewrite_derive := 
  repeat (
  simpl;
  first [rewrite !(r_derive1, r_ring, r_lift, opp_funK)
         | rewrite_derive1_bottom_up
         ]).

Lemma true_andb_e1: forall [A B],
 is_true (andb A B) -> is_true A.
Proof.
intros. red in H. rewrite Bool.andb_true_iff in H. apply H.
Qed.

Lemma true_andb_e2: forall [A B],
 is_true (andb A B) -> is_true B.
Proof.
intros. red in H. rewrite Bool.andb_true_iff in H. apply H.
Qed.

Lemma conj': forall A B C, (A /\ B -> C) -> (A -> B -> C).
Proof. tauto. Qed.

(* TODO: shorten using RealsE *)
Ltac prepare_for_interval :=
lazymatch goal with |- is_true (?A <= ?B <= ?C) => 
    let H0 := fresh "H0" in let H1 := fresh "H1" in 
   assert (H0: Rdefinitions.Rle A B /\ Rdefinitions.Rle B C);
    [ | destruct H0 as [H0 H1]; move :H0 => /RleP H0; move :H1 => /RleP H1; rewrite H0 H1 // ]
 | _ => idtac
 end;
lazymatch goal with
 |  |- is_true (@Order.lt _ RbaseSymbolsImpl_R__canonical__Order_Preorder _ _) => apply /RltbP
 |  |- is_true (@Order.le _ RbaseSymbolsImpl_R__canonical__Order_Preorder _ _) => apply /RlebP
 |  |- _ => idtac
end;
repeat match goal with 
|  H: is_true (?A ?B) |- _ => 
   move :(true_andb_e2 H);  first [move /RltbP | move /RlebP];
   move :(true_andb_e1 H);  first [move /RltbP | move /RlebP];
   apply conj'; clear H
end;
change nmodule.Algebra.zero with (Raxioms.INR O)  in *;
repeat change (GRing.mul ?A ?B) with (Rdefinitions.Rmult A B) in *;
repeat change (nmodule.Algebra.opp ?A) with (Rdefinitions.Ropp A) in *;
repeat change (nmodule.Algebra.add ?A ?B) with (Rdefinitions.Rplus A  B) in *;
repeat change (GRing.inv ?A) with (Rdefinitions.Rinv A)%R in *;
rewrite -?Rstruct_topology.RealsE;
rewrite ?RIneq.INR_IZR_INZ; simpl BinInt.Z.of_nat;
repeat match goal with |- _ -> _ => intro end.

Definition gauss_pt (n: 'I_5) (i: 'I_n) :=
      tuple.tnth (@ROOTS_vals  R lo hi w n (LR_roots n (nth_iseq some_legendre_roots n))) i.

Lemma gauss_pt_range: forall (n : 'I_5) (i : 'I_n),  -1 <= gauss_pt n i <= 1.
 Proof.
 move => [n Hn] [i Hi]; simpl in *.
destruct n as [ | [ | [ | [ | [ |] ]]]]; try Lia.lia;
destruct i as [ | [ | [ | [ | [ |] ]]]]; try Lia.lia;
 rewrite /gauss_pt /tnth /=;
 clear; try lra.
all: prepare_for_interval; interval.
Qed.

Definition gauss_wt (n: 'I_5) (i: 'I_n) :=
 tuple.tnth (@GW_vals R _ (nth_iseq some_gauss_weights n)) i.

Lemma gauss_wt_range: forall (n : 'I_5) (i : 'I_n), 0 <= gauss_wt n i <= 2.
 Proof.
 move => [n Hn] [i Hi]; simpl in *.
destruct n as [ | [ | [ | [ | [ |] ]]]]; try Lia.lia;
destruct i as [ | [ | [ | [ | [ |] ]]]]; try Lia.lia;
 rewrite /gauss_wt /tnth /=;
 clear; try lra;
 prepare_for_interval;interval.
Qed.

Definition r_intgal_C := (@intgal_linearN, @r_intgal, @intgal_C, @hornerC').

Definition legendre_integral2 (n: nat) : Type := {s : Real.sort R |  ∫ (fun x : Real.sort R => (legendre n).[x] ^ 2) = s }.

Ltac prove_legendre_integral2 :=
change (fun x : _ => exprz (?A x) 2) with (mul_fun A A);
rewrite -hornerM';
rewrite ?(@mulrD  (poly_polynomial__canonical__GRing_PzSemiRing _)) -?mulrA ?r_intgal;
repeat match goal with |- context [ 'X * polyC ?a ] => rewrite ?(pull_left (polyC a)) end;
repeat match goal with |- context [ 'X * (polyC ?a * _)] => rewrite ?(pull_left (polyC a)) end;
rewrite ?r_intgal;
lra.

Definition legendre_integral2_iseq : iseq legendre_integral2 5.
repeat eapply i_cons; try apply i_nil.
- exists (128/11025); rewrite Legendre_poly_4;  abstract prove_legendre_integral2.
- exists (8/175); rewrite Legendre_poly_3; abstract prove_legendre_integral2.
- exists (8/45); rewrite Legendre_poly_2; abstract prove_legendre_integral2.
- exists (2/3);  rewrite Legendre_poly_1; abstract prove_legendre_integral2.
- exists 2; rewrite Legendre_poly_0; abstract prove_legendre_integral2.
Defined.

Import BinInt.
Notation IZR := (Rdefinitions.IZR).

Ltac eval_legendre_integral2 :=
match goal with |- context [@legendre ?R ?N] => 
   let n := eval compute in N in change (@legendre R N) with (@legendre R n);
    let x := fresh "x" in let e := fresh "e" in let H := fresh in 
    destruct (nth_iseq legendre_integral2_iseq (@Ordinal 5 n isT)) as [x e] eqn:H;
    injection H; clear H; move => H; rewrite {}e -{}H; clear x
end.

Ltac gauss_legendre_error_bounder := 
let x := fresh "x" in let H := fresh in intros x H;
eval_legendre_integral2;
let j := fresh "j" in set j := factorial _; compute in j; subst j;
simpl derive1n;
match goal with |- is_true (_ <= ?A) => set j := A end;
rewrite_derive;
rewrite ?r_deriv ?r_ring ?hornerE /= ?r_ring ?mulrN ?mulNr ?opprK ?r_ring ler_norml;
subst j;
prepare_for_interval; 
interval with (i_bisect x).

From Corelib Require Derive.



Definition quadrature_error_bound' (f: R -> R) (n: 'I_5) (b: R) : Prop :=
    forall x: R, (-1 <= x <= 1)%R -> 
     `| f^`(2 * n) x | /  ((factorial (2*n))%:R *  ∫ (fun x => (horner (legendre n) x)^2))  <= 
       b.

Lemma qeb_helper: forall x y z : R, 
   is_true (0 < z) ->
   is_true (`| x / z | <= y) -> is_true (`| x | <= y * z).
Proof.
intros * ?.
rewrite -{2}(gtr0_norm H).
rewrite -ler_pdivrMr; auto.
rewrite normr_gt0.
lra.
rewrite /Num.norm /mul /inv /=.
rewrite Rbasic_fun.Rabs_mult.
intro H0.
rewrite -Rbasic_fun.Rabs_inv.
apply H0.
Qed.

Lemma qeb_helper2: forall a b c d : Z,
 0 <= a -> 0 < b -> 0 <= c -> 0 < d ->
  a * d <= b * c ->
 IZR a / IZR b <= IZR c / IZR d.
Proof.
intros.
assert (Order.le (IZR (a * d)) (IZR (b *  c))).
apply /RleP.
apply RIneq.IZR_le.
rewrite -Z.leb_le.
apply H3.
rewrite ?RIneq.mult_IZR in H4.
change (Rdefinitions.RbaseSymbolsImpl.Rmult ?A ?B) with (mul A B) in H4.
assert (0 <= IZR a).
rewrite -R0E. apply /RleP. apply RIneq.IZR_le. rewrite -Z.leb_le //.
assert (0 < IZR b).
rewrite -R0E. apply /RltP. apply RIneq.IZR_lt. rewrite -Z.ltb_lt //.
assert (0 <= IZR c).
rewrite -R0E. apply /RleP. apply RIneq.IZR_le. rewrite -Z.leb_le //.
assert (0 < IZR d).
rewrite -R0E. apply /RltP. apply RIneq.IZR_lt. rewrite -Z.ltb_lt //.
clear H H0 H1 H2 H3.
rewrite ler_pdivrMr //.
rewrite mulrC mulrA.
rewrite ler_pdivlMr //.
Qed.

Ltac quadrature_error_deriver := 
let x := fresh "x" in let H := fresh in intros x H;
eval_legendre_integral2;
let j := fresh "j" in set j := factorial _; compute in j; subst j;
apply qeb_helper; [ lra | ];
simpl derive1n;
rewrite_derive;
rewrite ?r_deriv ?r_ring ?hornerE /= ?r_ring ?mulrN ?mulNr ?opprK ?r_ring;
prepare_for_interval;
apply /RleP;
let H0 := fresh in 
match goal with |- Rdefinitions.Rle ?A ?B => subst B; interval_intro A upper with (i_bisect x, i_depth 15) as H0 end;
match type of H0 with Rdefinitions.Rle _ (Rdefinitions.Rdiv ?A ?B) =>
  change (Rdefinitions.Rdiv ?A ?B) with (A/B) in H0
end;
apply H0.

Derive error_1_0_1 in (@quadrature_error_bound R (horner ((1/2)%:P *(1-'X)) \* cos) (@Ordinal 5 1 isT) error_1_0_1)
 as prove_error_1_0_1.
Proof. quadrature_error_deriver. Qed.

Goal error_1_0_1 <= IZR 461 / IZR 1000.
Proof. apply qeb_helper2; lia. Qed.

(* Our test case is the product of a Lagrange shape function (1/2)*(1-x) with some 
  spatial transformation, in this case cosine. *)


Derive error_1_0_2 in (@quadrature_error_bound R (horner ((1/2)%:P *(1-'X)) \* cos) (@Ordinal 5 2 isT)  error_1_0_2)
 as prove_error_1_0_2.
Proof. quadrature_error_deriver. Qed.

Goal error_1_0_2 <= IZR 0165 / IZR 10000.
Proof. apply qeb_helper2; lia. Qed.

Derive error_1_0_3 in (@quadrature_error_bound R (horner ((1/2)%:P *(1-'X)) \* cos) (@Ordinal 5 3 isT)  error_1_0_3)
 as prove_error_1_0_3.
Proof. quadrature_error_deriver. Qed.

Goal error_1_0_3 <= IZR 000195 / IZR 1000000.
Proof. apply qeb_helper2; lia. Qed.



