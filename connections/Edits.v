From Stdlib Require Import Reals Lra.
From Connections Require Import Questions.
Open Scope R_scope.

(* §1.5.3 at half-life. Use the two coefficients along U_i and U_j,
   with i distinct from j. The matching history uses only U_j.
   Each coast halves both coefficients. Its action uses their sum of
   absolute values, after combining terms on the same frequency. *)
Definition middle : R := (-1/16)/2 + (1 + 1/2)/16.
Definition closing : R := -(1/2)/16.
Definition half_action (mass : R) := (1 - (1/2)^2) * mass^2 / 2.

Definition matched_end (r : R) := (0, (middle - r)/2 + closing).
Definition separate_end (r : R) := (middle/2 + closing, -r/2).
Definition matched_cost (r : R) := half_action (Rabs (middle - r)).
Definition separate_cost (r : R) := half_action (Rabs middle + Rabs (-r)).

Lemma second_coasts (r : R) : 0 < r <= 1/24 ->
  matched_cost r = 3 * (1/16 - r)^2 / 8 /\
  separate_cost r = 3 * (1/16 + r)^2 / 8.
Proof.
  intro hr. unfold matched_cost, separate_cost, half_action, middle.
  rewrite Rabs_Ropp, !Rabs_pos_eq by lra. split; field.
Qed.

(* The first coast is common. G is the fresh reading at the endpoint.
   The wave formula in §1.1.8 gives positivity at the one point used. *)
Definition log_price (cost fresh : R) :=
  - ln (exp (- (half_action (1/16) + cost)) * fresh).

Theorem edited_price (r e : R) (G : R * R -> R) :
  0 < r <= 1/24 -> 0 < G (0, -r/2) ->
  let a := log_price (separate_cost r) (G (separate_end r)) in
  let b := log_price (matched_cost r) (G (matched_end r)) in
  separate_end r = (0, -r/2) /\ matched_end r = (0, -r/2) /\
  G (separate_end r) = G (matched_end r) /\
  a - b = 3*r/32 /\
  ((exists z, Rabs (z - a) <= e /\ Rabs (z - b) <= e) <-> 3*r/64 <= e).
Proof.
  intros hr live a b.
  assert (sep : separate_end r = (0, -r/2)).
  { unfold separate_end, middle, closing. f_equal; field. }
  assert (hit : matched_end r = (0, -r/2)).
  { unfold matched_end, middle, closing. f_equal; field. }
  assert (gap : a - b = 3*r/32).
  { destruct (second_coasts r hr) as [left right].
    unfold a, b, log_price. rewrite sep, hit, left, right.
    rewrite !ln_mult by (apply exp_pos || exact live).
    rewrite !ln_exp. field. }
  split; [exact sep |]. split; [exact hit |].
  split; [now rewrite sep, hit |]. split; [exact gap |].
  rewrite one_word, gap, Rabs_pos_eq by lra. split; intro; lra.
Qed.

(* §1.6.9. Unit weights on a single wave. Asking just the two
   cancelling kicks does not bound the fresh answer at zero. *)
Definition wave (a d : R) := exp (- ((a + d)^2)/2).

Theorem missing_target :
  let f := wave (7/8) in
  let g := wave (9/8) in
  let E := 1 - exp (-1/32) in
  Rabs (f (-7/8) - g (-7/8)) = E /\
  Rabs (f (-9/8) - g (-9/8)) = E /\
  1/2 <= f 0 /\ 1/2 <= g 0 /\ 2*E < 1/2 * Rabs (f 0 - g 0).
Proof.
  intros f g E.
  assert (q : 431 / 512 < exp (-81 / 512)).
  { pose proof (exp_ineq1 (-81/512) ltac:(lra)). lra. }
  assert (half : 1/2 < exp (-81/128)).
  { replace (-81/128) with ((-81/512 + -81/512) + (-81/512 + -81/512)) by field.
    rewrite !exp_plus.
    assert (h : (431/512)^2 < exp (-81/512) * exp (-81/512)) by nra.
    nra. }
  assert (gap : 1/8 < exp (-49/128) - exp (-81/128)).
  { replace (-49/128) with (-81/128 + 1/4) by field.
    rewrite exp_plus. pose proof (exp_ineq1 (1/4) ltac:(lra)). nra. }
  assert (e : 0 < E < 1/32).
  { unfold E. pose proof (exp_ineq1 (-1/32) ltac:(lra)).
    pose proof (exp_increasing (-1/32) 0 ltac:(lra)) as lt. rewrite exp_0 in lt. lra. }
  unfold f, g, wave.
  replace (- ((7/8 + -7/8)^2)/2) with 0 by field.
  replace (- ((9/8 + -7/8)^2)/2) with (-1/32) by field.
  replace (- ((7/8 + -9/8)^2)/2) with (-1/32) by field.
  replace (- ((9/8 + -9/8)^2)/2) with 0 by field.
  replace (- ((7/8 + 0)^2)/2) with (-49/128) by field.
  replace (- ((9/8 + 0)^2)/2) with (-81/128) by field.
  rewrite exp_0, (Rabs_minus_sym (exp (-1/32)) 1).
  unfold E in *. rewrite !Rabs_pos_eq by lra. repeat split; lra.
Qed.

(* §§1.5.1 and 1.5.3. Unit weight, with coordinates along disjoint
   shear modes of the same radius. The kick (u,v) adds to (x,y)
   before the wave law sums the two absolute coefficients. *)
Definition shear_reply (x y u v : R) := wave (Rabs (x + u)) (Rabs (y + v)).

Theorem fixed_kicks :
  let f := shear_reply 0 1 in
  let g := shear_reply 0 (-1) in
  f 1 0 = exp (-2) /\ g 1 0 = exp (-2) /\
  f (-1) 0 = exp (-2) /\ g (-1) 0 = exp (-2) /\
  f 0 (-1) = 1 /\ g 0 (-1) = exp (-2) /\ exp (-2) < 1.
Proof.
  intros f g. unfold f, g, shear_reply, wave.
  replace (-1 + -1) with (-2) by ring.
  rewrite !Rplus_0_l, !Rplus_0_r, Rplus_opp_r, Rabs_R0, Rabs_R1.
  replace (Rabs (-1)) with 1 by (rewrite Rabs_left; lra).
  replace (Rabs (-2)) with 2 by (rewrite Rabs_left; lra).
  replace (- ((1 + 1)^2)/2) with (-2) by field.
  replace (- ((0 + 2)^2)/2) with (-2) by field.
  replace (- ((0 + 0)^2)/2) with 0 by field.
  rewrite exp_0. repeat split. rewrite <- exp_0. apply exp_increasing. lra.
Qed.
