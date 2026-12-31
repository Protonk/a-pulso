From Stdlib Require Import Reals Lra.
Open Scope R_scope.

Local Lemma abs_bound (a e : R) : Rabs a <= e <-> -e <= a <= e.
Proof.
  unfold Rabs. destruct (Rcase_abs a); split; intros; lra.
Qed.

(* §1.6.2. One question, two possible answers and one prediction. *)
Lemma one_word (a b e : R) :
  (exists z, Rabs (z - a) <= e /\ Rabs (z - b) <= e) <->
  Rabs (a - b) <= 2 * e.
Proof.
  rewrite abs_bound. split.
  - intros [z [ha hb]]. rewrite abs_bound in ha, hb. split; lra.
  - intro h. exists ((a + b) / 2). rewrite !abs_bound. split; split; lra.
Qed.

(* The questions x and y may depend on the pair of tables. On this
   pair of questions f peaks at x and g peaks at y. Each signed bound
   controls the missing side of the absolute bound at the other point. *)
Lemma two_anchors {X : Type} (f g : X -> R) (x y : X) (e : R) :
  f y <= f x -> g x <= g y ->
  (Rabs (f x - g x) <= e /\ Rabs (f y - g y) <= e <->
   f x - g x <= e /\ g y - f y <= e).
Proof.
  intros hf hg. rewrite !abs_bound. split; intros; split; lra.
Qed.

(* §§1.5.1 and 1.6.9. At the two cancelling kicks the peak heights
   are the discounts accumulated up to the respective cuts. *)
Lemma discount {X : Type} (f g : X -> R) (x y : X) (e p q : R) :
  f x = p -> g y = q -> f y <= p -> g x <= q ->
  Rabs (f x - g x) <= e /\ Rabs (f y - g y) <= e ->
  Rabs (p - q) <= e.
Proof.
  intros fx gy fy gx. rewrite two_anchors by lra.
  rewrite abs_bound. intros [hx hy]. split; lra.
Qed.

(* For exact agreement, uniqueness in just one table identifies the kick. *)
Lemma peak_recovery {X : Type} (f g : X -> R) (x y : X) (p q : R) :
  f x = p -> g y = q -> f y <= p -> g x <= q ->
  (forall z, f z = p -> z = x) ->
  f x = g x -> f y = g y -> x = y /\ p = q.
Proof.
  intros fx gy fy gx unique hx hy.
  assert (heights : Rabs (p - q) <= 0).
  { apply (discount f g x y 0 p q fx gy fy gx).
    rewrite !abs_bound. split; split; lra. }
  rewrite abs_bound in heights. split.
  - symmetry. apply unique. lra.
  - lra.
Qed.

(* §1.6.9. At a third question k (the zero kick) the entries give
   the discounted fresh readings u and v. Only p needs the floor m. *)
Lemma zero_kick {X : Type} (f g : X -> R) (x y k : X) (e p q m u v : R) :
  f x = p -> g y = q -> f y <= p -> g x <= q ->
  Rabs (f x - g x) <= e /\ Rabs (f y - g y) <= e ->
  f k = p * u -> g k = q * v -> Rabs (f k - g k) <= e ->
  0 <= m <= p -> 0 <= v <= 1 ->
  m * Rabs (u - v) <= 2 * e.
Proof.
  intros fx gy fy gx anchors fk gk hk floor hv.
  pose proof (discount f g x y e p q fx gy fy gx anchors) as weights.
  rewrite fk, gk in hk.
  apply Rle_trans with (p * Rabs (u - v)).
  - apply Rmult_le_compat_r; [apply Rabs_pos | lra].
  - assert (hp : 0 <= p) by lra.
    rewrite <- (Rabs_pos_eq p hp), <- Rabs_mult.
    replace (p * (u - v)) with ((p * u - q * v) + (q - p) * v) by ring.
    eapply Rle_trans; [apply Rabs_triang |].
    rewrite Rabs_mult, (Rabs_minus_sym q p), (Rabs_pos_eq v) by lra.
    pose proof (Rabs_pos (p - q)). nra.
Qed.

(* §1.39.3, (92). The traces minimize the distance tables. Swap the
   anchors in two_anchors. Each cross reading adds the same squared
   separation s to its own minimum, d or h. *)
Lemma distance {X : Type} (f g : X -> R) (x y : X) (e d h s : R) :
  0 <= s -> f x = d -> f y = d + s -> g y = h -> g x = h + s ->
  (Rabs (f x - g x) <= e /\ Rabs (f y - g y) <= e <->
   Rabs (d - h) + s <= e).
Proof.
  intros hs fx fy gy gx. rewrite and_comm, (two_anchors f g y x e) by lra.
  assert (shift : Rabs (d - h) + s <= e <-> Rabs (d - h) <= e - s) by lra.
  rewrite shift, abs_bound. split; intros; split; lra.
Qed.

(* §§1.6.2 and 1.39.3. Exactly two candidates share the word. The
   reader can change the prediction when the question changes. *)
Lemma trace_price {X : Type} (f g : X -> R) (x y : X) (e d h s : R) :
  0 <= s -> f x = d -> f y = d + s -> g y = h -> g x = h + s ->
  ((exists z, Rabs (z - f x) <= e /\ Rabs (z - g x) <= e) /\
   (exists z, Rabs (z - f y) <= e /\ Rabs (z - g y) <= e) <->
   Rabs (d - h) + s <= 2 * e).
Proof.
  intros. rewrite !one_word. apply distance; assumption.
Qed.

(* §1.42.4. Supply the limit of the absolute sum of work and the sum
   of the absolute row limits, in this order, at a fixed earlier date. *)
Lemma work_loss (a d before after : R) :
  before = 2 * a + 2 * d -> after = 2 * a + d -> before - after = d.
Proof. intros. lra. Qed.

(* The two pairs of work totals (m,n) and (p,q) must use the same
   respective defects d and h as the two distance tables. *)
Lemma work_price {X : Type} (f g : X -> R) (x y : X)
    (e d h s a b m n p q : R) :
  0 <= s -> f x = d -> f y = d + s -> g y = h -> g x = h + s ->
  m = 2 * a + 2 * d -> n = 2 * a + d ->
  p = 2 * b + 2 * h -> q = 2 * b + h ->
  ((exists z, Rabs (z - f x) <= e /\ Rabs (z - g x) <= e) /\
   (exists z, Rabs (z - f y) <= e /\ Rabs (z - g y) <= e) <->
   Rabs ((m - n) - (p - q)) + s <= 2 * e).
Proof.
  intros hs fx fy gy gx hm hn hp hq.
  rewrite (work_loss a d m n hm hn), (work_loss b h p q hp hq).
  apply trace_price; assumption.
Qed.

(* A table on two questions, true and false. In the second test the
   reader can choose either candidate's answer anew at each question. *)
Theorem candidate_price (e : R) :
  let f := fun x : bool => if x then 0 else 1 in
  let g := fun x : bool => if x then 1 else 0 in
  let fits := fun x z => Rabs (z - f x) <= e /\ Rabs (z - g x) <= e in
  let pick := fun x => fits x (f x) \/ fits x (g x) in
  (((exists z, fits true z) /\ (exists z, fits false z)) <-> 1 / 2 <= e) /\
  (pick true /\ pick false <-> 1 <= e).
Proof.
  intros f g fits pick. split.
  - unfold fits. rewrite (trace_price f g true false e 0 0 1) by (cbn [f g]; lra).
    rewrite (Rabs_pos_eq (0 - 0)) by lra. lra.
  - unfold pick, fits. cbn [f g]. rewrite !abs_bound. intuition lra.
Qed.
