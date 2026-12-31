From Stdlib Require Import List Reals Lia Lra.
Import ListNotations.
Open Scope R_scope.

Fixpoint total {Row : Type} (rows : list Row) (f : Row -> R) : R :=
  match rows with
  | [] => 0
  | p :: rest => f p + total rest f
  end.

(* §1.42.3. Match by row before summing. The signed error is f minus g. *)
Lemma same_rows {Row : Type} (rows : list Row) (f g err : Row -> R) :
  (forall p, In p rows -> f p - g p = err p) ->
  Rabs (total rows f - total rows g) <= total rows (fun p => Rabs (err p)).
Proof.
  induction rows as [|p rest ih]; simpl; intro local.
  - rewrite Rminus_diag, Rabs_R0. lra.
  - specialize (ih (fun q h => local q (or_intror h))).
    replace (f p + total rest f - (g p + total rest g))
      with (err p + (total rest f - total rest g))
      by (rewrite <- (local p (or_introl eq_refl)); ring).
    eapply Rle_trans; [apply Rabs_triang | lra].
Qed.

Local Lemma total_sub {Row : Type} (rows : list Row) (f g : Row -> R) :
  total rows (fun p => f p - g p) = total rows f - total rows g.
Proof. induction rows; simpl; lra. Qed.

(* §1.42.4. At each p use its chosen date in all three readings.
   work is d_p = -W_p(y_p,T). trace is the limiting square.
   integral is the signed integral of f_p - 2 lambda_p e_p. *)
Lemma three_totals {Row : Type} (rows : list Row)
    (extra work energy trace gain overlap integral : Row -> R) :
  (forall p, In p rows -> extra p - work p = 2 * gain p - overlap p) ->
  (forall p, In p rows -> work p - (energy p - trace p) = integral p) ->
  Rabs (total rows extra - total rows work) <=
    total rows (fun p => Rabs (2 * gain p - overlap p)) /\
  Rabs (total rows work - (total rows energy - total rows trace)) <=
    total rows (fun p => Rabs (integral p)).
Proof.
  intros score balance. split.
  - exact (same_rows rows extra work _ score).
  - rewrite <- total_sub. exact (same_rows rows work _ integral balance).
Qed.

Local Lemma close_limits (f g err : nat -> R) (d : R) :
  (forall n, Rabs (f n - g n) <= err n) -> Un_cv err 0 ->
  (Un_cv f d <-> Un_cv g d).
Proof.
  intros bound small. split; intros limit eps pos;
    assert (half : eps / 2 > 0) by lra;
    destruct (limit _ half) as [i hi]; destruct (small _ half) as [j hj];
    exists (Nat.max i j); intros n late;
    specialize (hi n (ltac:(lia))); specialize (hj n (ltac:(lia)));
    specialize (bound n); unfold Rdist in *; rewrite Rminus_0_r in hj;
    pose proof (Rle_abs (err n)).
  - replace (g n - d) with (g n - f n + (f n - d)) by ring.
    rewrite Rabs_minus_sym in bound.
    eapply Rle_lt_trans; [apply Rabs_triang | lra].
  - replace (f n - d) with (f n - g n + (g n - d)) by ring.
    eapply Rle_lt_trans; [apply Rabs_triang | lra].
Qed.

(* Finite lists may change with n. The analytic estimates enter as
   absolute error limits. Restoring the full energy target also uses
   convergence of the listed trace mass to the desired mass. *)
Theorem three_limits {Row : Type} (rows : nat -> list Row)
    (extra work energy gain overlap integral : nat -> Row -> R)
    (trace : Row -> R) (d mass : R) :
  (forall n p, In p (rows n) -> extra n p - work n p = 2 * gain n p - overlap n p) ->
  (forall n p, In p (rows n) -> work n p - (energy n p - trace p) = integral n p) ->
  Un_cv (fun n => total (rows n) (fun p => Rabs (2 * gain n p - overlap n p))) 0 ->
  Un_cv (fun n => total (rows n) (fun p => Rabs (integral n p))) 0 ->
  Un_cv (fun n => total (rows n) trace) mass ->
  (Un_cv (fun n => total (rows n) (extra n)) d <->
   Un_cv (fun n => total (rows n) (work n)) d) /\
  (Un_cv (fun n => total (rows n) (work n)) d <->
   Un_cv (fun n => total (rows n) (energy n)) (mass + d)).
Proof.
  intros score balance small first trace_limit.
  pose proof (fun n => three_totals (rows n) (extra n) (work n) (energy n)
    trace (gain n) (overlap n) (integral n) (score n) (balance n)) as bounds.
  split.
  - exact (close_limits _ _ _ d (fun n => proj1 (bounds n)) small).
  - rewrite (close_limits (fun n => total (rows n) (work n))
      (fun n => total (rows n) (energy n) - total (rows n) trace)
      _ d (fun n => proj2 (bounds n)) first).
    split; intro limit.
    + intros eps pos.
      destruct (CV_plus _ _ _ _ trace_limit limit eps pos) as [N tail].
      exists N. intros n late. specialize (tail n late).
      replace (total (rows n) trace +
        (total (rows n) (energy n) - total (rows n) trace))
        with (total (rows n) (energy n)) in tail by ring.
      exact tail.
    + replace d with (mass + d - mass) by ring.
      exact (CV_minus _ _ _ _ limit trace_limit).
Qed.

(* Equal lengths and eventual inclusion of every positive row still
   permit a unit discrepancy. The very same function is read twice. *)
Definition through (n : nat) := seq 1 n.
Definition skipping (n : nat) := seq 1 (n - 1) ++ [S n].
Definition pulse (n p : nat) : R := if Nat.eq_dec p (S n) then 1 else 0.

Local Lemma misses n (rows : list nat) :
  ~ In (S n) rows -> total rows (pulse n) = 0.
Proof.
  induction rows as [|p rest ih]; simpl; intro absent; [reflexivity |].
  rewrite ih by tauto. unfold pulse. destruct (Nat.eq_dec p (S n)); [tauto | lra].
Qed.

Lemma different_rows n (positive : (0 < n)%nat) :
  NoDup (through n) /\ NoDup (skipping n) /\
  length (through n) = length (skipping n) /\
  total (through n) (pulse n) = 0 /\ total (skipping n) (pulse n) = 1.
Proof.
  unfold through, skipping. repeat split.
  - apply seq_NoDup.
  - apply NoDup_app.
    + apply seq_NoDup.
    + constructor; [simpl; tauto | constructor].
    + intros p inside. rewrite in_seq in inside. simpl. intuition lia.
  - rewrite length_app, !length_seq. simpl. lia.
  - apply misses. rewrite in_seq. lia.
  - assert (append : forall l, total (l ++ [S n]) (pulse n) = total l (pulse n) + 1).
    { induction l as [|p rest ih]; simpl.
      - unfold pulse. destruct (Nat.eq_dec (S n) (S n)); [lra | congruence].
      - lra. }
    rewrite append, misses by (rewrite in_seq; lia). lra.
Qed.

Lemma escapes p (positive : (0 < p)%nat) :
  exists N, forall n, (N <= n)%nat ->
    In p (through n) /\ In p (skipping n) /\ pulse n p = 0.
Proof.
  exists (S p). intros n late. unfold through, skipping, pulse.
  rewrite in_app_iff, !in_seq. destruct (Nat.eq_dec p (S n)); intuition lia.
Qed.

(* §1.42.6. A reading can contain both works, the square and both
   rates. Supply their half-period agreement and one real component
   of the second coefficient shared by the two strips. *)
Theorem different_dates {Row Reading : Type} (first second : Row)
    (date : Row -> R) (read : Row -> R -> Reading) (coeff : Row -> R -> R) :
  (forall p, date p = 3/8 \/ date p = 7/8) ->
  date first = 3/8 -> date second = 7/8 ->
  (forall p, read p (7/8) = read p (3/8)) ->
  (forall t, 0 <= t <= 1 -> coeff first t = coeff second t) ->
  coeff first (3/8) <> 0 -> coeff second (7/8) = - coeff first (3/8) ->
  (forall p, read p (date p) = read p (3/8)) /\
  ~ (exists t, 0 <= t <= 1 /\ forall p, coeff p t = coeff p (date p)).
Proof.
  intros choices early late periodic shared nonzero flip. split.
  - intro p. destruct (choices p) as [e|e]; rewrite e; [reflexivity | apply periodic].
  - intros [t [inside all]]. specialize (shared t inside).
    rewrite (all first), (all second), early, late, flip in shared.
    apply nonzero. lra.
Qed.

From Connections Require Questions.

(* §1.42.4. After deleting fixed finite sets, m,n and p,q are the
   remaining work totals. Finite interchange supplies one common
   subtraction within each run. The two amounts need not agree.
   Keep both traces by setting removed = 0. If also masking the
   traces, supply the squared separation removed from s separately. *)
Theorem remaining_price {X : Type} (f g : X -> R) (x y : X)
    (e d h s removed a b m n p q : R) :
  (exists u, m + u = 2*a + 2*d /\ n + u = 2*a + d) ->
  (exists v, p + v = 2*b + 2*h /\ q + v = 2*b + h) ->
  0 <= removed <= s ->
  f x = d -> f y + removed = d + s -> g y = h -> g x + removed = h + s ->
  ((exists z, Rabs (z - f x) <= e /\ Rabs (z - g x) <= e) /\
   (exists z, Rabs (z - f y) <= e /\ Rabs (z - g y) <= e) <->
   Rabs ((m - n) - (p - q)) + (s - removed) <= 2 * e).
Proof.
  intros [u [hm hn]] [v [hp hq]] hs fx fy gy gx.
  rewrite (Connections.Questions.work_price f g x y e d h (s - removed) a b
    (m + u) (n + u) (p + v) (q + v)) by lra.
  replace (m + u - (n + u)) with (m - n) by ring.
  replace (p + v - (q + v)) with (p - q) by ring.
  reflexivity.
Qed.
