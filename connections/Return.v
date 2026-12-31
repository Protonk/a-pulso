From Stdlib Require Import Reals.
Open Scope R_scope.

(* Fix the force throughout. Arc v t means that v solves its equation
   on [s,t]. Only closed prefixes of u strictly before T are given. *)
Section Return.
Context {State : Type}.
Variables (s T : R) (u : R -> State) (a : State).
Variable Arc : (R -> State) -> R -> Prop.
Hypotheses (ordered : s < T) (initial : u s = a).
Hypothesis prefixes : forall t, s <= t < T -> Arc u t.
Hypothesis restrict_arc : forall v t, s <= t < T -> Arc v T -> Arc v t.
Hypothesis unique : forall v w t, s <= t < T ->
  Arc v t -> Arc w t -> v s = w s -> v t = w t.

Definition agrees (v : R -> State) := forall t, s <= t < T -> v t = u t.
Definition joins := exists v, agrees v /\ Arc v T.
Definition full := exists v, v s = a /\ Arc v T.

Lemma agreement v : v s = a -> Arc v T -> agrees v.
Proof.
  intros start arc t ht. apply (unique v u t ht).
  - exact (restrict_arc v t ht arc).
  - exact (prefixes t ht).
  - rewrite start, initial. reflexivity.
Qed.

Lemma join_full : joins <-> full.
Proof.
  split.
  - intros [v [agree arc]]. exists v. split.
    + rewrite (agree s (conj (Rle_refl s) ordered)). exact initial.
    + exact arc.
  - intros [v [start arc]]. exists v. exact (conj (agreement v start arc) arc).
Qed.

(* The option records a chosen arc and discount, or certifies absence.
   Only a tested value has a zero extension. *)
Variable endpoint : option (R * State).
Hypothesis received : forall p b, endpoint = Some (p,b) ->
  exists v, v s = a /\ Arc v T /\ v T = b.
Hypothesis absent : endpoint = None -> ~full.
Hypothesis discount : forall p b, endpoint = Some (p,b) -> 0 < p.

Definition at_end (b : State) := exists p, endpoint = Some (p,b).
Definition present := exists b, at_end b.
Definition tested (f : State -> R) :=
  match endpoint with Some (p,b) => p * f b | None => 0 end.

Lemma join_endpoint : joins <-> present.
Proof.
  rewrite join_full. split.
  - intro arc. case_eq endpoint.
    + intros [p b] e. exists b, p. exact e.
    + intro e. contradiction (absent e arc).
  - intros [b [p e]]. destruct (received p b e) as [v [start [arc _]]].
    exists v. exact (conj start arc).
Qed.

Lemma tested_pos f : 0 < tested f <-> exists b, at_end b /\ 0 < f b.
Proof.
  split.
  - unfold tested. case_eq endpoint.
    + intros [p b] e pos. exists b. split.
      * exists p. exact e.
      * apply (Rmult_lt_reg_l p _ _ (discount p b e)). rewrite Rmult_0_r. exact pos.
    + intros _ h. contradiction (Rlt_irrefl _ h).
  - intros [b [[p e] pos]]. unfold tested. rewrite e.
    exact (Rmult_lt_0_compat _ _ (discount p b e) pos).
Qed.

(* §1.39.4. The analytic inputs identify the trace on a join and
   characterize joining by a recurring bound on the third norm. *)
Context {Rows : Type}.
Variables (rows : State -> Rows) (trace : Rows).
Hypothesis identify : forall b c, rows b = rows c -> b = c.
Hypothesis trace_eq : forall v, agrees v -> Arc v T -> trace = rows (v T).

Lemma endpoint_rows b : at_end b <-> trace = rows b /\ joins.
Proof.
  split.
  - intros [p e]. destruct (received p b e) as [v [start [arc <-]]].
    pose proof (agreement v start arc) as agree. split.
    + exact (trace_eq v agree arc).
    + exists v. exact (conj agree arc).
  - intros [row join]. destruct (proj1 join_endpoint join) as [c [p e]].
    destruct (received p c e) as [v [start [arc <-]]].
    rewrite (identify b (v T)) by
      (rewrite <- row; exact (trace_eq v (agreement v start arc) arc)).
    exists p. exact e.
Qed.

Variable norm3 : State -> R.
Definition cofinal := exists K, forall l, l < T ->
  exists t, s <= t < T /\ l < t /\ norm3 (u t) <= K.
Hypothesis recurring : joins <-> cofinal.

Theorem named_endpoint b : at_end b <-> trace = rows b /\ cofinal.
Proof. rewrite endpoint_rows, recurring. reflexivity. Qed.

(* §1.42.17 supplies the strict threshold criterion for each fixed r. *)
Variable rate : R -> R -> R.
Definition below r := exists l, l < T /\ forall t, l < t < T ->
  sqrt (T - t) * rate r t < 1 / 262144000.
Hypothesis threshold : forall r, s <= r < T -> (joins <-> below r).

Lemma matched_endpoint r (hr : s <= r < T) : below r <-> present.
Proof. rewrite <- (threshold r hr). exact join_endpoint. Qed.

Lemma endpoint_test r (hr : s <= r < T) :
  below r <-> 0 < tested (fun _ => 1).
Proof.
  rewrite (matched_endpoint r hr), tested_pos. split.
  - intros [b e]. exists b. exact (conj e Rlt_0_1).
  - intros [b [e _]]. exists b. exact e.
Qed.

(* A cancelling kick attains one at every state. *)
Variables (pay : State -> State -> R) (cancel : State -> State).
Hypothesis bounded : forall d b, pay d b <= 1.
Hypothesis cancels : forall b, pay (cancel b) b = 1.

Definition peak (m : R) :=
  (exists d, tested (pay d) = m) /\ forall d, tested (pay d) <= m.

Lemma kick_peak : peak (tested (fun _ => 1)).
Proof.
  unfold peak, tested. case_eq endpoint.
  - intros [p b] e. split.
    + exists (cancel b). rewrite cancels. reflexivity.
    + intro d. apply Rmult_le_compat_l.
      * exact (Rlt_le _ _ (discount p b e)).
      * exact (bounded d b).
  - intros _. split.
    + exists a. reflexivity.
    + intro d. exact (Rle_refl _).
Qed.

Theorem matched_peak r (hr : s <= r < T) :
  below r <-> exists m, 0 < m /\ peak m.
Proof.
  rewrite (endpoint_test r hr). split.
  - intro pos. exists (tested (fun _ => 1)). exact (conj pos kick_peak).
  - intros [m [pos [[d hit] _]]]. rewrite <- hit in pos.
    exact (Rlt_le_trans _ _ _ pos (proj2 kick_peak d)).
Qed.

(* §1.3.18. The extra test asks about a free future from the trace. *)
Variables (G : State -> R) (global : State -> Prop).
Hypothesis free : forall b, 0 < G b <-> global b.

Theorem switch_off r (hr : s <= r < T) :
  0 < tested G <-> below r /\ exists b, trace = rows b /\ global b.
Proof.
  rewrite tested_pos, <- (threshold r hr). split.
  - intros [b [e pos]]. destruct (proj1 (endpoint_rows b) e) as [row join].
    split. exact join. exists b. exact (conj row (proj1 (free b) pos)).
  - intros [join [b [row future]]]. exists b. split.
    + exact (proj2 (endpoint_rows b) (conj row join)).
    + exact (proj2 (free b) future).
Qed.
End Return.

From Connections Require Import Questions.

(* §§1.3.18 and 1.5.1. At a missing endpoint every kick reads zero.
   The fallback names a question only. It supplies no velocity. *)
Section Comparison.
Context {State : Type}.
Variables (pay : State -> State -> R) (cancel : State -> State).
Hypothesis bounded : forall d b, pay d b <= 1.
Hypothesis unit : forall d b, pay d b = 1 <-> d = cancel b.
Hypothesis injective : forall b c, cancel b = cancel c -> b = c.

Definition preferred (x : option (R * State)) (fallback : State) :=
  match x with Some (_,b) => cancel b | None => fallback end.

Theorem endpoint_recovery (x y : option (R * State)) (dx dy : State)
    (hx : forall p b, x = Some (p,b) -> 0 < p)
    (hy : forall q c, y = Some (q,c) -> 0 < q) :
  let same := fun d => tested x (pay d) = tested y (pay d) in
  same (preferred x dx) /\ same (preferred y dy) <-> x = y.
Proof.
  cbv zeta. split; [intros [left right] | intros ->; split; reflexivity].
  assert (wins : forall b, pay (cancel b) b = 1).
  { intro b. apply unit. reflexivity. }
  pose proof (proj2 (kick_peak dx x hx pay cancel bounded wins) (preferred y dy)) as xy.
  pose proof (proj2 (kick_peak dy y hy pay cancel bounded wins) (preferred x dx)) as yx.
  destruct x as [[p b]|], y as [[q c]|]; cbn [preferred tested] in left, right.
  - assert (only : forall d, p * pay d b = p * 1 -> d = cancel b).
    { intros d hit. apply unit. apply (Rmult_eq_reg_l p); [exact hit |].
      exact (Rgt_not_eq _ _ (hx p b eq_refl)). }
    destruct (Questions.peak_recovery
      (fun d => p * pay d b) (fun d => q * pay d c) (cancel b) (cancel c)
      (p * 1) (q * 1) (f_equal (Rmult p) (wins b)) (f_equal (Rmult q) (wins c))
      xy yx only left right) as [kicks weights].
    rewrite !Rmult_1_r in weights. now rewrite weights, (injective b c kicks).
  - rewrite wins, Rmult_1_r in left. contradiction (Rgt_not_eq _ _ (hx p b eq_refl) left).
  - rewrite wins, Rmult_1_r in right. contradiction (Rlt_not_eq _ _ (hy q c eq_refl) right).
  - reflexivity.
Qed.
End Comparison.
