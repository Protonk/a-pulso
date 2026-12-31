From Stdlib Require Import Reals Lra ZArith.
From Connections Require Import Questions.
Open Scope R_scope.

(* At launch the only possible horizontal keys are ±H, H = (0,1,0).
   Both have real coefficient s. Store real and imaginary parts at
   Vj = (1,j,0). The opposite keys carry the conjugates. *)
Record launch := Launch {
  s : R;
  c0 : R * R;
  c1 : R * R;
  c2 : R * R
}.

(* For neighbouring rows p and q this is Re(conj(q) * (-i s p)).
   Both orders use the same real shear. *)
Definition transfer (u : launch) (p q : R * R) :=
  s u * (snd p * fst q - fst p * snd q).

Definition first_edge u := transfer u (c0 u) (c1 u).
Definition second_edge u := transfer u (c1 u) (c2 u).

Definition work0 u := transfer u (c1 u) (c0 u).
Definition work1 u := first_edge u + transfer u (c2 u) (c1 u).
Definition work2 u := second_edge u.

(* Production counts conjugates. Each cut takes only one sign and
   counts rates of squares, hence twice the row work. *)
Definition production u := 2 * (work0 u + 2 * work1 u + 5 * work2 u).
Definition old_cut u := -(2 * work2 u).
Definition enlarged u := -(2 * (work1 u + work2 u)).

(* V1 is the only possible destination from the singleton V2.
   Keep its signed lattice address in the record. *)
Definition landing u (q : Z * Z * Z) :=
  let '(x,y,z) := q in
  if (Z.eqb x 1 && Z.eqb y 1 && Z.eqb z 0)%bool
  then 2 * transfer u (c2 u) (c1 u) else 0.

Inductive key := Wind | V0 | V1 | V2.

(* Each deletion starts afresh and removes a conjugate pair. *)
Definition remove (u : launch) (k : key) :=
  match k with
  | Wind => Launch 0 (c0 u) (c1 u) (c2 u)
  | V0 => Launch (s u) (0,0) (c1 u) (c2 u)
  | V1 => Launch (s u) (c0 u) (0,0) (c2 u)
  | V2 => Launch (s u) (c0 u) (c1 u) (0,0)
  end.

Definition drop u k := production u - production (remove u k).

(* §§1.16.1, 1.41.1 and 1.20.2. Two signed transfers suffice for
   the works, both cuts and the production lost in each deletion. *)
Theorem two_edges u :
  let a := first_edge u in let b := second_edge u in
  work0 u = -a /\ work1 u = a - b /\ work2 u = b /\
  production u = 2*a + 6*b /\ old_cut u = -2*b /\ enlarged u = -2*a /\
  forall k, drop u k =
    match k with
    | Wind | V1 => -enlarged u - 3 * old_cut u
    | V0 => -enlarged u
    | V2 => -3 * old_cut u
    end.
Proof.
  destruct u as [h [x y] [p q] [r t]].
  cbv [production old_cut enlarged drop work0 work1 work2 first_edge second_edge
       transfer remove s c0 c1 c2 fst snd].
  repeat split; try ring.
  destruct k; cbn; ring.
Qed.

(* §1.6.2. One fixed question, answered from the public record alone.
   Equality of the two records forces the same prediction. *)
Definition readable {X : Type} (x y : X) (a b e : R) :=
  exists read : X -> R, Rabs (read x - a) <= e /\ Rabs (read y - b) <= e.

Local Lemma price {X : Type} (x y : X) (a b m r e : R) :
  x = y -> a = m + r -> b = m - r -> 0 <= r ->
  (readable x y a b e <-> r <= e) /\
  Rabs (m - a) = r /\ Rabs (m - b) = r.
Proof.
  intros same ha hb hr. subst y.
  assert (shared : readable x x a b e <->
      exists z, Rabs (z - a) <= e /\ Rabs (z - b) <= e).
  { split.
    - intros [read ok]. exists (read x). exact ok.
    - intros [z ok]. exists (fun _ => z). exact ok. }
  rewrite shared, one_word, (Rabs_pos_eq (a - b)) by lra.
  rewrite (Rabs_minus_sym m a), !Rabs_pos_eq by lra.
  split; [split | split]; lra.
Qed.

(* §1.16.1. Convert b_j = i^j c_j back to the launch coefficients. *)
Definition relay h := Launch 16 (h,0) (0,-4) (-2,0).
Definition cut_record u := (old_cut u, landing u).

Local Lemma relay_cuts h :
  old_cut (relay h) = -256 /\ enlarged (relay h) = -128*h.
Proof.
  destruct (two_edges (relay h)) as [_ [_ [_ [_ [old [new _]]]]]].
  assert (edges : first_edge (relay h) = 64*h /\ second_edge (relay h) = 128).
  { cbv [first_edge second_edge transfer relay s c0 c1 c2 fst snd]. split; ring. }
  rewrite old, new, (proj1 edges), (proj2 edges). split; ring.
Qed.

(* §1.41.1. Give the reader the old cut and every landing. The
   question asks for the cut with V1 inserted at this same launch. *)
Theorem helper_price (e : R) :
  let u := relay 1 in let v := relay 2 in
  cut_record u = cut_record v /\
  enlarged u = -128 /\ enlarged v = -256 /\
  (readable (cut_record u) (cut_record v) (enlarged u) (enlarged v) e <-> 64 <= e) /\
  Rabs (-192 - enlarged u) = 64 /\ Rabs (-192 - enlarged v) = 64.
Proof.
  cbv zeta. destruct (relay_cuts 1) as [o1 n1], (relay_cuts 2) as [o2 n2].
  assert (same : cut_record (relay 1) = cut_record (relay 2)).
  { unfold cut_record. rewrite o1, o2. reflexivity. }
  split; [exact same |]. split; [lra |]. split; [lra |].
  apply price; [exact same | lra | lra | lra].
Qed.

Definition square (v : R * R) := fst v ^ 2 + snd v ^ 2.
Definition sizes u := (s u ^ 2, square (c0 u), square (c1 u), square (c2 u)).
Definition gain1 u := work1 u - 2 * square (c1 u).
Definition middle_record u := (sizes u, gain1 u).

(* §1.20.1. Both transfers reverse when the middle sign changes. *)
Definition middle sign := Launch 10 (0,10) (10*sign,0) (0,-10).

Local Lemma middle_readings sign :
  work1 (middle sign) = 0 /\ drop (middle sign) V1 = 8000*sign /\
  old_cut (middle sign) = -2000*sign.
Proof.
  destruct (two_edges (middle sign)) as [_ [w [_ [_ [old [new lost]]]]]].
  assert (edges : first_edge (middle sign) = 1000*sign /\
                  second_edge (middle sign) = 1000*sign).
  { cbv [first_edge second_edge transfer middle s c0 c1 c2 fst snd]. split; ring. }
  rewrite w, (lost V1), old, new, (proj1 edges), (proj2 edges). repeat split; ring.
Qed.

(* §1.20.2. Only sizes and the middle gain are public here. Adding
   the earlier cut to that record would identify the sign exactly. *)
Theorem middle_price (e : R) :
  let u := middle 1 in let v := middle (-1) in
  middle_record u = middle_record v /\ old_cut u <> old_cut v /\
  drop u V1 = 8000 /\ drop v V1 = -8000 /\
  (readable (middle_record u) (middle_record v) (drop u V1) (drop v V1) e <-> 8000 <= e) /\
  Rabs (0 - drop u V1) = 8000 /\ Rabs (0 - drop v V1) = 8000.
Proof.
  cbv zeta.
  destruct (middle_readings 1) as [w1 [d1 o1]], (middle_readings (-1)) as [w2 [d2 o2]].
  assert (size : square (c1 (middle 1)) = square (c1 (middle (-1)))).
  { cbv [square c1 middle fst snd]. ring. }
  assert (same : middle_record (middle 1) = middle_record (middle (-1))).
  { unfold middle_record, sizes, gain1. rewrite size, w1, w2. reflexivity. }
  split; [exact same |]. split; [lra |]. split; [lra |]. split; [lra |].
  apply price; [exact same | lra | lra | lra].
Qed.

(* Include h = 0 at launch. The two extremes set the price and the
   midpoint predicts the remaining enlarged cut exactly. *)
Theorem three_launches (e : R) :
  let u := relay 0 in let v := relay 1 in let w := relay 2 in
  let fits := fun (read : _ -> R) r =>
    Rabs (read (cut_record u) - enlarged u) <= r /\
    Rabs (read (cut_record v) - enlarged v) <= r /\
    Rabs (read (cut_record w) - enlarged w) <= r in
  cut_record u = cut_record w /\ cut_record v = cut_record w /\
  enlarged u = 0 /\ enlarged v = -128 /\ enlarged w = -256 /\
  ((exists read, fits read e) <-> 128 <= e) /\ fits (fun _ => -128) 128.
Proof.
  cbv beta zeta.
  destruct (relay_cuts 0) as [_ n0], (relay_cuts 1) as [_ n1], (relay_cuts 2) as [o2 n2].
  assert (same : forall h, cut_record (relay h) = cut_record (relay 2)).
  { intro h. unfold cut_record. rewrite (proj1 (relay_cuts h)), o2. reflexivity. }
  destruct (price _ _ (enlarged (relay 0)) (enlarged (relay 2)) (-128) 128 e
    (same 0)) as [cost [left right]]; try lra.
  split; [apply same |]. split; [apply same |].
  split; [lra |]. split; [lra |]. split; [lra |].
  assert (mid : Rabs (-128 - enlarged (relay 1)) = 0) by (rewrite Rabs_pos_eq; lra).
  split.
  - split.
    + intros [read [lo [_ hi]]]. apply cost. exists read. exact (conj lo hi).
    + intro enough. exists (fun _ => -128). repeat split; lra.
  - repeat split; lra.
Qed.
