import APulso.FourierProducts

/-! The first empty row beyond an exposed edge. In `incoming u k i`, the
transporting key is `k-i` and the transported key is `i`. -/

namespace APulso.EmptyEdge
open APulso.Brocot APulso.FourierProducts
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure

variable {p q k : Lattice} {d : ℕ}

private theorem length_sq (r : Lattice) :
    length r ^ 2 = (r.1 : ℝ)^2 + (r.2.1 : ℝ)^2 + (r.2.2 : ℝ)^2 := by
  norm_num [length, EuclideanSpace.real_norm_sq_eq, vector, Fin.sum_univ_three, Matrix.cons_val_two]

/-- The two transporters have the same length. Their partners differ in
squared length by d−1 times the squared chord. -/
theorem rate_gap (hk : k = d • p + q) (hlen : length p = length q) :
    incomingDecay k (k-q) - incomingDecay k (k-p) = ((d : ℝ)-1) * length (p-q)^2 := by
  have same : length p ^ 2 = length q ^ 2 := by rw [hlen]
  rw [reversed, reversed, hk]
  simp only [incomingDecay, length_sq, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd] at same ⊢
  simp only [nsmul_eq_mul]
  push_cast
  linear_combination ((d : ℝ)-1) * same

/-- Transport by q has the strictly larger rate from degree two onward. -/
theorem rate_lt (hk : k = d • p + q) (hlen : length p = length q)
    (hd : 2 ≤ d) (hne : p ≠ q) :
    incomingDecay k (k-p) < incomingDecay k (k-q) := by
  rw [← sub_pos, rate_gap hk hlen]
  have h : (1 : ℝ) < d := by exact_mod_cast (show 1 < d from hd)
  exact mul_pos (sub_pos.mpr h)
    (sq_pos_of_pos (zero_lt_one.trans_le (frequency_gap (sub_ne_zero.mpr hne))))

/-- The occupied keys reach at most level d. The keys that can transport
to k are below level one except possibly for p and q. At level d+1 the
output is empty, and only these two transporters can contribute. -/
theorem support {u : State} {ℓ : Lattice →+ ℝ} (hk : k = d • p + q)
    (hp : ℓ p = 1) (hq : ℓ q = 1) (rows : ∀ j, u.val j ≠ 0 → ℓ j ≤ (d : ℝ))
    (wind : ∀ r, factor (k-r) (u.val r) ≠ 0 → ℓ r < 1 ∨ r = p ∨ r = q) :
    u.val k = 0 ∧ ∀ i, i ≠ k-p → i ≠ k-q → incoming u k i = 0 := by
  have height : ℓ k = (d : ℝ) + 1 := by rw [hk, map_add, map_nsmul, hp, hq, nsmul_eq_mul, mul_one]
  constructor
  · by_contra h
    linarith [rows k h]
  intro i ip iq
  rw [incoming_eq]
  by_cases hi : u.val i = 0
  · rw [hi, map_zero]
  have zero : factor i (u.val (k-i)) = 0 := by
    by_contra h
    rcases wind (k-i) (by rwa [sub_sub_cancel]) with lt | eq | eq
    · rw [map_sub] at lt
      linarith [rows i hi]
    · exact ip (by rw [← eq, sub_sub_cancel])
    · exact iq (by rw [← eq, sub_sub_cancel])
  change factor i (u.val (k-i)) • projection k (u.val i) = 0
  rw [zero, zero_smul]

end APulso.EmptyEdge
