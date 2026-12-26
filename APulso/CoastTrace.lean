import APulso.KickOrders

/-! Recover every transfer order in every row from the trace of the
observed row on any interval of positive length. The proof follows
finite diagonals of constant transfer order plus row index. -/

namespace APulso.Nine
open Set Filter DrivenRows
noncomputable section

variable {h : ℝ → ℝ} {s H J : ℝ}

theorem order_reflect (h : ℝ → ℝ) (s : ℝ) (k : ℕ) (m : ℤ) (t : ℝ) :
    order h s k (-m) t = order h s k m t := by
  induction k generalizing m t with
  | zero =>
    simp only [order, Int.cast_neg, neg_sq,
      show (-m = 1 ∨ -m = -1) ↔ (m = 1 ∨ m = -1) by omega]
  | succ k ih =>
    have eq : transfer s (order h s k) (-m) = transfer s (order h s k) m := by
      funext x
      simp only [transfer, show -m-1 = -(m+1) by omega, show -m+1 = -(m-1) by omega, ih]
      rw [add_comm]
    simp only [order, Int.cast_neg, neg_sq, eq]

private theorem transfer_deriv (ch : Continuous h) (s : ℝ) (k : ℕ) (m : ℤ) (t : ℝ) :
    HasDerivAt (order h s (k+1) m)
      (-(1+(m:ℝ)^2) * order h s (k+1) m t + transfer s (order h s k) m t) t :=
  response_deriv _ _ (transfer_cont (order_cont ch s k) m) t

private def Rate (y : ℝ → ℝ) (β H J : ℝ) : Prop :=
  ∀ t ∈ Ioo H J, HasDerivAt y (β * y t) t

private theorem inner_rows (ch : Continuous h)
    (k : ℕ) (quiet : ∀ l ≤ k+1, ∀ t ∈ Ioo H J, order h s l 1 t = 0) :
    (∀ t ∈ Ioo H J, order h s k 2 t = -order h s k 0 t) ∧
    Rate (order h s k 2) (-1) H J := by
  have pair (t : ℝ) (ht : t ∈ Ioo H J) : order h s k 2 t = -order h s k 0 t := by
    have zero : HasDerivAt (order h s (k+1) 1) 0 t := by
      apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu using quiet (k+1) le_rfl u hu
    have law := (transfer_deriv ch s k 1 t).unique zero
    norm_num [quiet (k+1) le_rfl t ht, transfer, Real.exp_ne_zero] at law
    linarith
  have center : Rate (order h s k 0) (-1) H J := by
    intro t ht
    cases k with
    | zero =>
      rw [show order h s 0 0 = fun _ => 0 by funext; simp [order],mul_zero]
      exact hasDerivAt_const _ _
    | succ n =>
      apply (transfer_deriv ch s n 0 t).congr_deriv
      simp [transfer,order_reflect h s n 1 t,quiet n (by omega) t ht]
  refine ⟨pair,fun t ht => ?_⟩
  apply ((center t ht).neg.congr_deriv (show -(-1 * order h s k 0 t) =
    -1 * order h s k 2 t by rw [pair t ht]; ring)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu using pair u hu

/-- Along a diagonal on which the interior neighbor has already vanished,
a step outward turns rate β into β+1. At order zero the entire remaining
diagonal has to vanish. -/
private theorem trace_diagonal (ch : Continuous h) (k : ℕ) (m : ℤ) (hm : 2 ≤ m)
    (lower : ∀ (l : ℕ) (i : ℤ), 1 ≤ i → l+i < k+m →
      ∀ t ∈ Ioo H J, order h s l i t = 0)
    (β : ℝ) (hb : -1 ≤ β) (rate : Rate (order h s k m) β H J) :
    ∀ (l : ℕ) (i : ℤ), m ≤ i → l+i = k+m →
      ∀ t ∈ Ioo H J, order h s l i t = 0 := by
  induction k generalizing m β with
  | zero =>
    intro l i hi hli t _
    rw [show l = 0 by omega, order, if_neg (by omega)]
  | succ k ih =>
    let c := 2 * (β + (1+(m:ℝ)^2))
    have cp : 0 < c := by
      have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
      unfold c
      nlinarith
    have shift (t : ℝ) (ht : t ∈ Ioo H J) :
        order h s k (m+1) t = c * Real.exp (t-s) * order h s (k+1) m t := by
      have law := (transfer_deriv ch s k m t).unique (rate t ht)
      rw [transfer, lower k (m-1) (by omega) (by omega) t ht, zero_add, Real.exp_neg] at law
      have p := Real.exp_pos (t-s)
      unfold c
      field_simp at law
      linarith only [law]
    have step : Rate (order h s k (m+1)) (β+1) H J := by
      intro t ht
      have d := ((((hasDerivAt_id' t).sub_const s).exp.const_mul c).mul (rate t ht))
      have eq : order h s k (m+1) =ᶠ[nhds t]
          fun x => c * Real.exp (x-s) * order h s (k+1) m x := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx using shift x hx
      apply (d.congr_of_eventuallyEq eq).congr_deriv
      rw [shift t ht]
      ring
    have done := ih (m+1) (by omega) (fun l i hi hli => lower l i hi (by omega))
      (β+1) (by linarith) step
    intro l i hi hli t ht
    rcases hi.eq_or_lt with rfl|gt
    · rw [show l = k+1 by omega]
      have bad := done k (m+1) (by omega) (by omega) t ht
      rw [shift t ht] at bad
      exact (mul_eq_zero.mp bad).resolve_left (mul_pos cp (Real.exp_pos _)).ne'
    exact done l i (by omega) (by omega) t ht

/-- Reading the first N+2 even orders suffices for all diagonals up to
2N+1. The extra order gives the derivative needed to see row zero. -/
theorem coast_trace_through (ch : Continuous h) (HJ : H < J) (N : ℕ)
    (quiet : ∀ n ≤ N+1, ∀ t ∈ Icc H J, order h s (2*n) 1 t = 0)
    (k : ℕ) (m : ℤ) (bound : k + m.natAbs ≤ 2*N+1) (t : ℝ) (ht : t ∈ Icc H J) :
    order h s k m t = 0 := by
  have one (l : ℕ) (hl : l ≤ 2*N+2) (x : ℝ) (hx : x ∈ Ioo H J) : order h s l 1 x = 0 := by
    by_cases p : l % 2 = 0
    · convert quiet (l/2) (by omega) x ⟨hx.1.le,hx.2.le⟩ using 2
      omega
    exact order_parity _ _ _ _ (by omega) _
  have diag (d : ℕ) (hd : d ≤ 2*N+3) : ∀ (l : ℕ) (i : ℤ), 1 ≤ i → l+i = d →
      ∀ x ∈ Ioo H J, order h s l i x = 0 := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro l i hi hli
      rcases hi.eq_or_lt with eq|gt
      · rw [← eq]
        exact one l (by omega)
      apply trace_diagonal ch (d-2) 2 le_rfl _ (-1) le_rfl
        (inner_rows ch (d-2) (fun j hj => one j (by omega))).2 l i (by omega) (by omega)
      intro j r hr hjr
      exact ih (j+r.toNat) (by omega) (by omega) j r hr (by omega)
  have positive (i : ℤ) (hi : 1 ≤ i) (hb : k+i.toNat ≤ 2*N+3)
      (x : ℝ) (hx : x ∈ Ioo H J) : order h s k i x = 0 :=
    diag (k+i.toNat) hb k i hi (by omega) x hx
  have eq : EqOn (order h s k m) 0 (Ioo H J) := by
    intro x hx
    change order h s k m x = 0
    rcases lt_trichotomy m 0 with neg|rfl|pos
    · rw [← order_reflect]
      exact positive _ (by omega) (by omega) x hx
    · have rel := (inner_rows ch k (fun j hj => one j (by omega))).1 x hx
      rw [positive 2 (by decide) (by omega) x hx] at rel
      linarith
    exact positive _ (by omega) (by omega) x hx
  apply eq.closure (order_cont ch s k m) continuous_const
  rwa [closure_Ioo HJ.ne]

/-- A vanishing trace of every even transfer order at the measured row
on a nontrivial interval forces every order in every row to vanish
there, including at the start of the interval. The source need not
be assumed zero during the observation. -/
theorem coast_trace (ch : Continuous h) (HJ : H < J)
    (quiet : ∀ n : ℕ, ∀ t ∈ Icc H J, order h s (2*n) 1 t = 0)
    (k : ℕ) (m : ℤ) (t : ℝ) (ht : t ∈ Icc H J) : order h s k m t = 0 :=
  coast_trace_through ch HJ (k + m.natAbs) (fun n _ => quiet n) k m (by omega) t ht

end
end APulso.Nine
