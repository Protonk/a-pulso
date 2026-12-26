import APulso.Fresh

/-! Compare a program to a prescribed terminal state and discount.
A single error budget pays for the weight error and the weighted
velocity error. The same budget works for nearby starting fields. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
noncomputable section

theorem History.join {a b c : State} (w : History a b) (v : History b c) :
    ∃ u : History a c, u.events = w.events ++ v.events ∧ u.weight = w.weight * v.weight := by
  induction v with
  | start => exact ⟨w, by simp [events], by simp [weight,action]⟩
  | coast _ t ht ih =>
    obtain ⟨u,e,h⟩ := ih
    exact ⟨u.coast t ht, by rw [events,e,List.append_assoc,events],
      by rw [weight_coast,weight_coast,h,mul_assoc]⟩
  | kick _ d ih =>
    obtain ⟨u,e,h⟩ := ih
    exact ⟨u.kick d, by rw [events,e,List.append_assoc,events],h⟩

/-- With total error below q, all coasts are attained and the terminal
field and discount satisfy a simultaneous estimate. -/
structure Tracks (cs : List Instruction) (a b : State) (q E : ℝ) : Prop where
  pos : 0 < q
  le_one : q ≤ 1
  nonneg : 0 ≤ E
  run : ∀ x : State, 3 * minusOne (x.val - a.val) + E < q →
    ∃ y, ∃ w : History x y, w.events = cs ∧
      |w.weight - q| + q * (3 * minusOne (y.val - b.val)) ≤
        3 * minusOne (x.val - a.val) + E

namespace Tracks
variable {cs ds : List Instruction} {a b c : State} {p q E D : ℝ}

theorem nil (a : State) : Tracks [] a a 1 0 := by
  refine ⟨zero_lt_one, le_rfl, le_rfl, fun x _ => ⟨_,.start,rfl,?_⟩⟩
  simp [History.weight,History.action]

theorem kick (a d : State) : Tracks [.kick d] a (addKick a d) 1 0 := by
  refine ⟨zero_lt_one, le_rfl, le_rfl, fun x _ => ⟨_,.kick .start d,rfl,?_⟩⟩
  simp [History.weight,History.action,addKick]

/-- Weight errors propagate with coefficient at most one. The weighted
field error pays for the initial mismatch in the next piece. -/
theorem append (h : Tracks cs a b p E) (g : Tracks ds b c q D) :
    Tracks (cs ++ ds) a c (p*q) (E+D) := by
  refine ⟨mul_pos h.pos g.pos, (mul_le_of_le_one_right h.pos.le g.le_one).trans h.le_one,
    add_nonneg h.nonneg g.nonneg, ?_⟩
  intro x small
  obtain ⟨y,u,eu,err⟩ := h.run x (by
    linarith only [small,g.nonneg,mul_le_of_le_one_right h.pos.le g.le_one])
  have next : 3 * minusOne (y.val - b.val) + D < q := by
    apply (mul_lt_mul_iff_right₀ h.pos).mp
    rw [mul_add]
    linarith only [err,small,abs_nonneg (u.weight-p),mul_le_of_le_one_left g.nonneg h.le_one]
  obtain ⟨z,v,ev,last⟩ := g.run y next
  obtain ⟨w,ew,hw⟩ := u.join v
  refine ⟨z,w,by rw [ew,eu,ev],?_⟩
  have gap : |u.weight*v.weight-p*q| ≤ |u.weight-p| + p * |v.weight-q| := by
    apply (abs_sub_le _ (p*v.weight) _).trans
    rw [← sub_mul, abs_mul, abs_of_pos v.weight_pos, ← mul_sub, abs_mul, abs_of_pos h.pos]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) v.weight_le_one) le_rfl
  rw [hw]
  linarith only [gap,err,mul_le_mul_of_nonneg_left last h.pos.le,
    mul_le_of_le_one_left g.nonneg h.le_one]

theorem exact_start (h : Tracks cs a b p E) (small : E < p) :
    ∃ y, ∃ w : History a y, w.events = cs ∧
      |w.weight-p| + p * (3 * minusOne (y.val - b.val)) ≤ E := by
  have zero : minusOne (a.val-a.val) = 0 := by simp [minusOne,negativeRow]
  simpa only [zero,mul_zero,zero_add] using h.run a (by rwa [zero,mul_zero,zero_add])

theorem fresh_error (h : Tracks cs a b p E) (small : E < p) :
    p * |fresh cs a - observable b| ≤ E := by
  obtain ⟨y,w,eq,err⟩ := h.exact_start small
  rw [← eq,w.fresh_original]
  exact (mul_le_mul_of_nonneg_left (observable_lipschitz y b) h.pos.le).trans
    ((le_add_of_nonneg_left (abs_nonneg _)).trans err)

end Tracks
end
end APulso
