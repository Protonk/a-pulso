import APulso.ThirteenSplit
import APulso.ThirteenDrop
import APulso.ThirteenSelect

/-! Costs on a subinterval of the original loss window. The price
of the fixed data can be made small even on the shorter interval. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set Real
noncomputable section

variable {u g : ℝ → State} {s r T C h P Q U V D δ γ σ K B t b : ℝ}

private theorem child_floor (sc : WorkScales u r T C h P Q U V D) {d : ℝ}
    (gp : 0 < γ) (long : γ*h ≤ √(Q/√h)*d) (dp : 0 < d) :
    γ*P ≤ (P^2*(Q/√h)*√d)^2 := by
  let L := Q/√h
  have hp := sc.time
  have rh := sqrt_pos.mpr hp
  have pp := zero_lt_one.trans_le sc.frequency
  have lo : 1 ≤ L := (one_le_div rh).mpr sc.scale
  have lp := zero_lt_one.trans_le lo
  have fit : P*√h ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,sq_sqrt hp.le,one_pow,mul_comm]
    exact sc.lengths
  have relation : L*√h = Q := div_mul_cancel₀ _ rh.ne'
  have sq : P*(L*h) ≤ 1 := by
    rw [show L*h = L*√h*√h by rw [mul_assoc,mul_self_sqrt hp.le],relation,mul_left_comm]
    exact mul_le_one₀ sc.bound (by positivity) fit
  have lower : 1 ≤ P^2*L*h := by
    refine sc.loss_floor.trans_eq ?_
    rw [← relation]
    linear_combination P^2*L * sq_sqrt hp.le
  have ld : γ*h ≤ L*d := long.trans (mul_le_mul_of_nonneg_right
    (sqrt_le_iff.mpr ⟨lp.le,le_self_pow₀ lo (by decide)⟩) dp.le)
  apply le_of_mul_le_mul_right _ (mul_pos lp hp)
  rw [mul_pow,sq_sqrt dp.le]
  calc
    _ = γ*(P*(L*h)) := by ring
    _ ≤ γ := mul_le_of_le_one_right gp.le sq
    _ ≤ γ*(P^2*L*h)^2 := le_mul_of_one_le_right gp.le (one_le_pow₀ lower)
    _ = (P^2*L)^2*h*(γ*h) := by ring
    _ ≤ (P^2*L)^2*h*(L*d) := mul_le_mul_of_nonneg_left ld (by positivity)
    _ = _ := by unfold L; ring

theorem child_cost (run : Run u g s T) (hr : r ∈ Ico s T)
    (sp : 0 < σ) (cut : 0 < δ) (gp : 0 < γ) :
    ∃ R : ℝ, ∀ {C h P Q U V D d : ℝ}, R ≤ P → WorkScales u r T C h P Q U V D →
      γ*h ≤ √(Q/√h)*d → 0 < d → ∀ F : Finset Lattice, (∀ p ∈ F, δ*P ≤ length p) →
      1000/σ*(∑ p ∈ F, selectionCost u g r r T p) ≤ γ/2*((Q/√h)*√d) := by
  obtain ⟨A,ap,bound⟩ := selection_tail run hr
  let W := 1000/σ*(A+Brocot.slopeSize (u r))/(δ^2*(γ/2))
  refine ⟨max (1/δ) (W^2/γ),?_⟩
  intro C h P Q U V D d large sc long dp F high
  have pp := zero_lt_one.trans_le sc.frequency
  have one := (div_le_iff₀' cut).mp (max_le_iff.mp large).1
  have tail := bound r _ one F high
  have floor := child_floor sc gp long dp
  have enough := ((div_le_iff₀' gp).mp (max_le_iff.mp large).2).trans floor
  have qp := (sqrt_pos.mpr sc.time).trans_le sc.scale
  have hp := sc.time
  have price := (div_le_iff₀ (by positivity : 0 < δ^2*(γ/2))).mp
    (le_of_sq_le_sq enough (by positivity))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (zero_lt_one.trans_le one))
  rw [mul_left_comm ((δ*P)^2)]
  refine (mul_le_mul_of_nonneg_left tail (by positivity : 0 ≤ 1000/σ)).trans
    (price.trans_eq (by ring))

theorem child_work (run : Run u g s T) (hr : r ∈ Ico s T) (rt : r ≤ t)
    (bt : b < T) (hp : 0 < h) (ko : 1 ≤ K) {L : ℝ} (cap : FloorSpectrum u r T h L K B)
    (F : Finset Lattice) (key : ∀ p ∈ F, 1 ≤ length p) (cut : ∀ p ∈ F, length p^2*h ≤ K^2) :
    ∀ y ∈ Ico t b, (∑ p ∈ F, loss u y b p) ≤ (B*K)*L*√L/√h*(b-y) := by
  intro y hy
  have kp := zero_lt_one.trans_le ko
  have bp := zero_lt_one.trans_le cap.one
  have lp := zero_lt_one.trans_le cap.scale
  have rh := sqrt_pos.mpr hp
  have edge (p) (mem : p ∈ F) : length p ≤ K/√h := by
    rw [le_div_iff₀ rh]
    apply le_of_sq_le_sq _ kp.le
    rw [mul_pow,sq_sqrt hp.le]
    exact cut p mem
  rcases F.eq_empty_or_nonempty with eq|⟨p,mem⟩
  · rw [eq,Finset.sum_empty]
    exact mul_nonneg (by positivity) (sub_pos.mpr hy.2).le
  have one := (key p mem).trans (edge p mem)
  have fits : h*(K/√h)^2 ≤ K^2 := by
    rw [div_pow,sq_sqrt hp.le,mul_div_cancel₀ _ hp.ne']
  apply losses_le_work run (hr.1.trans (rt.trans hy.1)) hy.2 bt F
  intro x hx
  refine (cap.work x ⟨rt.trans (hy.1.trans hx.1),hx.2.trans_lt bt⟩ _ one fits F
    (fun i hi => (edge i hi).trans (by linarith only [one]))).trans_eq ?_
  ring

/-- Find the loss on an interval with at least its own duration left
over. Keep the parent's cutoff, but the bills at the new split. -/
theorem thirteen_child (run : Run u g s T) (hr : r ∈ Ico s T)
    (bo : 1 ≤ B) (ko : 1 ≤ K) (sp : 0 < σ) (small : σ ≤ 1/4)
    {κ : ℝ} (kp : 0 < κ) (dp : 0 < δ) :
    ∃ γ W : ℝ, 0 < γ ∧
      ∀ {C h P Q U V D a t b l : ℝ} {R : Lattice → ℝ → ℝ} {F : Finset Lattice},
      W ≤ P → WorkScales u r T C h P Q U V D → FloorSpectrum u r T h (Q/√h) K B →
      r ≤ a → a < t → t < b → b < T → h ≤ b-t → b-t ≤ 6*h →
      0 < l → BandError u s T R →
      (∀ p ∈ F, ReadyRow u g r a t b T σ p) →
      (∀ p ∈ F, length p^2*(b-t) ≤ K^2) → (∀ p ∈ F, δ*P ≤ length p) →
      (∀ p ∈ F, (∫ x in a..b, R p x) ≤ l*σ/8000*loss u t b p) →
      (∀ p ∈ F, ‖(u a).val p‖^2 ≤ σ/1000*loss u t b p) →
      κ/8*Q < ∑ p ∈ F, loss u t b p →
      ∃ y z, t ≤ y ∧ y < z ∧ z < b ∧ z-y ≤ b-z ∧ γ*h ≤ √(Q/√h)*(z-y) ∧
      ∃ G ⊆ F, (∀ p ∈ G, ReadyRow u g r a y z T σ p) ∧
        (∀ p ∈ G, (∫ x in a..y, R p x) ≤ l*σ/1000*‖(u y).val p‖^2 ∧
          (∫ x in y..z, R p x) ≤ l*σ/1000*loss u y z p) ∧
        γ/2*((Q/√h)*√(z-y)) < ∑ p ∈ G, loss u y z p := by
  obtain ⟨γ,gp,split⟩ := thirteen_split kp
    (mul_pos (zero_lt_one.trans_le bo) (zero_lt_one.trans_le ko))
  obtain ⟨W,cheap⟩ := child_cost run hr sp dp gp
  refine ⟨γ,W,gp,?_⟩
  intro C h P Q U V D a t b l R F wp sc cap ra early tb bt long short lp cost
    rows cut high bills low mass
  have rh := sqrt_pos.mpr sc.time
  have one := (one_le_div rh).mpr sc.scale
  obtain ⟨f,start,limit,step⟩ := thirteen_drop run hr ra early tb bt lp sp small cost F rows bills low
  have init : κ/32*(Q/√h*√h) < f t := by
    rw [div_mul_cancel₀ _ rh.ne']
    linarith only [mass,start]
  have work := child_work run hr (ra.trans early.le) bt sc.time ko cap F
    (fun i hi => (rows i hi).key) fun i hi =>
      (mul_le_mul_of_nonneg_left long (sq_nonneg _)).trans (cut i hi)
  obtain ⟨y,z,ty,yz,zb,late,len,change⟩ :=
    split one sc.time tb short init (fun x hx => (limit x hx).trans (work x hx))
  obtain ⟨G,sub,ready,paid,due⟩ := step y z ty yz zb
  have fee := cheap wp sc len (sub_pos.mpr yz) F high
  exact ⟨y,z,ty,yz,zb,late,len,G,sub,ready,paid,by linarith only [change,due,fee]⟩

end
end APulso.CutFlow
