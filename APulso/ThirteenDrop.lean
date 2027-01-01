import APulso.TallySelect
import APulso.HistoryBudget

/-! Charge a row for the omissions still ahead of it, after reserving
half its original loss. A decrease of the remaining amount pays for
the omissions on the intervening interval and certifies a high opening. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set Filter Real
noncomputable section

variable {u g : ℝ → State} {s r a₀ t b T y z l σ : ℝ} {R : Lattice → ℝ → ℝ} {p : Lattice}

private def rowPotential (u : ℝ → State) (t b l σ : ℝ) (R : Lattice → ℝ → ℝ)
    (p : Lattice) (y : ℝ) :=
  max (loss u y b p - loss u t b p/2 - (∫ x in y..b, R p x)/(l*σ/1000)) 0

/-- Split the work and the bill at z. On a strict decrease the
positive part at y equals its argument. -/
private theorem row_drop (run : Run u g s T) (sy : s ≤ y)
    (yz : y < z) (zb : z < b) (bt : b < T)
    (lp : 0 < l) (sp : 0 < σ) (cost : BandError u s T R)
    (drop : rowPotential u t b l σ R p z < rowPotential u t b l σ R p y) :
    loss u t b p/2 < loss u y b p ∧ 0 < loss u y z p ∧
      (∫ x in y..z, R p x) ≤ l*σ/1000*loss u y z p ∧
      rowPotential u t b l σ R p y - rowPotential u t b l σ R p z ≤ loss u y z p := by
  have yb := yz.trans zb
  have rate : 0 < l*σ/1000 := by positivity
  have nonneg (a : ℝ) (ya : y ≤ a) : 0 ≤ (∫ x in y..a, R p x)/(l*σ/1000) :=
    div_nonneg (intervalIntegral.integral_nonneg ya fun x _ => cost.nn p x) rate.le
  have work : loss u y b p ≤ loss u y z p + loss u z b p := by
    unfold loss
    rw [← work_split (attained_prefix run ⟨sy.trans_lt yb,bt⟩) ⟨sy,yb⟩ ⟨yz.le,zb⟩ p]
    exact max_le (add_le_add (le_max_left ..) (le_max_left ..))
      (add_nonneg (le_max_right ..) (le_max_right ..))
  have split := intervalIntegral.integral_add_adjacent_intervals
    (cost.integrable sy yz.le (zb.trans bt) p) (cost.integrable (sy.trans yz.le) zb.le bt p)
  have live : 0 < rowPotential u t b l σ R p y := (le_max_right ..).trans_lt drop
  have high := (lt_max_iff.mp live).resolve_right (lt_irrefl _)
  have left : loss u t b p/2 < loss u y b p := by
    linarith only [high,nonneg b yb.le]
  have paid : rowPotential u t b l σ R p y - rowPotential u t b l σ R p z +
      (∫ x in y..z, R p x)/(l*σ/1000) ≤ loss u y z p := by
    have keep : loss u z b p - loss u t b p/2 - (∫ x in z..b, R p x)/(l*σ/1000) ≤
        rowPotential u t b l σ R p z := le_max_left ..
    rw [rowPotential,max_eq_left high.le,← split,add_div]
    linarith only [work,keep]
  have bound := (le_add_of_nonneg_right (nonneg z yz.le)).trans paid
  have pos := sub_pos.mpr drop
  exact ⟨left,pos.trans_le bound,
    (div_le_iff₀' rate).mp ((le_add_of_nonneg_left pos.le).trans paid),bound⟩

/-- Half the parent loss still lies ahead at y. Even after charging
the force, the energy there is at least a quarter of that loss. -/
private theorem drop_height (run : Run u g s T) (hr : r ∈ Ico s T) (ry : r ≤ y)
    (yb : y < b) (bt : b < T) (small : σ ≤ 1/4)
    (row : ReadyRow u g r a₀ t b T σ p) (high : loss u t b p/2 < loss u y b p) :
    loss u t b p/4 ≤ ‖(u y).val p‖^2 := by
  have cost := strip_loss_end run hr ry yb.le bt ((half_pos row.lost).trans high)
  linarith only [high,cost,row.tiny,row.lost,sq_nonneg ‖(u b).val p‖,
    sq_nonneg ‖(u r).val p‖,mul_le_mul_of_nonneg_right small row.lost.le]

/-- A single potential works for every pair of attained dates inside
the parent interval. On each pair retain precisely the rows whose
decrease is positive and whose fixed cost fits the new loss. -/
theorem thirteen_drop (run : Run u g s T) (hr : r ∈ Ico s T) (ra₀ : r ≤ a₀)
    (early : a₀ < t) (tb : t < b) (bt : b < T) (lp : 0 < l) (sp : 0 < σ)
    (small : σ ≤ 1/4) (cost : BandError u s T R) (F : Finset Lattice)
    (rows : ∀ p ∈ F, ReadyRow u g r a₀ t b T σ p)
    (bills : ∀ p ∈ F, (∫ x in a₀..b, R p x) ≤ l*σ/8000*loss u t b p)
    (low : ∀ p ∈ F, ‖(u a₀).val p‖^2 ≤ σ/1000*loss u t b p) :
    ∃ f : ℝ → ℝ, (∑ p ∈ F, loss u t b p)/4 ≤ f t ∧
      (∀ y ∈ Ico t b, f y ≤ ∑ p ∈ F, loss u y b p) ∧
      ∀ y z, t ≤ y → y < z → z < b → ∃ G ⊆ F,
        (∀ p ∈ G, ReadyRow u g r a₀ y z T σ p) ∧
        (∀ p ∈ G, (∫ x in a₀..y, R p x) ≤ l*σ/1000*‖(u y).val p‖^2 ∧
          (∫ x in y..z, R p x) ≤ l*σ/1000*loss u y z p) ∧
        f y - f z ≤ (∑ p ∈ G, loss u y z p) + 1000/σ*(∑ p ∈ F, selectionCost u g r r T p) := by
  classical
  let f := rowPotential u t b l σ R
  have sa := hr.1.trans ra₀
  have rate : 0 < l*σ/1000 := by positivity
  have part (p) (hp : p ∈ F) {x y : ℝ} (ax : a₀ ≤ x) (xy : x ≤ y) (yb : y ≤ b) :
      (∫ q in x..y, R p q) ≤ l*σ/8000*loss u t b p :=
    (intervalIntegral.integral_mono_interval ax xy yb (Eventually.of_forall (cost.nn p))
      (cost.integrable sa (early.trans tb).le bt p)).trans (bills p hp)
  refine ⟨fun y => ∑ p ∈ F, f p y,?_,?_,?_⟩
  · rw [Finset.sum_div]
    refine Finset.sum_le_sum fun p hp => ?_
    have fee : (∫ x in t..b, R p x)/(l*σ/1000) ≤ loss u t b p/8 :=
      (div_le_iff₀' rate).mpr ((part p hp early.le tb.le le_rfl).trans_eq (by ring))
    unfold f rowPotential
    exact le_max_of_le_left (by linarith only [fee,(rows p hp).lost])
  · intro y hy
    refine Finset.sum_le_sum fun p _ => ?_
    have nn : 0 ≤ ∫ x in y..b, R p x :=
      intervalIntegral.integral_nonneg hy.2.le (fun x _ => cost.nn p x)
    exact max_le ((sub_le_self _ (div_nonneg nn rate.le)).trans
      (sub_le_self _ (div_nonneg (loss_nn u t b p) zero_le_two))) (loss_nn ..)
  intro y z ty yz zb
  have ay := early.le.trans ty
  have ry := ra₀.trans ay
  have yb := yz.trans zb
  let keep (p) := f p z < f p y ∧ selectionCost u g r r T p ≤ σ/1000*loss u y z p
  have drop (p) (live : f p z < f p y) := row_drop run (hr.1.trans ry) yz zb bt lp sp cost live
  have valid (p) (hp : p ∈ F) (chosen : keep p) :
      ReadyRow u g r a₀ y z T σ p ∧
      (∫ x in a₀..y, R p x) ≤ l*σ/1000*‖(u y).val p‖^2 ∧
      (∫ x in y..z, R p x) ≤ l*σ/1000*loss u y z p := by
    obtain ⟨high,lost,paid,_⟩ := drop p chosen.1
    have row := rows p hp
    have height := drop_height run hr ry yb bt small row high
    have tiny := (le_add_of_nonneg_right (sq_nonneg ‖(u r).val p‖)).trans chosen.2
    refine ⟨⟨row.key,row.heat.trans (exp_le_exp.mpr ?_),lost,tiny,?_⟩,?_,paid⟩
    · have time : z-y ≤ b-t := sub_le_sub zb.le ty
      linarith only [mul_le_mul_of_nonneg_left time (sq_nonneg (length p))]
    · linarith only [low p hp,mul_le_mul_of_nonneg_left height sp.le,mul_pos sp row.lost]
    · linarith only [part p hp le_rfl ay yb.le,
        mul_le_mul_of_nonneg_left height (mul_pos lp sp).le,mul_pos (mul_pos lp sp) row.lost]
  refine ⟨F.filter keep,Finset.filter_subset ..,?_,?_,?_⟩
  · intro p hp
    obtain ⟨mem,yes⟩ := Finset.mem_filter.mp hp
    exact (valid p mem yes).1
  · intro p hp
    obtain ⟨mem,yes⟩ := Finset.mem_filter.mp hp
    exact (valid p mem yes).2
  rw [← Finset.sum_sub_distrib,Finset.sum_filter,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have nn : 0 ≤ selectionCost u g r r T p :=
    add_nonneg (add_nonneg (sq_nonneg _) (rowError_nn u g hr.2.le p)) (sq_nonneg _)
  have fee : 0 ≤ 1000/σ*selectionCost u g r r T p := by positivity
  by_cases yes : keep p
  · rw [if_pos yes]
    exact (drop p yes.1).2.2.2.trans (le_add_of_nonneg_right fee)
  rw [if_neg yes,zero_add]
  by_cases live : f p z < f p y
  · have bad := lt_of_not_ge (fun cheap => yes ⟨live,cheap⟩)
    refine (drop p live).2.2.2.trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ sp]
    linarith only [bad]
  exact (sub_nonpos.mpr (le_of_not_gt live)).trans fee

end
end APulso.CutFlow
