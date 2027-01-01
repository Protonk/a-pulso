import APulso.HistoryOrders
import APulso.HistoryCompact

/-! Buy the second receipt using a single allowance for a closed
window. Cap it by an inventory through the end of the window to
obtain a finite slope without paying for that slope in the estimate. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.Lifetime
open Brocot TerminalRows Set MeasureTheory Real
noncomputable section

variable {u g : ℝ → State} {s b₀ T a b l A ε z : ℝ} {V B C : Lattice → ℝ}
    {k : ℕ} {i : Lattice}

theorem Orders.enlarge (orders : Orders u g s b₀ T V B A l ε k) (hc : Allowance C)
    (big : ∀ i, B i ≤ C i) : Orders u g s b₀ T V C A l ε k :=
  { orders with
    allowance := hc
    covers := fun i => (orders.covers i).trans (big i)
    earlier := fun {_z i} hz high => orders.earlier hz
      ((mul_le_mul_of_nonneg_left (big i) (zero_le_one.trans orders.factor)).trans_lt high) }

/-- The force and the list are paid for by the first reserve. Only the
opening energy and the convolution use the new window. -/
def windowCost (u : ℝ → State) (B : Lattice → ℝ) (a b l : ℝ) (i : Lattice) :=
  4 * B i^2 + 3 * ‖(u a).val i‖^2 +
    6/l^2 * (∫ w in a..b, mixCost B (u w) i^2)

private theorem window_order (orders : Orders u g s b₀ T V B A l ε k)
    (list : ∀ i ≠ 0, 2*k/(l^2*length i^2) * (∫ w in b₀..T, inputSquares (u w) i) ≤ B i^2)
    (start : b₀ ≤ a) (stop : b < T) (hz : z ∈ Ioc a b) (ne : i ≠ 0)
    (pay : A^2 * windowCost u B a b l i < ε * ‖(u z).val i‖^2) :
    EarlierOrder u g s b₀ z B A l ε k i := by
  have sa := orders.cutoff.1.trans start
  have zt := hz.2.trans_lt stop
  have at' : a ∈ Ico s T := ⟨sa,hz.1.trans zt⟩
  let R := √(B i^2 + ‖(u a).val i‖^2)
  have eq : R^2 = B i^2 + ‖(u a).val i‖^2 := sq_sqrt (by positivity)
  have big : B i ≤ R := le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have cap := (orders.inventory.covers i b₀ (right_mem_Icc.mpr orders.cutoff.1)).trans
    (pow_le_pow_left₀ (orders.inventory.nn i) (orders.covers i) 2)
  have old : ‖(u a).val i‖^2 + (∫ w in s..T, ‖(g w).val i‖^2 / length i^2) ≤ R^2 := by
    rw [eq]
    linarith only [cap,sq_nonneg ‖(u b₀).val i‖]
  have short := intervalIntegral.integral_mono_interval start at'.2.le le_rfl
    (Filter.Eventually.of_forall fun _ => inputSquares_nn ..)
    (inputSquares_integrable orders.run orders.cutoff i)
  have due := (mul_le_mul_of_nonneg_left short
    (by positivity : 0 ≤ 2*(k:ℝ)/(l^2 * length i^2))).trans (list i ne)
  have small : A^2 * (3 * R^2 + 6/l^2 * (∫ w in a..b, mixCost B (u w) i^2) +
      2*k/(l^2 * length i^2) * (∫ w in a..T, inputSquares (u w) i)) < ε * ‖(u z).val i‖^2 := by
    apply lt_of_le_of_lt _ pay
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg A)
    rw [eq,windowCost]
    linarith only [due]
  obtain ⟨τ,ht,above,paid,w,hw,up,guard⟩ :=
    earlier_receipt_on orders.run at' orders.allowance orders.factor orders.fraction.1
      orders.accuracy.2 big ne hz.2 stop.le old ⟨hz.1,zt⟩ small
  have lift := start.trans ht.1
  have live : w ∈ Ioo b₀ T := ⟨lift.trans_lt hw.1,hw.2.trans zt⟩
  have current := above w ⟨hw.1,hw.2.le⟩
  exact ⟨τ,⟨lift,ht.2⟩,above,paid,w,hw,up,guard,earlier_order_of_gain orders.allowance
    (fun _ ht => (orders.old live current ht).2)
    orders.factor orders.fraction.1 orders.fraction.2.le current up guard⟩

/-- One further receipt at any key crossing C, valid throughout (a,b].
Its own three keys then have earlier receipts by orders.participants. -/
theorem Orders.window (orders : Orders u g s b₀ T V B A l ε k)
    (list : ∀ i ≠ 0, 2*k/(l^2*length i^2) * (∫ w in b₀..T, inputSquares (u w) i) ≤ B i^2)
    (start : b₀ ≤ a) (ab : a ≤ b) (stop : b < T) :
    ∃ C, Orders u g s b₀ T V C A l ε k ∧ (∀ i, B i ≤ C i) ∧
      (∀ i, ε*C i^2 ≤ windowCost u B a b l i) ∧
      ∀ {i z}, z ∈ Ioc a b → Above C A (u z) i → EarlierOrder u g s b₀ z B A l ε k i := by
  have sa := orders.cutoff.1.trans start
  obtain ⟨W,hw⟩ := APulso.CutFlow.inventory orders.run ⟨sa.trans ab,stop⟩
  have ep := orders.accuracy.1
  let L (i) := √(windowCost u B a b l i / ε)
  let C (i) := min (L i) (B i + W i)
  have lower (i) : ε*B i^2 ≤ windowCost u B a b l i := by
    have nn := intervalIntegral.integral_nonneg ab (μ := volume)
      (f := fun w => mixCost B (u w) i^2) (fun _ _ => sq_nonneg _)
    unfold windowCost
    refine le_trans ?_ ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))
    exact mul_le_mul_of_nonneg_right (orders.accuracy.2.le.trans (by norm_num)) (sq_nonneg _)
  have eq (i) : ε*L i^2 = windowCost u B a b l i := by
    have nn := (mul_nonneg ep.le (sq_nonneg _)).trans (lower i)
    unfold L
    rw [Real.sq_sqrt (div_nonneg nn ep.le),mul_div_cancel₀ _ ep.ne']
  have large (i) : B i ≤ C i := by
    refine le_min ?_ (le_add_of_nonneg_right (hw.nn i))
    exact le_of_sq_le_sq (le_of_mul_le_mul_left ((lower i).trans_eq (eq i).symm) ep)
      (sqrt_nonneg _)
  have nn (i) := (orders.allowance.nn i).trans (large i)
  have hc : Allowance C := by
    refine ⟨le_antisymm ((min_le_right ..).trans_eq (by rw [orders.allowance.zero,hw.zero,add_zero]))
      (nn _),nn,?_,?_⟩
    · intro i
      simp only [C,L,windowCost,orders.allowance.even,hw.even,mirror_norm (u a).property.1,
        mixCost_neg orders.allowance]
    · refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
        ((orders.allowance.slope.add hw.slope).mul_left 2)
      intro i
      have n : 0 ≤ length i := norm_nonneg _
      refine le_trans (pow_le_pow_left₀ (mul_nonneg n (nn i))
        (mul_le_mul_of_nonneg_left (min_le_right ..) n) 2) ?_
      rw [mul_add]
      linarith only [sq_nonneg (length i * B i - length i * W i)]
  refine ⟨C,orders.enlarge hc large,large,fun i => ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nn i)
      (min_le_left ..) 2) ep.le).trans_eq (eq i)
  intro i z hz high
  have ne : i ≠ 0 := by
    rintro rfl
    simp [Above,hc.zero,(u z).property.1.1] at high
  have cap := hw.covers i z ⟨sa.trans hz.1.le,hz.2⟩
  have force := intervalIntegral.integral_nonneg orders.run.lt.le (μ := volume)
    (f := fun w => ‖(g w).val i‖^2 / length i^2) (fun _ _ => by positivity)
  have top : ‖(u z).val i‖ ≤ W i :=
    le_of_sq_le_sq ((le_add_of_nonneg_right force).trans cap) (hw.nn i)
  have lt : C i < B i + W i :=
    ((le_mul_of_one_le_left (nn i) orders.factor).trans_lt high).trans_le
      (top.trans (le_add_of_nonneg_left (orders.allowance.nn i)))
  have hL : C i = L i := min_eq_left (le_of_not_ge fun rev =>
    lt.ne (min_eq_right rev))
  rw [Above,hL] at high
  apply window_order orders list start stop hz ne
  rw [← eq,mul_left_comm,← mul_pow]
  exact mul_lt_mul_of_pos_left ((sq_lt_sq₀
    (mul_nonneg (zero_le_one.trans orders.factor) (sqrt_nonneg _)) (norm_nonneg _)).mpr high) ep

end
end APulso.CutFlow
