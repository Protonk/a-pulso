import APulso.HistoryCost
import APulso.LineMotion
import APulso.DrawdownInput

/-! A single second-order bound on the row peaks throughout a closed
prefix and the later force. Passing this bound certifies both earlier
tests for all starting dates on the prefix. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
noncomputable section

variable {u g : ℝ → State} {s T b₀ z t A : ℝ} {i : Lattice} {V : Lattice → ℝ}

private theorem integrated_squares {f : ℝ → Coeffs} {B : ℝ → ℝ}
    (st : s ≤ t) (cont : ∀ i, ContinuousOn (fun q => f q i) (Icc s t))
    (cb : ContinuousOn B (Icc s t))
    (cap : ∀ q ∈ Icc s t, ∀ F : Finset Lattice, (∑ i ∈ F, profile 1 (f q) i ^ 2) ≤ B q) :
    Summable (fun i => ∫ q in s..t, profile 1 (f q) i ^ 2) := by
  refine summable_of_sum_le (c := ∫ q in s..t, B q)
    (fun _ => intervalIntegral.integral_nonneg st fun _ _ => sq_nonneg _) fun F => ?_
  have each (i) (_ : i ∈ F) : IntervalIntegrable (fun q => profile 1 (f q) i ^ 2) volume s t :=
    (((cont i).norm.const_mul _).pow 2).intervalIntegrable_of_Icc st
  rw [← intervalIntegral.integral_finsetSum each]
  exact intervalIntegral.integral_mono_on st
    ((continuousOn_finsetSum F (fun i _ =>
      ((cont i).norm.const_mul (length i ^ 1)).pow 2)).intervalIntegrable_of_Icc st)
    (cb.intervalIntegrable_of_Icc st) (fun q hq => cap q hq F)

private theorem lower_cont {j : ℕ} (hj : j ≤ 3)
    (c : ContinuousOn (fun q => hilbert3 (g q)) (Icc s t)) :
    ContinuousOn (fun q => sizeAt j (g q).val ^ 2) (Icc s t) :=
  (((lowerOperator (3-j)).continuous.comp_continuousOn c).norm.pow 2).congr
    (fun q _ => congrArg (· ^ 2) (lower_operator_norm (g q) hj).symm)

private theorem drive_le (v f : State) (F : Finset Lattice) :
    (∑ i ∈ F, profile 1 (bilinear v.val v.val + f.val) i ^ 2) ≤
      2 * (16 * sizeAt 2 v.val ^ 2 * wiener v.val ^ 2 + sizeAt 1 f.val ^ 2) := by
  have nl := Brocot.nonlinear_slope v
  rw [Brocot.loss_eq] at nl
  have sn : Summable (fun i => profile 1 (bilinear v.val v.val) i ^ 2) :=
    lower_order (Brocot.nonlinear_legal v).1 (by decide : 1 ≤ 3)
      (bilinear_regular v.property.1.1 v.property.1.1
        (lower_order v.property.1.1 (by decide : 3 ≤ 5) v.property.2)
        (lower_order v.property.1.1 (by decide : 4 ≤ 5) v.property.2))
  have force := Brocot.squares f 1 (by decide)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add
    ((sn.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans nl)
    ((force.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq force.tsum_eq)) zero_le_two)
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [profile,Pi.add_apply,mul_pow]
  rw [← mul_add,mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  linarith only [sq_nonneg (‖bilinear v.val v.val i‖ - ‖f.val i‖)]

private theorem drive_summable (run : Run u g s T) (hb : b₀ ∈ Ico s T) :
    Summable (fun i => ∫ q in s..b₀,
      profile 1 (bilinear (u q).val (u q).val + (g q).val) i ^ 2) := by
  have arc := run.arc b₀ hb
  have cg := run.force3.mono (Icc_subset_Icc_right hb.2.le)
  have cw := (path_masses arc.regular (fun q _ => (u q).property.1.1)
    (fun _ _ _ => rfl)).2.1
  have c := ((((lower_cont (by decide : 2 ≤ 3) arc.regular).const_mul 16).mul
    (cw.pow 2)).add (lower_cont (by decide : 1 ≤ 3) cg)).const_mul 2
  exact integrated_squares (f := fun q => bilinear (u q).val (u q).val + (g q).val)
    hb.1 (fun i => (PairDuhamel.nonlinear_cont arc i).add (OutputMass.row_cont cg i))
    c (fun q _ => drive_le (u q) (g q))

private theorem force_summable (run : Run u g s T) :
    Summable (fun i => ∫ q in s..T, profile 1 (g q).val i ^ 2) := by
  refine integrated_squares (f := fun q => (g q).val) run.lt.le (OutputMass.row_cont run.force3)
    (lower_cont (by decide : 1 ≤ 3) run.force3) fun q _ F => ?_
  have force := Brocot.squares (g q) 1 (by decide)
  exact (force.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq force.tsum_eq

/-- Pay for the initial square, the drive on the closed prefix and
all forcing through T, in units of the fourth power of frequency. -/
private def prefixCost (u g : ℝ → State) (s b₀ T : ℝ) (i : Lattice) :=
  profile 2 (u s).val i ^ 2 +
    (∫ q in s..b₀, profile 1 (bilinear (u q).val (u q).val + (g q).val) i ^ 2) +
    (∫ q in s..T, profile 1 (g q).val i ^ 2)

private theorem prefixCost_nn (run : Run u g s T) (hb : b₀ ∈ Ico s T) (i : Lattice) :
    0 ≤ prefixCost u g s b₀ T i :=
  add_nonneg (add_nonneg (sq_nonneg _)
    (intervalIntegral.integral_nonneg hb.1 (fun _ _ => sq_nonneg _)))
    (intervalIntegral.integral_nonneg run.lt.le (fun _ _ => sq_nonneg _))

private theorem le_prefixCost (run : Run u g s T) (hb : b₀ ∈ Ico s T)
    (ht : t ∈ Icc s b₀) (pos : 0 < length i) :
    (length i ^ 2)^2 * (‖(u t).val i‖^2 +
      (∫ q in s..T, ‖(g q).val i‖^2 / length i^2)) ≤ prefixCost u g s b₀ T i := by
  have ht' := ht.2.trans_lt hb.2
  have pay := LineMotion.payment (run.arc t ⟨ht.1,ht'⟩) ht.1
    (run.force.mono (Icc_subset_Icc_right ht'.le)) i
  have drive : ContinuousOn (fun q => ‖bilinear (u q).val (u q).val i + (g q).val i‖ ^ 2)
      (Icc s b₀) :=
    ((PairDuhamel.nonlinear_cont (run.arc b₀ hb) i).add
      (OutputMass.row_cont (run.force3.mono (Icc_subset_Icc_right hb.2.le)) i)).norm.pow 2
  have room := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall fun _ => sq_nonneg _)
    (drive.intervalIntegrable_of_Icc (μ := volume) hb.1)
  simp only [prefixCost,profile,Pi.add_apply,pow_one,mul_pow,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div]
  rw [mul_add, sq (length i ^ 2),mul_assoc (length i ^ 2) (length i ^ 2) (_ / _),
    mul_div_cancel₀ _ (sq_pos_of_pos pos).ne']
  have limit := pay.trans (add_le_add le_rfl room)
  linarith only [mul_le_mul_of_nonneg_left limit (sq_nonneg (length i))]

/-- One even inventory covers every date on the old prefix.
Symmetrize the summable cost before taking the square root. -/
theorem inventory (run : Run u g s T) (hb : b₀ ∈ Ico s T) :
    ∃ V, Inventory u g s b₀ T V := by
  let D := prefixCost u g s b₀ T
  let V (i : Lattice) := Real.sqrt (D i + D (-i)) / length i ^ 2
  have sd : Summable D :=
    (((Brocot.squares (u s) 2 (by decide)).summable.add (drive_summable run hb)).add
      (force_summable run))
  have nn (i) : 0 ≤ D i + D (-i) :=
    add_nonneg (prefixCost_nn run hb i) (prefixCost_nn run hb (-i))
  have eq (i) (pos : 0 < length i) : (length i ^ 2 * V i)^2 = D i + D (-i) := by
    unfold V
    rw [mul_div_cancel₀ _ (sq_pos_of_pos pos).ne', Real.sq_sqrt (nn i)]
  have zero : V 0 = 0 := by simp [V,length,vector]
  have even (i) : V (-i) = V i := by
    have neg : vector (-i) = -vector i := by ext j; fin_cases j <;> simp [vector]
    simp only [V,neg_neg,add_comm (D (-i)),length,neg,norm_neg]
  have second : Summable (fun i => (length i ^ 2 * V i)^2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (sd.add (sd.comp_injective neg_injective))
    intro i
    change (length i ^ 2 * V i)^2 ≤ D i + D (-i)
    by_cases iz : i = 0
    · rw [iz,zero,mul_zero,sq,zero_mul]
      exact nn 0
    exact (eq _ (zero_lt_one.trans_le (frequency_gap iz))).le
  have slope : Summable (fun i => (length i * V i)^2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ second
    intro i
    by_cases iz : i = 0
    · simp [iz,zero]
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right
      (le_self_pow₀ (one_le_pow₀ (frequency_gap iz)) (by decide)) (sq_nonneg _)
  refine ⟨V,⟨⟨zero,fun i => div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _),even,slope⟩,
    second,?_⟩⟩
  intro i t ht
  by_cases iz : i = 0
  · simp [iz,zero,(u t).property.1.1,show length 0 = 0 by simp [length,vector]]
  have pos := zero_lt_one.trans_le (frequency_gap iz)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (sq_pos_of_pos pos))
  rw [← mul_pow,eq i pos]
  exact (le_prefixCost run hb ht pos).trans (le_add_of_nonneg_right (prefixCost_nn run hb (-i)))

/-- The inventory covers the force through T as well as the prefix.
The two strict tests apply at every old start. -/
theorem Inventory.old (inv : Inventory u g s b₀ T V) (run : Run u g s T)
    (hz : z ∈ Ioo b₀ T) (ha : 1 ≤ A) (above : Above V A (u z) i) (ht : t ∈ Icc s b₀) :
    ‖(u z).val i‖^2 - V i^2 ≤ gain u t z i ∧ 0 < gain u t z i ∧
      0 < ‖(u z).val i‖^2 - ‖(u t).val i‖^2 := by
  have big := (le_mul_of_one_le_left (inv.nn i) ha).trans_lt above
  have ne : i ≠ 0 := by
    rintro rfl
    simp [inv.zero,(u z).property.1.1] at big
  have pos := zero_lt_one.trans_le (frequency_gap ne)
  have tz := ht.2.trans_lt hz.1
  have sz := ht.1.trans_lt tz
  have past := attained_prefix run ⟨sz,hz.2⟩
  have bound := gain_row past ⟨ht.1,tz⟩ i (sq_nonneg _) le_rfl
  rw [past.trace_eq (v := u) (fun _ _ => rfl) (run.arc z ⟨sz.le,hz.2⟩)] at bound
  have heat := intervalIntegral.integral_nonneg (μ := volume) (f := fun q =>
    length i ^ 2 * profile 1 (u q).val i ^ 2) tz.le
    (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have force := intervalIntegral.integral_mono_interval ht.1 tz.le hz.2.le
    (Eventually.of_forall fun _ => sq_nonneg _)
    (((OutputMass.row_cont run.force3 i).norm.pow 2).intervalIntegrable_of_Icc (μ := volume) run.lt.le)
  have old := inv.covers i t ht
  rw [intervalIntegral.integral_div] at old
  have cap := mul_le_mul_of_nonneg_left old (sq_nonneg (length i))
  rw [mul_add,mul_div_cancel₀ _ (sq_pos_of_pos pos).ne'] at cap
  have le : ‖(u z).val i‖^2 - V i^2 ≤ gain u t z i := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos pos)
    linarith only [bound,heat,force,cap]
  have rise := (sq_lt_sq₀ (inv.nn i) (norm_nonneg _)).mpr big
  have nn := intervalIntegral.integral_nonneg (μ := volume)
    (f := fun q => ‖(g q).val i‖^2) run.lt.le (fun _ _ => sq_nonneg _)
  exact ⟨le,(sub_pos.mpr rise).trans_le le,
    sub_pos.mpr (((le_add_of_nonneg_right (div_nonneg nn (sq_nonneg _))).trans old).trans_lt rise)⟩

end
end APulso.CutFlow
