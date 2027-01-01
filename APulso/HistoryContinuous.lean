import APulso.HistoryCost

/-! The absolute costs are continuous along attained closed prefixes.
The same summable majorant controls the squared amplitudes and their
squared first derivatives in space. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime TerminalRows Set Brocot
noncomputable section

variable {u g : ℝ → State} {s T b A : ℝ} {V : Lattice → ℝ}

theorem mixCost_nn (hv : Allowance V) (v : State) (i : Lattice) :
    0 ≤ mixCost V v i :=
  tsum_nonneg fun p => mul_nonneg (hv.nn p) (norm_nonneg _)

theorem selfMixCost_nn (v : State) (i : Lattice) :
    0 ≤ mixCost (fun p => ‖v.val p‖) v i :=
  tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem inputCost_nn (hv : Allowance V) (ha : 1 ≤ A) (k : ℕ) (v : State) (i : Lattice) :
    0 ≤ inputCost V A k v i := by
  have hn : 0 ≤ length i := norm_nonneg _
  have an := zero_le_one.trans ha
  have mc := mixCost_nn hv v i
  unfold inputCost
  positivity

theorem historyCost_nn (hv : Allowance V) (ha : 1 ≤ A) (k : ℕ) (v : State) (i : Lattice) :
    0 ≤ historyCost V A k v i := by
  have hn : 0 ≤ length i := norm_nonneg _
  have an := zero_le_one.trans ha
  have mc := selfMixCost_nn v i
  have vi := hv.nn i
  exact add_nonneg (inputCost_nn hv ha k v i) (by positivity)

private theorem slope_majorant (run : Run u g s T) (hb : b ∈ Ico s T) :
    ∃ P : Lattice → ℝ, Summable P ∧ ∀ p, ∀ t ∈ Icc s b,
      (length p * ‖(u t).val p‖)^2 ≤ P p := by
  obtain ⟨M,cap⟩ := isCompact_Icc.exists_bound_of_continuousOn (run.arc b hb).regular
  refine ⟨_, LatticeBound.summable_inverse_fourth.mul_left (M^2), ?_⟩
  intro p t ht
  by_cases hp : p = 0
  · simp only [hp,(u t).property.1.1,norm_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have pos := zero_lt_one.trans_le (frequency_gap hp)
  have h : profile 3 (u t).val p ≤ M := by
    rw [← norm_weighted]
    exact (lp.norm_apply_le_norm (by norm_num) (hilbert3 (u t)) p).trans (cap t ht)
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by unfold profile; positivity) h 2)
  unfold profile
  ring

private theorem drop_weight (hz : V 0 = 0) (p : Lattice) :
    V p ^ 2 ≤ (length p * V p)^2 := by
  by_cases hp : p = 0
  · simp [hp, hz]
  rw [mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (frequency_gap hp))

theorem inputSquares_cont (run : Run u g s T) (hb : b ∈ Ico s T) (i : Lattice) :
    ContinuousOn (fun y => inputSquares (u y) i) (Icc s b) := by
  obtain ⟨P,summ,cap⟩ := slope_majorant run hb
  have row := OutputMass.row_cont (run.arc b hb).regular
  unfold inputSquares
  apply continuousOn_tsum _ (summ.mul_right ((Real.sqrt (RelayLate.reserve (u s) g s T))^2)) _
  · intro p
    exact (((row p).norm.const_mul (length p ^ 1)).pow 2).mul ((row (i-p)).norm.pow 2)
  intro p t ht
  rw [Real.norm_of_nonneg (by positivity),profile,pow_one]
  exact mul_le_mul (cap p t ht) (pow_le_pow_left₀ (norm_nonneg _)
    (run.row ⟨ht.1,ht.2.trans_lt hb.2⟩ (i-p)) 2) (sq_nonneg _)
    ((sq_nonneg _).trans (cap p t ht))

private theorem mix_cont (run : Run u g s T) (hb : b ∈ Ico s T)
    {f : ℝ → Lattice → ℝ} {Q : Lattice → ℝ}
    (cont : ∀ p, ContinuousOn (fun t => f t p) (Icc s b)) (summ : Summable Q)
    (cap : ∀ p, ∀ t ∈ Icc s b, f t p ^ 2 ≤ Q p) (i : Lattice) :
    ContinuousOn (fun y => mixCost (f y) (u y) i) (Icc s b) := by
  obtain ⟨P,ps,pc⟩ := slope_majorant run hb
  have rev : Summable (fun p => P (i-p)) := (Equiv.subLeft i).summable_iff.mpr ps
  unfold mixCost
  apply continuousOn_tsum _ (summ.add rev) _
  · intro p
    exact (cont p).mul (OutputMass.row_cont (run.arc b hb).regular (i-p)).norm
  intro p t ht
  have wz := drop_weight (V := fun q => ‖(u t).val q‖) (by simp [(u t).property.1.1]) (i-p)
  refine le_trans ?_ (add_le_add (cap p t ht) (wz.trans (pc (i-p) t ht)))
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (norm_nonneg _)]
  nlinarith [sq_nonneg (|f t p| - ‖(u t).val (i-p)‖),sq_abs (f t p)]

theorem mixCost_cont (run : Run u g s T) (hb : b ∈ Ico s T) (hv : Allowance V)
    (i : Lattice) : ContinuousOn (fun y => mixCost V (u y) i) (Icc s b) :=
  mix_cont (f := fun _ => V) run hb (fun _ => continuousOn_const) hv.slope
    (fun p _ _ => drop_weight hv.zero p) i

theorem selfMixCost_cont (run : Run u g s T) (hb : b ∈ Ico s T) (i : Lattice) :
    ContinuousOn (fun y => mixCost (fun p => ‖(u y).val p‖) (u y) i) (Icc s b) := by
  obtain ⟨P,summ,cap⟩ := slope_majorant run hb
  apply mix_cont (f := fun y p => ‖(u y).val p‖) run hb
    (fun p => (OutputMass.row_cont (run.arc b hb).regular p).norm) summ _ i
  exact fun p t ht => (drop_weight (V := fun q => ‖(u t).val q‖)
    (by simp [(u t).property.1.1]) p).trans (cap p t ht)

theorem inputCost_cont (run : Run u g s T) (hb : b ∈ Ico s T) (hv : Allowance V)
    (A : ℝ) (k : ℕ) (i : Lattice) :
    ContinuousOn (fun y => inputCost V A k (u y) i) (Icc s b) := by
  have row := (OutputMass.row_cont (run.arc b hb).regular i).norm
  exact ((row.const_mul (4*A*length i)).mul (mixCost_cont run hb hv i)).add
    ((row.const_mul 2).mul ((inputSquares_cont run hb i).const_mul (k:ℝ)).sqrt)

theorem historyCost_cont (run : Run u g s T) (hb : b ∈ Ico s T) (hv : Allowance V)
    (A : ℝ) (k : ℕ) (i : Lattice) :
    ContinuousOn (fun y => historyCost V A k (u y) i) (Icc s b) :=
  (inputCost_cont run hb hv A k i).add
    ((selfMixCost_cont run hb i).const_mul (2*A*length i*V i))

end
end APulso.CutFlow
