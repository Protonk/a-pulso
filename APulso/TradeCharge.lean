import APulso.CompanyTrade

/-! Charge a transported key at its allowance throughout a receiving
window. Summing these charges uses only the transported input's half
of the convolution budget. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set MeasureTheory Finset
noncomputable section

def idleCharge (C : Lattice → ℝ) (A : ℝ) (F : Finset Lattice) (v : State) (p : Lattice) :=
  ∑ i ∈ F, 2*A*length i*‖v.val i‖ * (C p * ‖v.val (i-p)‖)

variable {u g : ℝ → State} {s T x y A l : ℝ} {C : Lattice → ℝ} {F : Finset Lattice} {k : ℕ}

theorem idleCharge_nn (hc : Allowance C) (ha : 1 ≤ A) (F : Finset Lattice)
    (v : State) (p : Lattice) : 0 ≤ idleCharge C A F v p := by
  have an := zero_le_one.trans ha
  have cp := hc.nn p
  refine sum_nonneg fun i _ => ?_
  have ln : 0 ≤ length i := norm_nonneg _
  positivity

theorem idleCharge_cont (run : Run u g s T) (sx : s ≤ x) (xy : x ≤ y) (yt : y < T)
    (C : Lattice → ℝ) (A : ℝ) (F : Finset Lattice) (p : Lattice) :
    ContinuousOn (fun q => idleCharge C A F (u q) p) (Icc x y) := by
  have arc := (run.arc y ⟨sx.trans xy,yt⟩).restrict sx le_rfl
  have row i := (OutputMass.row_cont arc.regular i).norm
  exact continuousOn_finsetSum F fun i _ =>
    ((row i).const_mul (2*A*length i)).mul ((row (i-p)).const_mul (C p))

theorem exterior_le_idleCharge (hc : Allowance C) (ha : 1 ≤ A) (F : Finset Lattice)
    {v : State} {p : Lattice} (low : ¬ Above C A v p) :
    exteriorWork v F 1 p ≤ idleCharge C A F v p := by
  by_cases hp : p ∈ F
  · rw [exteriorWork,if_pos hp]
    exact idleCharge_nn hc ha F v p
  rw [exteriorWork,if_neg hp,one_mul]
  refine sum_le_sum fun i _ => ?_
  have ln : 0 ≤ length i := norm_nonneg _
  have small : ‖v.val p‖ ≤ A*C p := le_of_not_gt low
  have term := (ReturnQuota.at_output v i p).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right small (norm_nonneg _)) ln)
  exact (mul_le_mul_of_nonneg_left ((real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left term (norm_nonneg _))) zero_le_two).trans_eq (by ring)

/-- No bound on the size of the list is needed, even if some of its
keys exceed their allowances. -/
theorem idleCharge_sum (hc : Allowance C) (ha : 1 ≤ A) (F W : Finset Lattice)
    (v : State) (k : ℕ) :
    (∑ p ∈ W, idleCharge C A F v p) ≤ (∑ i ∈ F, historyCost C A k v i)/2 := by
  have slope : Summable (fun p => (length p * ‖v.val p‖)^2) := by
    simpa only [profile,pow_one] using (Brocot.squares v 1 (by decide)).summable
  have conv := SupplyConvolution.converges hc.zero (by simp [v.property.1.1]) hc.slope slope
  have an := zero_le_one.trans ha
  unfold idleCharge
  rw [sum_comm,Finset.sum_div]
  refine sum_le_sum fun i _ => ?_
  have ln : 0 ≤ length i := norm_nonneg _
  have ci := hc.nn i
  have self := selfMixCost_nn v i
  have part : (∑ p ∈ W, C p * ‖v.val (i-p)‖) ≤ mixCost C v i :=
    (conv i).sum_le_tsum W fun p _ => mul_nonneg (hc.nn p) (norm_nonneg _)
  rw [← mul_sum,le_div_iff₀ zero_lt_two,historyCost,inputCost]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  have le := mul_le_mul_of_nonneg_left part (by positivity : 0 ≤ 2*A*length i*‖v.val i‖)
  exact (mul_le_mul_of_nonneg_right le zero_le_two).trans_eq (by ring)

/-- Normalize by the integral of the company's net receipt on this
same window. All named transported keys together cost at most l/2. -/
theorem Trade.idle_bound (I : Trade u s T F 1) (run : Run u g s T)
    (hc : Allowance C) (ha : 1 ≤ A) (lp : 0 < l)
    (guards : ∀ q ∈ Icc I.a I.b, ∀ i ∈ F, historyCost C A k (u q) i < l * LineWork.work (u q) i)
    (W : Finset Lattice) :
    (∑ p ∈ W, I.read (fun v => idleCharge C A F v p)) ≤ l/2 := by
  have each (p) := idleCharge_cont run I.start I.span.le I.stop C A F p
  have net := (shares_continuous run I.start I.span.le I.stop F 1).1
  have total := (continuousOn_finsetSum W fun p _ => each p).intervalIntegrable_of_Icc
    (μ := volume) I.span.le
  unfold read Trade.total
  rw [← sum_div,← intervalIntegral.integral_finsetSum
    (fun p _ => (each p).intervalIntegrable_of_Icc I.span.le),div_le_iff₀ I.pos,
    ← div_le_iff₀' (half_pos lp),← intervalIntegral.integral_div]
  refine intervalIntegral.integral_mono_on I.span.le (total.div_const _)
    (net.intervalIntegrable_of_Icc I.span.le) fun q hq => ?_
  rw [div_le_iff₀' (half_pos lp),signedCut,one_mul,div_mul_eq_mul_div,mul_sum]
  exact (idleCharge_sum hc ha F W (u q) k).trans
    (div_le_div_of_nonneg_right (sum_le_sum fun i hi => (guards q hq i hi).le) zero_le_two)

end
end APulso.CutFlow
