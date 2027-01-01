import APulso.HistoryContinuous

/-! The old inventory carries two derivatives. With one derivative on
the current amplitudes this pays for a whole derivative on their
convolution. Adding one to the output length also covers key zero. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Brocot Finset Filter
noncomputable section

variable {u g : ℝ → State} {s b₀ T : ℝ} {V : Lattice → ℝ}

theorem mixCost_neg (hv : Allowance V) (v : State) (i : Lattice) :
    mixCost V v (-i) = mixCost V v i := by
  unfold mixCost
  conv_lhs => rw [← (Equiv.neg Lattice).tsum_eq]
  refine tsum_congr fun p => ?_
  change V (-p) * ‖v.val (-i - -p)‖ = _
  rw [hv.even,show -i - -p = -(i-p) by abel,mirror_norm v.property.1]

/-- For input lengths P and Q the price of the output derivative,
after dividing by P² Q, is square summable over the splits. -/
private theorem kernel_price {P Q K : ℝ} (hp : 1 ≤ P) (hq : 1 ≤ Q)
    (hn : 0 ≤ K) (tri : K ≤ P + Q) :
    (1+K)^2 ≤ (9 * (1/P^4) + 1/Q^4) * (P^4 * Q^2) := by
  have pp := zero_lt_one.trans_le hp
  have qp := zero_lt_one.trans_le hq
  have step : (1+K)^2 ≤ 2*P^2 + 8*Q^2 :=
    (pow_le_pow_left₀ (by positivity) (show 1+K ≤ P+2*Q by linarith) 2).trans
      (by nlinarith only [sq_nonneg (P-2*Q)])
  apply step.trans
  field_simp
  nlinarith only [sq_nonneg (P^2-Q^2)]

private theorem order_price (hv : Allowance V) (v : State) (i p : Lattice) :
    ((1+length i) * (V p * ‖v.val (i-p)‖))^2 ≤
      (9 * (1/length p^4) + 1/length (i-p)^4) *
        ((length p * (length p * V p))^2 * (length (i-p) * ‖v.val (i-p)‖)^2) := by
  by_cases hp : p = 0
  · simp [hp,hv.zero]
  by_cases hq : i-p = 0
  · simp [hq,v.property.1.1]
  have vec : vector i = vector p + vector (i-p) := by
    ext j
    fin_cases j <;> simp [vector]
  have tri : length i ≤ length p + length (i-p) := by
    unfold length
    rw [vec]
    exact norm_add_le _ _
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right
    (kernel_price (frequency_gap hp) (frequency_gap hq) (norm_nonneg _) tri)
    (sq_nonneg _)).trans_eq (by ring)

/-- A finite second derivative on the allowance pays a full derivative
on the convolution. -/
theorem Allowance.mix_bound (hv : Allowance V)
    (second : Summable (fun p => (length p ^ 2 * V p)^2)) :
    ∃ C : ℝ, ∀ (v : State) (F : Finset Lattice),
      (∑ i ∈ F, (1+length i)^2 * mixCost V v i ^ 2) ≤ C * slopeSize v := by
  let W (p : Lattice) := 1 / length p ^ 4
  let H (p : Lattice) := length p * V p
  have sw : Summable W := LatticeBound.summable_inverse_fourth
  have sh : Summable (fun p => (length p * H p)^2) := by
    simpa only [H,← mul_assoc,← sq] using second
  refine ⟨(9 * (∑' p, W p) + ∑' p, W p) * (∑' p, (length p * H p)^2), ?_⟩
  intro v F
  let x (p : Lattice) := ‖v.val p‖
  let f (i p : Lattice) := (length p * H p)^2 * (length (i-p) * x (i-p))^2
  have fn (i p) : 0 ≤ f i p := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have sx : HasSum (fun p => (length p * x p)^2) (slopeSize v) := by
    simpa only [x,profile,pow_one,slopeSize] using squares v 1 (by decide)
  have pairs := SupplyConvolution.pairs sh.hasSum sx
  have fs (i) : Summable (f i) := pairs.summable.prod_factor i
  have total := pairs.prod_fiberwise (g := fun i => ∑' p, f i p) fun i => (fs i).hasSum
  have all := (total.mul_left (9 * (∑' p, W p) + ∑' p, W p))
  rw [mul_assoc]
  refine le_trans (sum_le_sum ?_) ((all.summable.sum_le_tsum F
    (fun i _ => mul_nonneg (by unfold W; positivity) (tsum_nonneg (fn i)))).trans_eq all.tsum_eq)
  intro i _
  have rev : HasSum (fun p => W (i-p)) (∑' p, W p) := (Equiv.subLeft i).hasSum_iff.mpr sw.hasSum
  have price := (sw.hasSum.mul_left 9).add rev
  have sxv := SupplyConvolution.converges hv.zero (show x 0 = 0 by simp [x,v.property.1.1])
    hv.slope sx.summable i
  rw [← mul_pow]
  apply le_of_tendsto ((sxv.hasSum.mul_left (1+length i)).pow 2)
  refine Eventually.of_forall fun S => ?_
  have nn (p : Lattice) : 0 ≤ 9 * W p + W (i-p) := by unfold W; positivity
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (fun p _ => nn p) (fun p _ => fn i p) (fun p _ => order_price hv v i p)).trans ?_
  exact mul_le_mul ((price.summable.sum_le_tsum S (fun p _ => nn p)).trans_eq price.tsum_eq)
    ((fs i).sum_le_tsum S (fun p _ => fn i p)) (sum_nonneg fun p _ => fn i p)
    (by unfold W; positivity)

/-- One bound for all finite lists, at any date in the motion. -/
theorem Inventory.mix_bound (hv : Inventory u g s b₀ T V) :
    ∃ C : ℝ, ∀ (v : State) (F : Finset Lattice),
      (∑ i ∈ F, (1+length i)^2 * mixCost V v i ^ 2) ≤ C * slopeSize v :=
  hv.toAllowance.mix_bound hv.second

end
end APulso.CutFlow
