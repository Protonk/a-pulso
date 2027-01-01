import APulso.TradeFunding
import APulso.TradeDivide

/-! Debit each supplier for any matches already made. Match its remaining
net delivery to the positive net work it received from other outsiders,
through the end of the delivery interval. The amount funded leaves
enough room for a strictly ordered assignment of dates. -/

namespace APulso.CutFlow.Trade
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Finset Filter
noncomputable section

variable {u g : ℝ → State} {s T b₀ A ε l δ : ℝ} {k : ℕ}
    {V C D : Lattice → ℝ} {F H : Finset Lattice} (I : Trade u s T F 1)

def backed (b₀ : ℝ) (D : Lattice → ℝ) (p : Lattice) :=
  min (max (I.net p - D p) 0) (I.prior b₀ p)

theorem backed_nn (start : b₀ ≤ I.a) (p : Lattice) : 0 ≤ I.backed b₀ D p :=
  le_min (le_max_right ..) (I.prior_nn start p)

theorem backed_le (run : Run u g s T) (nn : ∀ p, 0 ≤ D p) (p : Lattice) :
    I.backed b₀ D p ≤ I.paid p :=
  (min_le_left ..).trans (max_le ((sub_le_self _ (nn p)).trans (I.net_le_paid run p))
    (I.paid_nn p))

theorem backed_summable (run : Run u g s T) (start : b₀ ≤ I.a) (nn : ∀ p, 0 ≤ D p) :
    Summable (I.backed b₀ D) :=
  Summable.of_nonneg_of_le (I.backed_nn start) (I.backed_le run nn) (I.paid_summable run)

variable (top : Orders u g s b₀ T V C A l ε k)
    (start : b₀ < I.a) (size : l^2 * (F.card : ℝ) ≤ k)
    (guards : ∀ q ∈ Set.Icc I.a I.b, ∀ i ∈ F,
      historyCost C A k (u q) i < l * LineWork.work (u q) i)

/-- A conservative part of the smaller entry. Deduct any previous
claim and the whole interval's idle charge before dividing by the price. -/
def funded (C : Lattice → ℝ) (A ε : ℝ) (D : Lattice → ℝ) (p : Lattice) :=
  max ((I.net p - D p - I.read (fun v => idleCharge C A F v p)) / price A ε) 0

theorem funded_nn (p : Lattice) : 0 ≤ I.funded C A ε D p := le_max_right ..

include top start size in
theorem funded_le (nn : ∀ p, 0 ≤ D p) (p : Lattice) :
    I.funded C A ε D p ≤ I.backed b₀ D p := by
  have h := price_lower top.factor top.accuracy
  have pp := zero_le_one.trans_lt (price_gt_one top.factor top.accuracy)
  have low : 0 ≤ I.read (fun v => idleCharge C A F v p) :=
    div_nonneg (intervalIntegral.integral_nonneg I.span.le
      (fun q _ => idleCharge_nn top.allowance top.factor F (u q) p)) I.pos.le
  refine max_le (le_min ((div_le_iff₀' pp).mpr ?_) ((div_le_iff₀' pp).mpr ?_))
    (I.backed_nn start.le p)
  · exact ((sub_le_self _ low).trans (le_max_left ..)).trans
      (le_mul_of_one_le_left (le_max_right ..) h)
  linarith only [I.supply_bound top start size p,nn p]

include top start size in
theorem funded_summable (nn : ∀ p, 0 ≤ D p) : Summable (I.funded C A ε D) :=
  Summable.of_nonneg_of_le I.funded_nn (I.funded_le top start size nn)
    (I.backed_summable top.run start.le nn)

include top guards in
theorem funded_finite (W : Finset Lattice) :
    (∑ p ∈ W, (I.net p - D p)) ≤ price A ε * (∑ p ∈ W, I.funded C A ε D p) + l/2 := by
  let idle (p : Lattice) := I.read (fun v => idleCharge C A F v p)
  have each (p : Lattice) : I.net p - D p ≤ price A ε * I.funded C A ε D p + idle p := by
    rw [← sub_le_iff_le_add]
    exact (div_le_iff₀' (zero_le_one.trans_lt (price_gt_one top.factor top.accuracy))).mp
      (le_max_left ..)
  refine (sum_le_sum (s := W) (fun p _ => each p)).trans ?_
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add le_rfl (I.idle_bound top.run top.allowance top.factor top.fraction.1 guards W)

include top start size guards in
theorem funded_sum (nn : ∀ p, 0 ≤ D p) (spent : HasSum D δ) :
    1 - δ ≤ price A ε * (∑' p, I.funded C A ε D p) + l/2 := by
  have sm := I.funded_summable top start size nn
  apply le_of_tendsto ((I.net_sum top.run).sub spent)
  refine Eventually.of_forall fun W => (I.funded_finite top guards W).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (sm.sum_le_tsum W fun p _ => I.funded_nn p)
    (zero_le_one.trans (price_lower top.factor top.accuracy))) le_rfl

include top start size guards in
theorem funded_total :
    1 ≤ price A ε * (∑' p, I.funded C A ε 0 p) + l/2 := by
  simpa only [sub_zero] using I.funded_sum top start size guards
    (D := 0) (fun _ => le_rfl) hasSum_zero

variable (J : Trade u s T F (-1))

include top start size in
theorem no_reuse (p : Lattice) :
    I.credit J p + I.funded C A ε (I.credit J) p ≤ I.paid p := by
  rw [← le_sub_iff_add_le']
  refine (I.funded_le top start size (I.credit_nn J) p).trans ?_
  exact (min_le_left ..).trans (max_le (sub_le_sub (I.net_le_paid top.run p) le_rfl)
    (sub_nonneg.mpr (min_le_left ..)))

include top start size guards in
theorem after_credit :
    1 - I.overlap J ≤ price A ε * (∑' p, I.funded C A ε (I.credit J) p) + l/2 :=
  I.funded_sum top start size guards (I.credit_nn J) (I.credit_summable J top.run).hasSum

end
end APulso.CutFlow.Trade
