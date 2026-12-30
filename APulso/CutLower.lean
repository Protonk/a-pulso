import APulso.CutRadialCost
import APulso.CutRadialFlow

/-! Approach to the gap from above on radial cuts. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Brocot Finset Filter MeasureTheory
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T r : ℝ}

theorem ball_atTop : Tendsto ball atTop atTop := by
  apply tendsto_atTop.mpr
  intro F
  suffices ∀ᶠ n : ℕ in atTop, ∀ p ∈ F, p ∈ ball n by exact this
  apply (eventually_all_finset F).mpr
  intro p _
  simp only [mem_ball]
  exact tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (length p))

theorem flux_limit (h : Run u g s T) (hr : r ∈ Set.Ico s T) :
    Tendsto (flux u r T) atTop (𝓝 (TerminalMass.gap u g s T)) :=
  (restart h hr).comp ball_atTop

/-- A lower bound obtained using only the two radial inequalities.
The constant in the conclusion is independent of the starting date. -/
theorem lower_of_bounds {w f : ℕ → ℝ} {B D K : ℝ}
    (cap : ∀ n : ℕ, 0 < n → w n ≤ f n - D + B / (n:ℝ)^2)
    (flow : ∀ n : ℕ, 0 < n → |f (2*n)| ≤ K * Real.sqrt n * w n)
    (lim : Tendsto f atTop (𝓝 D)) (hk : 0 < K) {c : ℝ} (hc : c < D / K) :
    ∀ᶠ n : ℕ in atTop, c < Real.sqrt n * (f n - D) := by
  have big : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  have small : Tendsto (fun n : ℕ => |B| / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have upper := ((lim.comp big).div_const K).sub small
  rw [sub_zero] at upper
  filter_upwards [upper.eventually (lt_mem_nhds hc), eventually_gt_atTop 0] with n hi hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have a : f (2*n) / K ≤ Real.sqrt n * w n := by
    rw [div_le_iff₀ hk,mul_comm _ K,← mul_assoc]
    exact (le_abs_self _).trans (flow n hn)
  have b : Real.sqrt n * (B / (n:ℝ)^2) ≤ |B| / (n:ℝ) := by
    have j : Real.sqrt n ≤ (n:ℝ) := Real.sqrt_le_iff.mpr ⟨pos.le,by nlinarith⟩
    calc
      _ ≤ (n:ℝ) * (|B| / (n:ℝ)^2) :=
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _))
          (Real.sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_right j (by positivity))
      _ = _ := by field_simp
  have total := a.trans (mul_le_mul_of_nonneg_left (cap n hn) (Real.sqrt_nonneg _))
  rw [mul_add] at total
  change c < f (2*n) / K - |B| / (n:ℝ) at hi
  exact hi.trans_le (sub_le_iff_le_add.mpr (total.trans (add_le_add le_rfl b)))

/-- A summable half power on the incoming side would bound the
excess by the unspent part of that same series. -/
theorem half_tail (h : Run u g s T) (hr : r ∈ Set.Ico s T)
    (sm : Summable (fun p => Real.sqrt (length p) * gain u r T p)) (n : ℕ) :
    Real.sqrt n * (flux u r T n - TerminalMass.gap u g s T) ≤
      (∑' p, Real.sqrt (length p) * gain u r T p) -
        ∑ p ∈ ball n, Real.sqrt (length p) * gain u r T p := by
  let d (p) := ∫ t in r..T, out (u t) {p}
  let a (p) := Real.sqrt (length p) * gain u r T p
  have signed : HasSum (fun p => Real.sqrt n * d p + a p)
      (Real.sqrt n * TerminalMass.gap u g s T + ∑' p, a p) :=
    ((rows h hr).mul_left _).add sm.hasSum
  have b : (∑ p ∈ ball n, (Real.sqrt n * d p + a p)) ≤
      Real.sqrt n * TerminalMass.gap u g s T + ∑' p, a p := by
    refine (signed.summable.sum_le_tsum _ ?_).trans_eq signed.tsum_eq
    intro p hp
    have large : (n : ℝ) ≤ length p := le_of_not_gt fun l => hp ((mem_ball n p).mpr l)
    rw [add_comm,← neg_le_iff_add_nonneg,← mul_neg]
    exact (mul_le_mul_of_nonneg_left (show -d p ≤ gain u r T p from le_max_left ..)
      (Real.sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt large) (gain_nn ..))
  have each (p) (_ : p ∈ ball n) := integrable h hr {p}
  have e : flux u r T n = ∑ p ∈ ball n, d p := by
    simpa only [flux,d,out,sum_singleton,sum_neg_distrib] using intervalIntegral.integral_finsetSum each
  rw [sum_add_distrib,← mul_sum,← e] at b
  change _ ≤ (∑' p, a p) - ∑ p ∈ ball n, a p
  linarith only [b]

theorem radial_excess (h : Run u g s T) (hr : r ∈ Set.Ico s T) {c : ℝ}
    (hc : c < TerminalMass.gap u g s T / (12 * (1 + 2 * RelayLate.reserve (u s) g s T))) :
    ∀ᶠ n : ℕ in atTop, c < Real.sqrt n * (flux u r T n - TerminalMass.gap u g s T) := by
  have m := (energy_nn _).trans (h.energy_le hr)
  exact lower_of_bounds (fun _ hn => hot_bound h hr hn)
    (fun _ hn => radial_bound h hr hn) (flux_limit h hr) (by positivity) hc

theorem half_moment (h : Run u g s T) (hr : r ∈ Set.Ico s T)
    (hd : 0 < TerminalMass.gap u g s T) :
    ¬ Summable (fun p => Real.sqrt (length p) * gain u r T p) := by
  intro sm
  let a (p) := Real.sqrt (length p) * gain u r T p
  have lim : Tendsto (fun F : Finset Lattice => ∑ p ∈ F, a p) atTop (𝓝 (∑' p, a p)) :=
    sm.hasSum
  have zero := (lim.comp ball_atTop).const_sub (∑' p, a p)
  rw [sub_self] at zero
  have m := (energy_nn _).trans (h.energy_le hr)
  obtain ⟨c,hc,lo⟩ := exists_between (show (0:ℝ) <
    TerminalMass.gap u g s T / (12 * (1 + 2 * RelayLate.reserve (u s) g s T)) by positivity)
  obtain ⟨n,hi,low⟩ := ((radial_excess h hr lo).and (zero.eventually (gt_mem_nhds hc))).exists
  exact hi.not_ge ((half_tail h hr sm n).trans low.le)

end
end APulso.CutFlow
