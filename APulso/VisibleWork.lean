import APulso.WorkZeros

/-! At one late date, first choose the scales and then the tolerance.
The list of excluded rows can still be chosen last. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.Lifetime Set Filter Topology
noncomputable section

theorem absoluteRedistribution_union (u : State) (S Q : Set Lattice) :
    absoluteRedistribution u (S ∪ Q) ≤
      absoluteRedistribution u S + absoluteRedistribution u Q := by
  classical
  let d := fun k => |redistribution u k|
  have sum : Summable d := (redistribution_sum u).summable.abs
  change (∑' k : (S ∪ Q : Set Lattice), d k) ≤ (∑' k : S, d k) + ∑' k : Q, d k
  rw [tsum_subtype (S ∪ Q) d,tsum_subtype S d,tsum_subtype Q d,
    ←(sum.indicator S).tsum_add (sum.indicator Q)]
  apply (sum.indicator _).tsum_le_tsum _ ((sum.indicator _).add (sum.indicator _))
  intro k
  by_cases h : k ∈ S <;> by_cases e : k ∈ Q <;> simp [h,e,d]

private theorem joint_cost (u : State) (S : Set Lattice) (c : Lattice → ℝ) (δ : ℝ) :
    absoluteRedistribution u (S ∪ {k | |rowWork u k| ≤ δ * c k}) ≤
      absoluteRedistribution u S + quietTotal u univ c δ := by
  refine (absoluteRedistribution_union u S _).trans_eq (congrArg (_ + ·) ?_)
  rw [absoluteRedistribution,tsum_subtype _ (fun k => |redistribution u k|),quietTotal]
  apply tsum_congr
  intro k
  simp [indicator]

/-- The joint bound controls even the absolute sum over everything
discarded. One positive contributor outside has grown and now does
detectable work. The test does not prescribe the sign of that work. -/
theorem late_visible_work {a : State} {H b L : ℝ} (stop : PeriodicIVP.flow.limit a = some H)
    (hb : b ∈ Ico 0 H) (hL : 1 ≤ L) :
    ∀ᶠ N : ℕ in atTop, ∃ s ∈ Ioo (opening H N) (start H N),
      s ∈ (flowPrefix a).attained ∧ b < s ∧ InteriorZeros a s ∧
      let w := PeriodicIVP.flow.value a
      let u := w s
      slopeSize u < (N:ℝ)/16384 ∧ (N:ℝ) * (1 + slopeSize u) < production u - loss u ∧
      ∀ c : Lattice → ℝ, (∀ k, 0 ≤ c k) → ∀ᶠ δ in 𝓝[>] (0:ℝ),
        ∀ F : Finset Lattice, F.card ≤ N →
          2 * L * absoluteRedistribution u
            (coveredKeys u (w b) N F ∪ {k | |rowWork u k| ≤ δ * c k}) < 6 * production u ∧
          ∃ k ∉ F, Real.sqrt N * ‖(w b).val k‖ < ‖u.val k‖ ∧
            0 < redistribution u k ∧ δ * c k < |rowWork u k| ∧
            ∃ r ∈ Ico b s, 0 < gain (w r) k := by
  filter_upwards [late_redistribution_history stop hb (show 1 ≤ 2*L by linarith),
    eventually_ge_atTop 4] with n h hn
  obtain ⟨s,hs,live,bs,zeros,cap,rise,all⟩ := h
  refine ⟨s,hs,live,bs,zeros,cap,rise,?_⟩
  intro c hc
  let w := PeriodicIVP.flow.value a
  let u := w s
  have sh := hs.2.trans (span H hn).2.1
  have gone := no_quiet_after_growth ((endpoint_iff a H).mp stop).2.1 hb.1 sh
  have base := quiet_bound hb.1 bs sh stop live zeros
    (N := n) (by omega) univ (fun k _ => gone k) c
  have small : 2 * (2*L) * quietTotal u univ c 0 < 6 * production u :=
    (mul_le_mul_of_nonneg_left base (by linarith)).trans_lt (all ∅ (by simp)).1
  filter_upwards [((quietTotal_limit u univ c hc).const_mul (2*(2*L))).eventually_lt_const
    small] with δ quiet
  intro F card
  let S := coveredKeys u (w b) n F
  let U := S ∪ {k | |rowWork u k| ≤ δ * c k}
  have joint : 2 * L * absoluteRedistribution u U < 6 * production u := by
    apply (mul_le_mul_of_nonneg_left (joint_cost u S c δ) (by linarith : 0 ≤ 2*L)).trans_lt
    have paid : 2 * (2*L) * absoluteRedistribution u S < 6 * production u := (all F card).1
    linarith only [quiet,paid]
  have nn : 0 ≤ absoluteRedistribution u U := tsum_nonneg fun _ => abs_nonneg _
  obtain ⟨k,outside,pos⟩ := positive_outside u U
    ((le_mul_of_one_le_left nn (by linarith : 1 ≤ 2*L)).trans_lt joint)
  obtain ⟨other,work⟩ := not_or.mp outside
  obtain ⟨absent,larger⟩ := not_or.mp other
  have more := lt_of_not_ge larger
  have big := Real.one_le_sqrt.mpr (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))
  exact ⟨joint,k,absent,more,pos,lt_of_not_ge work,grew_before hb.1 bs.le live k
    ((le_mul_of_one_le_left (norm_nonneg _) big).trans_lt more)⟩

end
end APulso.Brocot
