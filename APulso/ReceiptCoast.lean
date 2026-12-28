import APulso.Receipt
import APulso.RowGain

/-! A difference of initial rates separates the two actual coasts
at every sufficiently early positive time. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Set Filter Topology
noncomputable section

theorem early_attained (u : State) : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ (flowPrefix u).attained := by
  cases e : PeriodicIVP.flow.limit u with
  | none =>
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨(show 0 < t from ht).le,fun m hm => by rw [e] at hm; contradiction⟩
  | some T =>
    have hp : 0 < T := PeriodicIVP.flow.positive u T e
    filter_upwards [Ioo_mem_nhdsGT hp] with t ht
    exact ⟨ht.1.le,fun m hm => by rw [e] at hm; cases hm; exact ht.2⟩

theorem rate_change (S : Rows) (u : State) {q : Lattice} (hq : q ∉ S.keys) :
    gain (omitRows S u) q - gain u q = outsideReceipt S u q := by
  rw [gain,gain,omitRows_apply,if_neg hq, outsideReceipt,if_neg hq]
  ring

theorem early_difference (S : Rows) (u : State) {q : Lattice}
    (more : 0 < outsideReceipt S u q) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ (flowPrefix u).attained ∧
      t ∈ (flowPrefix (omitRows S u)).attained ∧
      ‖(PeriodicIVP.flow.value u t).val q‖^2 <
        ‖(PeriodicIVP.flow.value (omitRows S u) t).val q‖^2 := by
  have hq : q ∉ S.keys := by
    intro h
    simp [outsideReceipt,h] at more
  let v := omitRows S u
  have eq : v.val q = u.val q := by rw [show v = omitRows S u from rfl,omitRows_apply,if_neg hq]
  have der (a : State) := gain_rate a q le_rfl (PeriodicIVP.flow.positive a)
  have d := (der v).sub (der u)
  rw [PeriodicIVP.flow.initial,PeriodicIVP.flow.initial,← mul_sub] at d
  have h : 0 < 2 * (gain v q - gain u q) := mul_pos (by norm_num)
    (by rw [show v = omitRows S u from rfl,rate_change S u hq]; exact more)
  have lim := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp
    (d.mono Ioi_subset_Ici_self)
  filter_upwards [early_attained u,early_attained v,lim.eventually (lt_mem_nhds h),self_mem_nhdsWithin]
    with t hu hv ht ht0
  have p : 0 < t := ht0
  simp only [slope_def_field,Pi.sub_apply,PeriodicIVP.flow.initial,eq,sub_self,sub_zero] at ht
  exact ⟨hu,hv,sub_pos.mp ((lt_div_iff₀ p).mp ht |>.trans_le' (by simp))⟩

/-- A list recording little of the absolute change also misses almost
all the signed change. This conclusion allows either sign within the list. -/
theorem beyond_list (u : State) (S : Finset Lattice) (k : Lattice) {L : ℝ} (hL : 1 ≤ L)
    (small : L * (∑ q ∈ S, |outsideReceipt (Rows.pair k) u q|) < gain u k) :
    let r := outsideReceipt (Rows.pair k) u
    2 * rowWork u k - gain u k / L < (∑' q, if q ∈ S then 0 else r q) ∧
      ∃ q ∉ S, 0 < r q := by
  let r := outsideReceipt (Rows.pair k) u
  have hp : 0 < L := by linarith
  have h : (∑ q ∈ S, |r q|) < gain u k / L := (lt_div_iff₀' hp).mpr small
  have inside : HasSum (fun q => if q ∈ S then r q else 0) (∑ q ∈ S, r q) := by
    have b := hasSum_sum (s := S) (fun q _ => hasSum_ite_eq q (r q))
    simpa only [Finset.sum_ite_eq] using b
  have all : HasSum r (2 * rowWork u k) := by
    rw [← pair_sum]
    exact outsideReceipt_sum _ _
  have rest : HasSum (fun q => if q ∈ S then 0 else r q)
      (2 * rowWork u k - ∑ q ∈ S, r q) := by
    refine (all.sub inside).congr_fun ?_
    intro q
    by_cases hq : q ∈ S <;> simp [hq]
  have avg : (∑ q ∈ S, r q) < gain u k / L :=
    lt_of_le_of_lt (Finset.sum_le_sum fun _ _ => le_abs_self _) h
  refine ⟨by rw [rest.tsum_eq]; exact sub_lt_sub_left avg _,?_⟩
  have pos : 0 < gain u k := lt_of_le_of_lt (by positivity) small
  have le : gain u k ≤ rowWork u k := sub_le_self _ (by positivity)
  have bound := div_le_self pos.le hL
  by_contra! no
  have nonpos : ∀ q, (if q ∈ S then 0 else r q) ≤ 0 := by
    intro q
    split
    · exact le_rfl
    · exact no q ‹_›
  have b := rest.tsum_eq.symm.le.trans (tsum_nonpos nonpos)
  linarith

end
end APulso.Brocot
