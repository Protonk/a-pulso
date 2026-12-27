import APulso.BrocotWindow

/-! The work that survives diffusion and lies beyond a fixed depth.
Both endpoints used to integrate the rate must be attained. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set Filter Topology
noncomputable section

def work (a : State) (d n : ℕ) (b t : ℝ) :=
  let w := fun k => weight n k - weight d k
  ∫ s in b..t, 2 * (transfer w (PeriodicIVP.flow.value a s) -
    dissipation w (PeriodicIVP.flow.value a s))

private theorem band (v : State) (d n : ℕ) :
    meter (fun k => weight n k - weight d k) v = Q n v - Q d v := by
  have h (i : ℕ) := Summable.of_norm_bounded
    (lower_order v.property.1.1 (by decide : 1 ≤ 5) v.property.2) (row_bound i v)
  unfold Q meter
  rw [← (h n).tsum_sub (h d)]
  exact tsum_congr fun k => sub_mul ..

theorem work_eq {a : State} {d n : ℕ} (dn : d ≤ n) {b t : ℝ}
    (hb : 0 ≤ b) (bt : b ≤ t) (live : t ∈ (flowPrefix a).attained) :
    work a d n b t =
      (Q n (PeriodicIVP.flow.value a t) - Q d (PeriodicIVP.flow.value a t)) -
      (Q n (PeriodicIVP.flow.value a b) - Q d (PeriodicIVP.flow.value a b)) := by
  have bounds (k : Lattice) : 0 ≤ weight n k - weight d k ∧
      weight n k - weight d k ≤ length k ^ 2 := by
    refine ⟨sub_nonneg.mpr ?_, (sub_le_self _ (weight_bounds d k).1).trans (weight_bounds n k).2⟩
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => cost_mono _ dn) (sq_nonneg _)
  simpa only [band,work] using meter_balance bounds a hb bt live.2

/-- A bounded amount of work on the descendants of even one fixed
depth, starting from any one attained date, excludes a finite endpoint.
The depth at the other end of the band is prescribed in advance. -/
theorem late_work {a : State} {H b : ℝ} (stop : PeriodicIVP.flow.limit a = some H)
    (hb : b ∈ Ico 0 H) (d : ℕ) (K : ℝ) :
    ∀ᶠ N in atTop, d ≤ 2*N^2 ∧ b ≤ start H N ∧
      ∃ t ∈ Icc (start H N) (finish H N), t ∈ (flowPrefix a).attained ∧
        K < work a d (2*N^2) b t := by
  obtain ⟨_,past,lim⟩ := (endpoint_iff a H).mp stop
  obtain ⟨C,hC⟩ := Q_uniform d a
  let B := K + C + sizeAt 1 (PeriodicIVP.flow.value a b).val ^ 2
  have low : Tendsto (fun N : ℕ => 16384 * B / (N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop d, starts_late hb.2,
    lim.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    low.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with N hn nd hs big small
  have dn : d ≤ 2*N^2 := nd.trans ((show N ≤ N^2 by
    simpa using Nat.pow_le_pow_right hn (by decide : 1 ≤ 2)).trans (by omega))
  refine ⟨dn,hs,?_⟩
  obtain ⟨lt,ht,_⟩ := window H hn
  have hs0 := hb.1.trans hs
  have endLive := past (show finish H N ∈ Ico 0 H from ⟨hs0.trans lt.le,ht⟩)
  by_contra! bounded
  apply big.not_ge
  apply le_trans _ small.le
  apply (score_bounds hn hs0 endLive ?_).2
  intro t h
  have live := past (show t ∈ Ico 0 H from ⟨hs0.trans h.1,h.2.trans_lt ht⟩)
  have bound := bounded t h live
  rw [work_eq dn hb.1 (hs.trans h.1) live] at bound
  have cap : Q (2*N^2) (PeriodicIVP.flow.value a t) ≤ B := by
    unfold B
    linarith only [bound,hC t live.1 live.2,
      Q_le (2*N^2) (PeriodicIVP.flow.value a b),Q_nonneg d (PeriodicIVP.flow.value a b)]
  exact (min_le_right ..).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left cap (by norm_num)) (by positivity))

/-- The quantifier over time is confined to a finite horizon. -/
theorem unbounded_iff (a : State) :
    observable a = 0 ↔ ∃ H : ℝ, ∀ K : ℝ, ∃ t ∈ (flowPrefix a).attained, t < H ∧
      ∃ n : ℕ, K < Q n (PeriodicIVP.flow.value a t) := by
  constructor
  · intro zero
    obtain ⟨H,stop⟩ := (observable_zero_iff_breakdown a).mp zero
    refine ⟨H,fun K => ?_⟩
    obtain ⟨N,_,hs,t,h,live,gt⟩ := (late_work stop
      (show (0:ℝ) ∈ Ico 0 H from ⟨le_rfl,PeriodicIVP.flow.positive a _ stop⟩) 0 K).exists
    rw [work_eq (Nat.zero_le _) le_rfl (hs.trans h.1) live,Q_zero,Q_zero] at gt
    refine ⟨t,live,live.2 H stop,2*N^2,?_⟩
    linarith only [gt,Q_nonneg (2*N^2) (PeriodicIVP.flow.value a 0)]
  · rintro ⟨H,high⟩
    apply (observable_zero_iff_breakdown a).mpr
    cases eq : PeriodicIVP.flow.limit a with
    | some t => exact ⟨t,rfl⟩
    | none =>
      obtain ⟨_,h,lt,_⟩ := high 0
      have compact := (sobolev_path PeriodicIVP.flow a (by decide : 1 ≤ 3) (h.1.trans lt.le)
        (by simp [before,eq])).pow 2
      obtain ⟨C,cap⟩ := isCompact_Icc.bddAbove_image compact
      obtain ⟨s,l,b,n,gt⟩ := high C
      exact (gt.not_ge ((Q_le n _).trans (cap (mem_image_of_mem _
        (show s ∈ Icc 0 H from ⟨l.1,b.le⟩))))).elim

end
end APulso.Brocot
