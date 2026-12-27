import APulso.BrocotCoast
import Toromi.LifetimeSmoothing

/-! A fixed schedule of observations strictly before a proposed endpoint.
Only windows with an attained right edge are used. The two limits refer
to attainment at H, independently of what happens after H. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set Filter Topology MeasureTheory
noncomputable section

def start (H : ℝ) (N : ℕ) := H - 1 / (N:ℝ)^2
def finish (H : ℝ) (N : ℕ) := H - 1 / (2 * (N:ℝ)^2)

/-- Cap each reading before taking its time average. -/
def reading (N : ℕ) (a : State) := min 1 (16384 * Q (2*N^2) a / N)

def score (a : State) (H : ℝ) (N : ℕ) :=
  2 * (N:ℝ)^2 * ∫ s in start H N..finish H N, reading N (PeriodicIVP.flow.value a s)

variable {a : State} {H : ℝ} {N : ℕ}

theorem window (H : ℝ) (hn : 0 < N) :
    start H N < finish H N ∧ finish H N < H ∧
    2 * (N:ℝ)^2 * (finish H N - start H N) = 1 := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  unfold start finish
  refine ⟨sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity)
    (by nlinarith [sq_pos_of_pos hp])) _, sub_lt_self _ (by positivity), ?_⟩
  field_simp
  ring

theorem starts_late {b : ℝ} (lt : b < H) : ∀ᶠ N in atTop, b ≤ start H N := by
  have lim : Tendsto (fun n : ℕ => 1 / (n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (n := 2) (by decide)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [lim.eventually (gt_mem_nhds (sub_pos.mpr lt))] with n hn
  unfold start
  linarith only [hn]

theorem reading_cont (N : ℕ) {t : ℝ} (live : t ∈ (flowPrefix a).attained) :
    ContinuousOn (fun s => reading N (PeriodicIVP.flow.value a s)) (Icc 0 t) :=
  continuousOn_const.inf ((continuousOn_const.mul (Q_cont _ a live.1 live.2)).div_const _)

theorem score_bounds (hn : 0 < N) (hs : 0 ≤ start H N)
    (live : finish H N ∈ (flowPrefix a).attained)
    {C : ℝ} (b : ∀ s ∈ Icc (start H N) (finish H N), reading N (PeriodicIVP.flow.value a s) ≤ C) :
    0 ≤ score a H N ∧ score a H N ≤ C := by
  obtain ⟨lt,_,len⟩ := window H hn
  have c := (reading_cont N live).mono (Icc_subset_Icc_left hs)
  have h := intervalIntegral.integral_mono_on (μ := volume) lt.le
    (c.intervalIntegrable_of_Icc lt.le) intervalIntegrable_const b
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  unfold score
  refine ⟨mul_nonneg (by positivity) (intervalIntegral.integral_nonneg lt.le
    (fun s _ => le_min zero_le_one (div_nonneg (mul_nonneg (by norm_num) (Q_nonneg _ _))
      (by positivity)))),?_⟩
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*(N:ℝ)^2)).trans_eq
    (by rw [← mul_assoc,len,one_mul])

theorem score_range (hn : 0 < N) (hs : 0 ≤ start H N)
    (live : finish H N ∈ (flowPrefix a).attained) :
    score a H N ∈ Icc 0 1 :=
  score_bounds hn hs live fun _ _ => min_le_left ..

theorem large_of_miss (hn : 0 < N) {s : ℝ} (hs : start H N ≤ s)
    (live : s ∈ (flowPrefix a).attained) (miss : H ∉ (flowPrefix a).attained)
    (hH : 0 ≤ H) (tail : sizeAt 1 (PeriodicIVP.flow.value a s).val ^ 2 ≤ ((N^2 : ℕ):ℝ)/4096) :
    (N:ℝ)/16384 < Q (2*N^2) (PeriodicIVP.flow.value a s) := by
  by_contra! h
  have nt : N ≤ N^2 := by simpa using Nat.pow_le_pow_right hn (by decide : 1 ≤ 2)
  have step := coast _ hn nt h tail
  have more := (restart_domain a live.1 live.2 step.1).mp step.2
  exact miss ⟨hH,fun m hm => lt_of_le_of_lt (sub_le_iff_le_add.mp hs) (more m hm)⟩

private theorem fallback (hn : 0 < N) {s : ℝ} (hs : start H N ≤ s)
    (live : s ∈ (flowPrefix a).attained) (miss : H ∉ (flowPrefix a).attained)
    (hH : 0 ≤ H) :
    1 ≤ reading N (PeriodicIVP.flow.value a s) +
      4096 / (N:ℝ)^2 * sizeAt 1 (PeriodicIVP.flow.value a s).val ^ 2 := by
  let u := PeriodicIVP.flow.value a s
  have np : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  by_cases tail : sizeAt 1 u.val ^ 2 ≤ ((N^2 : ℕ):ℝ)/4096
  · have q := large_of_miss hn hs live miss hH tail
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact le_min le_rfl ((le_div_iff₀ np).mpr (by change (N:ℝ)/16384 < Q _ _ at q; linarith))
  · push_cast at tail
    apply le_add_of_nonneg_of_le (le_min zero_le_one
      (div_nonneg (mul_nonneg (by norm_num) (Q_nonneg _ _)) (by positivity)))
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (N:ℝ)^2)]
    change ¬sizeAt 1 (PeriodicIVP.flow.value a s).val ^ 2 ≤ (N:ℝ)^2 / 4096 at tail
    linarith

/-- One completed window can certify arrival beyond its right edge.
The two energy readings pay for frequencies missed by the finite depth. -/
theorem window_bound (hn : 0 < N) (hs : 0 ≤ start H N)
    (live : finish H N ∈ (flowPrefix a).attained) (miss : H ∉ (flowPrefix a).attained) :
    1 ≤ score a H N + 4096 * (energy (PeriodicIVP.flow.value a (start H N)) -
      energy (PeriodicIVP.flow.value a (finish H N))) := by
  obtain ⟨lt,ht,len⟩ := window H hn
  have cr := ((reading_cont N live).mono (Icc_subset_Icc_left hs)).intervalIntegrable_of_Icc
    (μ := volume) lt.le
  have cy := (((sobolev_path _ a (by decide : 1 ≤ 3) live.1 live.2).pow 2).mono
    (Icc_subset_Icc_left hs)).intervalIntegrable_of_Icc (μ := volume) lt.le
  have h := intervalIntegral.integral_mono_on lt.le intervalIntegrable_const
    (cr.add (cy.const_mul (4096/(N:ℝ)^2))) (fun s h =>
      fallback hn h.1 ⟨hs.trans h.1,fun m hm => h.2.trans_lt (live.2 m hm)⟩ miss (live.1.trans ht.le))
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one,
    intervalIntegral.integral_add cr (cy.const_mul _),intervalIntegral.integral_const_mul] at h
  have b := FlowEnergy.balance a hs lt.le live.2
  have e := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*(N:ℝ)^2)
  have np : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  rw [len,mul_add,← mul_assoc (2*(N:ℝ)^2) (4096/(N:ℝ)^2),
    show 2*(N:ℝ)^2 * (4096/(N:ℝ)^2) = 8192 by field_simp; ring] at e
  simp only [Pi.pow_apply] at e
  unfold score energy
  linarith only [b,e]

theorem certify (hn : 0 < N) (hs : 0 ≤ start H N)
    (live : finish H N ∈ (flowPrefix a).attained)
    (small : score a H N + 4096 * (energy (PeriodicIVP.flow.value a (start H N)) -
      energy (PeriodicIVP.flow.value a (finish H N))) < 1) :
    H ∈ (flowPrefix a).attained :=
  by_contra fun miss => small.not_ge (window_bound hn hs live miss)

/-- No condition on the lifetime left after H. -/
theorem score_zero (hH : 0 < H) (live : H ∈ (flowPrefix a).attained) :
    Tendsto (score a H) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image
    ((sobolev_path _ a (by decide : 1 ≤ 3) live.1 live.2).pow 2)
  have b : ∀ᶠ N in atTop, 0 ≤ score a H N ∧ score a H N ≤ 16384*C/N := by
    filter_upwards [eventually_gt_atTop 0, starts_late hH] with N hn hs
    obtain ⟨lt,ht,_⟩ := window H hn
    have hf := (exactWeight a).live_prefix (hs.trans lt.le) ht.le live
    apply score_bounds hn hs hf
    intro s h
    have k : sizeAt 1 (PeriodicIVP.flow.value a s).val ^ 2 ≤ C :=
      hC (mem_image_of_mem _ (show s ∈ Icc 0 H from ⟨hs.trans h.1,h.2.trans ht.le⟩))
    exact (min_le_right ..).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((Q_le _ _).trans k) (by norm_num)) (by positivity))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) (b.mono fun _ h => h.1)
    (b.mono fun _ h => h.2)

/-- The energy drop on each window tends to zero. No limiting state at H
is used. The scalar infimum is taken over strictly earlier times. -/
theorem drop_small (hH : 0 < H) (past : Ico 0 H ⊆ (flowPrefix a).attained)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, energy (PeriodicIVP.flow.value a (start H N)) -
      energy (PeriodicIVP.flow.value a (finish H N)) < ε := by
  let E (s) := energy (PeriodicIVP.flow.value a s)
  let S := E '' Ico 0 H
  have lo : BddBelow S := ⟨0,by rintro _ ⟨s,_,rfl⟩; exact energy_nn _⟩
  have ne : S.Nonempty := ⟨E 0,mem_image_of_mem _ ⟨le_rfl,hH⟩⟩
  obtain ⟨_,⟨s,hs,rfl⟩,near⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right (sInf S) he)
  filter_upwards [eventually_gt_atTop 0,starts_late hs.2] with N hn late
  obtain ⟨lt,ht,_⟩ := window H hn
  have live := past (show start H N ∈ Ico 0 H from ⟨hs.1.trans late,lt.trans ht⟩)
  have fall : E (start H N) ≤ E s := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (FlowEnergy.nonincrease_from a hs.1 late live.2) 2
  have floor : sInf S ≤ E (finish H N) :=
    csInf_le lo (mem_image_of_mem _ ⟨live.1.trans lt.le,ht⟩)
  change E _ - E _ < ε
  linarith only [near,fall,floor]

/-- A vanishing fraction of the window can remain far below the cap. -/
theorem score_one (hH : 0 < H) (past : Ico 0 H ⊆ (flowPrefix a).attained)
    (miss : H ∉ (flowPrefix a).attained) : Tendsto (score a H) atTop (𝓝 1) := by
  have ok : ∀ᶠ N in atTop, 0 < N ∧ 0 ≤ start H N ∧ finish H N ∈ (flowPrefix a).attained := by
    filter_upwards [eventually_gt_atTop 0,starts_late hH] with N hn hs
    obtain ⟨lt,ht,_⟩ := window H hn
    exact ⟨hn,hs,past ⟨hs.trans lt.le,ht⟩⟩
  apply tendsto_order.mpr
  constructor
  · intro y hy
    filter_upwards [ok,drop_small hH past (div_pos (sub_pos.mpr hy)
      (by norm_num : (0:ℝ) < 4096))] with N h d
    linarith only [window_bound h.1 h.2.1 h.2.2 miss,d]
  · intro y hy
    exact ok.mono fun N h => lt_of_le_of_lt (score_range h.1 h.2.1 h.2.2).2 hy

theorem arrival_iff (hH : 0 < H) (past : Ico 0 H ⊆ (flowPrefix a).attained) :
    H ∈ (flowPrefix a).attained ↔ Tendsto (score a H) atTop (𝓝 0) := by
  refine ⟨score_zero hH,fun zero => ?_⟩
  by_contra miss
  exact zero_ne_one (tendsto_nhds_unique zero (score_one hH past miss))

/-- A positive answer has a witness on a single strictly earlier interval.
The statement makes no assumption that all times below H were reached. -/
theorem certificate_iff (a : State) (hH : 0 < H) :
    H ∈ (flowPrefix a).attained ↔
      ∃ N : ℕ, 0 < N ∧ 0 ≤ start H N ∧ finish H N ∈ (flowPrefix a).attained ∧
        score a H N + 4096 * (energy (PeriodicIVP.flow.value a (start H N)) -
          energy (PeriodicIVP.flow.value a (finish H N))) < 1 := by
  refine ⟨fun live => ?_,fun ⟨_,hn,hs,hf,small⟩ => certify hn hs hf small⟩
  have past : Ico 0 H ⊆ (flowPrefix a).attained :=
    fun _ h => (exactWeight a).live_prefix h.1 h.2.le live
  obtain ⟨N,hn,hs,q,d⟩ := ((eventually_gt_atTop (0:ℕ)).and ((starts_late hH).and
    (((score_zero hH live).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
    (drop_small hH past (by norm_num : (0:ℝ) < 1/8192))))).exists
  obtain ⟨lt,ht,_⟩ := window H hn
  exact ⟨N,hn,hs,past ⟨hs.trans lt.le,ht⟩,by linarith only [q,d]⟩

/-- A limit of one identifies the finite maximal endpoint, given its
strict past. All observations precede that endpoint. -/
theorem endpoint_iff (a : State) (H : ℝ) :
    PeriodicIVP.flow.limit a = some H ↔
      0 < H ∧ Ico 0 H ⊆ (flowPrefix a).attained ∧ Tendsto (score a H) atTop (𝓝 1) := by
  constructor
  · intro eq
    have pos := PeriodicIVP.flow.positive a H eq
    have past : Ico 0 H ⊆ (flowPrefix a).attained :=
      fun s h => ⟨h.1,by simp [before,eq,h.2]⟩
    exact ⟨pos,past,score_one pos past (fun l => (lt_irrefl _ (l.2 _ eq)))⟩
  · rintro ⟨pos,past,lim⟩
    have miss : H ∉ (flowPrefix a).attained :=
      fun live => zero_ne_one (tendsto_nhds_unique (score_zero pos live) lim)
    cases eq : PeriodicIVP.flow.limit a with
    | none => exact (miss ⟨pos.le,by simp [before,eq]⟩).elim
    | some t =>
      have lo : H ≤ t := by
        by_contra! lt
        exact lt_irrefl _ ((past (show t ∈ Ico 0 H from
          ⟨(PeriodicIVP.flow.positive a _ eq).le,lt⟩)).2 _ eq)
      have hi : t ≤ H := le_of_not_gt fun lt => miss ⟨pos.le,by simp [before,eq,lt]⟩
      rw [le_antisymm hi lo]

theorem zero_iff (a : State) :
    observable a = 0 ↔ ∃ H : ℝ, 0 < H ∧ Ico 0 H ⊆ (flowPrefix a).attained ∧
      Tendsto (score a H) atTop (𝓝 1) := by
  simp_rw [observable_zero_iff_breakdown,endpoint_iff]

/-- Toromi supplies spatial smoothness after any positive restart.
Hence we lose no possible failure by testing smooth initial states. -/
theorem smooth_test :
    (∀ a : State, 0 < observable a) ↔
      ∀ a : State, SpatiallySmooth a → ∀ H : ℝ, 0 < H →
        Ico 0 H ⊆ (flowPrefix a).attained → Tendsto (score a H) atTop (𝓝 0) := by
  constructor
  · exact fun all a _ H hp _ => score_zero hp ((exactWeight a).global_of_pos (all a) H hp.le)
  · intro test a
    apply (observable_pos_iff_global a).mpr
    cases eq : PeriodicIVP.flow.limit a with
    | none => rfl
    | some H =>
      obtain ⟨v,t,smooth,fail⟩ := smooth_breakdown_iff.mpr ⟨a,H,eq⟩
      obtain ⟨pos,past,one⟩ := (endpoint_iff v t).mp fail
      exact (zero_ne_one (tendsto_nhds_unique (test v smooth t pos past) one)).elim

end
end APulso.Brocot
