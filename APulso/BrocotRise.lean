import APulso.BrocotClock

/-! The full squared slope between two late observations. The first
date can be fixed in advance. We may start measuring the rise at
any later date in the interval. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set Filter Topology MeasureTheory
noncomputable section

def slopeSize (u : State) := sizeAt 1 u.val ^ 2

def production (u : State) := transfer (fun k => length k ^ 2) u
def loss (u : State) := dissipation (fun k => length k ^ 2) u

theorem slopeSize_eq (u : State) :
    meter (fun k => length k ^ 2) u = slopeSize u := by
  unfold slopeSize sizeAt totalSize
  rw [Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
  simp [meter,profile,mul_pow]

theorem loss_eq (u : State) : loss u = sizeAt 2 u.val ^ 2 := by
  unfold sizeAt totalSize
  rw [Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
  unfold loss dissipation
  apply tsum_congr
  intro k
  simp only [profile, mul_pow, ← sq]

theorem energy_eq (u : State) : sizeAt 0 u.val ^ 2 = energy u := by
  simp [sizeAt,totalSize,profile,energy,FixedReceiver.l2]

variable {a : State} {b t H : ℝ} {N : ℕ}

theorem slope_rate (a : State) (live : t ∈ (flowPrefix a).attained) :
    HasDerivWithinAt (fun s => slopeSize (PeriodicIVP.flow.value a s))
      (2 * (production (PeriodicIVP.flow.value a t) - loss (PeriodicIVP.flow.value a t)))
      (Ici t) t := by
  have h := meter_rate (w := fun k => length k ^ 2)
    (fun _ => ⟨sq_nonneg _, le_rfl⟩) a live.1 live.2
  simp_rw [slopeSize_eq] at h
  exact h

/-- A rise can be charged against elapsed time and the actual drop of
energy. A strict excess must also occur at an instant before the end. -/
theorem rate_witness (hb : 0 ≤ b) (bt : b ≤ t) (live : t ∈ (flowPrefix a).attained)
    (A : ℝ)
    (gain : A * (2*(t-b) + energy (PeriodicIVP.flow.value a b) -
        energy (PeriodicIVP.flow.value a t)) <
      slopeSize (PeriodicIVP.flow.value a t) - slopeSize (PeriodicIVP.flow.value a b)) :
    ∃ s ∈ Ico b t, let u := PeriodicIVP.flow.value a s
                   A * (1 + slopeSize u) < production u - loss u := by
  let u := PeriodicIVP.flow.value a
  let f (s : ℝ) := slopeSize (u s) - A * (2*s - energy (u s))
  let D (s : ℝ) := 2 * (production (u s) - loss (u s)) -
    A * (2 - -2 * slopeSize (u s))
  have c : ContinuousOn f (Icc b t) :=
    (((sobolev_path _ a (by decide : 1 ≤ 3) live.1 live.2).pow 2).sub
      (continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).sub
        (SlowMode.stock_cont live)))).mono (Icc_subset_Icc_left hb)
  have rate (s : ℝ) (hs : s ∈ Ico b t) : HasDerivWithinAt f (D s) (Ici s) s := by
    have l : s ∈ (flowPrefix a).attained :=
      ⟨hb.trans hs.1, fun m hm => hs.2.trans (live.2 m hm)⟩
    have e := (hasDerivAt_id' s).hasDerivWithinAt.const_mul (2:ℝ)
      (s := Ici s)
    rw [mul_one] at e
    exact (slope_rate a l).sub ((e.sub
      (FlowEnergy.kinetic_derivative a l.1 l.2)).const_mul A)
  by_contra! h
  have neg (s : ℝ) (hs : s ∈ Ico b t) : D s ≤ 0 := by
    have le : production (u s) - loss (u s) ≤ A * (1 + slopeSize (u s)) := le_of_not_gt (h s hs)
    unfold D
    linarith only [le]
  have le := SlowMode.decrease bt c rate neg
  unfold f u at le
  linarith only [gain,le]

/-- The final date will be start H N = H−1/N². -/
def opening (H : ℝ) (N : ℕ) := H - 1/(2*(N:ℝ))

theorem opening_late {s : ℝ} (lt : s < H) :
    ∀ᶠ N in atTop, s ≤ opening H N := by
  have lim : Tendsto (fun n : ℕ => (1/2 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually (gt_mem_nhds (sub_pos.mpr lt))] with n hn
  unfold opening
  rw [← div_div]
  linarith only [hn]

theorem span (H : ℝ) (h : 4 ≤ N) :
    opening H N < start H N ∧ start H N < H ∧
      1/4 ≤ (N:ℝ) * (start H N - opening H N) := by
  have n : (4:ℝ) ≤ N := by exact_mod_cast h
  have p : 0 < (N:ℝ) := by linarith
  unfold opening start
  refine ⟨sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity)
    (by nlinarith)) _, sub_lt_self _ (by positivity), ?_⟩
  field_simp
  linarith

/-- No evaluation at H is needed, even for the energy. -/
theorem little_left (past : Ico 0 H ⊆ (flowPrefix a).attained) (hp : 0 < H)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ b ∈ Ico (opening H N) H, ∀ t ∈ Ico b H,
      2*(t-b) + energy (PeriodicIVP.flow.value a b) -
        energy (PeriodicIVP.flow.value a t) < ε := by
  let E (s) := energy (PeriodicIVP.flow.value a s)
  let S := E '' Ico 0 H
  have lo : BddBelow S := ⟨0, by rintro _ ⟨s,_,rfl⟩; exact energy_nn _⟩
  have ne : S.Nonempty := ⟨E 0,mem_image_of_mem _ ⟨le_rfl,hp⟩⟩
  obtain ⟨_,⟨s,hs,rfl⟩,near⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right (sInf S)
    (show 0 < ε/2 by positivity))
  filter_upwards [opening_late hs.2,
    opening_late (show H - ε/4 < H by linarith)] with n hn small
  intro b hb t ht
  have l := past (show b ∈ Ico 0 H from ⟨hs.1.trans (hn.trans hb.1),hb.2⟩)
  have fall : E b ≤ E s := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (FlowEnergy.nonincrease_from a hs.1 (hn.trans hb.1) l.2) 2
  have floor : sInf S ≤ E t :=
    csInf_le lo (mem_image_of_mem _ ⟨l.1.trans ht.1,ht.2⟩)
  change 2*(t-b) + E b - E t < ε
  linarith only [near,fall,floor,small,hb.1,ht.2]

/-- The one-scale case needs only the full squared slope. -/
theorem coast_of_slope (u : State) (hn : 0 < N) (small : slopeSize u ≤ (N:ℝ)/16384) :
    1/(N:ℝ)^2 ∈ (flowPrefix u).attained :=
  coast u hn le_rfl ((Q_le (2*N) _).trans small)
    (by unfold slopeSize at small; linarith [Nat.cast_nonneg (α := ℝ) N])

theorem last_large (stop : PeriodicIVP.flow.limit a = some H)
    (hn : 0 < N) (hs : 0 ≤ start H N) :
    (N:ℝ)/16384 < slopeSize (PeriodicIVP.flow.value a (start H N)) := by
  have live := ((endpoint_iff a H).mp stop).2.1
    (show start H N ∈ Ico 0 H from ⟨hs,(window H hn).1.trans (window H hn).2.1⟩)
  by_contra! small
  have h := coast_of_slope _ hn small
  have more := (restart_domain a hs live.2 h.1).mp h.2
  have impossible := more H stop
  unfold start at impossible
  linarith

theorem low_visit (hb : 0 ≤ b) (bt : b ≤ t)
    (live : t ∈ (flowPrefix a).attained) (wide : 1/4 ≤ (N:ℝ) * (t-b))
    (δ : ℝ) (hδ : 0 < δ)
    (cheap : 2*(t-b) + energy (PeriodicIVP.flow.value a b) -
      energy (PeriodicIVP.flow.value a t) < δ/2) :
    ∃ s ∈ Icc b t, slopeSize (PeriodicIVP.flow.value a s) < (N:ℝ)*δ := by
  by_contra! all
  have c := ((sobolev_path _ a (by decide : 1 ≤ 3) live.1 live.2).pow 2).mono
    (Icc_subset_Icc_left hb)
  have lower := intervalIntegral.integral_mono_on (μ := volume) bt intervalIntegrable_const
    (c.intervalIntegrable_of_Icc bt) all
  rw [intervalIntegral.integral_const,smul_eq_mul] at lower
  simp only [Pi.pow_apply] at lower
  have bal := FlowEnergy.balance a hb bt live.2
  unfold energy at cheap
  linarith only [lower,bal,mul_le_mul_of_nonneg_right wide hδ.le,cheap,bt]

/-- Stop the observation at the first crossing after the low visit.
This keeps the squared slope at the witness below the test level. -/
theorem late_rise_below (stop : PeriodicIVP.flow.limit a = some H)
    (M : ℝ) (hM : 0 < M) :
    ∀ᶠ N : ℕ in atTop, ∃ s ∈ Ico (opening H N) (start H N),
      s ∈ (flowPrefix a).attained ∧
        let u := PeriodicIVP.flow.value a s
        slopeSize u < (N:ℝ)/16384 ∧
        M * N * (1 + slopeSize u) < production u - loss u := by
  obtain ⟨hp,past,_⟩ := (endpoint_iff a H).mp stop
  filter_upwards [eventually_ge_atTop 4, opening_late hp,
    little_left past hp (show (0:ℝ) < 1/65536 by norm_num),
    little_left past hp (show (0:ℝ) < 1/32768/M by positivity)] with n hn h0 p q
  obtain ⟨lt,last,wide⟩ := span H hn
  have live := past (show start H n ∈ Ico 0 H from ⟨h0.trans lt.le,last⟩)
  have big := last_large stop (by omega : 0 < n) live.1
  obtain ⟨b,hb,small⟩ := low_visit h0 lt.le live wide (1/32768) (by norm_num)
    (by linarith only [p _ ⟨le_rfl,lt.trans last⟩ _ ⟨lt.le,last⟩])
  let Y := fun t => slopeSize (PeriodicIVP.flow.value a t)
  have c : ContinuousOn Y (Icc b (start H n)) :=
    ((sobolev_path _ a (by decide : 1 ≤ 3) live.1 live.2).pow 2).mono
      (Icc_subset_Icc_left (h0.trans hb.1))
  have closed := c.upperSemicontinuousOn.isCompact_inter_preimage_Ici
    isCompact_Icc ((n:ℝ)/16384)
  obtain ⟨t,first⟩ := closed.exists_isLeast ⟨_,right_mem_Icc.mpr hb.2,big.le⟩
  obtain ⟨⟨bt,lastT⟩,high⟩ := first.1
  change (n:ℝ)/16384 ≤ Y t at high
  have cheap := (lt_div_iff₀ hM).mp (q b ⟨hb.1,hb.2.trans_lt last⟩ t ⟨bt,lastT.trans_lt last⟩)
  have save := mul_le_mul_of_nonneg_left cheap.le (Nat.cast_nonneg (α := ℝ) n)
  have ltLive := past (show t ∈ Ico 0 H from
    ⟨(h0.trans hb.1).trans bt,lastT.trans_lt last⟩)
  unfold Y at high
  obtain ⟨s,hs,rise⟩ := rate_witness (h0.trans hb.1) bt ltLive (M*n)
    (by linarith only [high,small,save])
  have st := hs.2.trans_le lastT
  refine ⟨s,⟨hb.1.trans hs.1,st⟩,past ⟨h0.trans (hb.1.trans hs.1),st.trans last⟩,?_,rise⟩
  exact lt_of_not_ge fun h => hs.2.not_ge (first.2 ⟨⟨hs.1,st.le⟩,h⟩)

/-- A deterministic schedule. The multiplier in the rate test can be
any fixed multiple of N, on every sufficiently late interval. -/
theorem late_rise (stop : PeriodicIVP.flow.limit a = some H)
    (M : ℝ) (hM : 0 < M) :
    ∀ᶠ N : ℕ in atTop, ∃ s ∈ Ico (opening H N) (start H N),
      s ∈ (flowPrefix a).attained ∧
        let u := PeriodicIVP.flow.value a s
        M * N * (1 + slopeSize u) < production u - loss u := by
  filter_upwards [late_rise_below stop M hM] with _ h
  obtain ⟨s,hs,live,_,rise⟩ := h
  exact ⟨s,hs,live,rise⟩

end
end APulso.Brocot
