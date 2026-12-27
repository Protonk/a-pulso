import APulso.BrocotWork

/-! One sample in each disjoint window. Choose the fractional position
once. Independence between visits plays no part. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set Filter Topology MeasureTheory
noncomputable section

def phaseTime (H : ℝ) (N : ℕ) (r : ℝ) := H - r / (N:ℝ)^2

def sample (a : State) (H r : ℝ) (j : ℕ) :=
  reading (2^j) (PeriodicIVP.flow.value a (phaseTime H (2^j) r))

variable {a : State} {H r : ℝ} {N : ℕ}

theorem phase_mem (H : ℝ) (N : ℕ) (hr : r ∈ Icc (1/2 : ℝ) 1) :
    phaseTime H N r ∈ Icc (start H N) (finish H N) := by
  refine ⟨sub_le_sub_left (div_le_div_of_nonneg_right hr.2 (sq_nonneg _)) _,?_⟩
  unfold phaseTime finish
  rw [← div_div]
  exact sub_le_sub_left (div_le_div_of_nonneg_right hr.1 (sq_nonneg _)) _

private theorem powers : Tendsto (fun j : ℕ => (2:ℕ)^j) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide)

/-- Every phase works for an attained H. -/
theorem sample_zero (hH : 0 < H) (live : H ∈ (flowPrefix a).attained)
    (hr : r ∈ Icc (1/2 : ℝ) 1) : Tendsto (sample a H r) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image
    ((sobolev_path _ a (by decide : 1 ≤ 3) live.1 live.2).pow 2)
  have lim : Tendsto (fun N : ℕ => 16384*C/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (lim.comp powers)
  · exact Eventually.of_forall fun _ => le_min zero_le_one
      (div_nonneg (mul_nonneg (by norm_num) (Q_nonneg _ _)) (by positivity))
  filter_upwards [powers.eventually (starts_late hH)] with j hj
  have p := phase_mem H (2^j) hr
  have t : phaseTime H (2^j) r ∈ Icc 0 H :=
    ⟨hj.trans p.1,p.2.trans (window H (by positivity : 0 < (2:ℕ)^j)).2.1.le⟩
  have k : sizeAt 1 (PeriodicIVP.flow.value a _).val ^ 2 ≤ C := hC (mem_image_of_mem _ t)
  exact (min_le_right ..).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((Q_le _ _).trans k) (by norm_num)) (by positivity))

private theorem ae_sum {μ : Measure ℝ} (f : ℕ → ℝ → ℝ)
    (hi : ∀ j, Integrable (f j) μ) {C : ℝ}
    (cost : ∀ m, (∑ j ∈ Finset.range m, ∫ x, ‖f j x‖ ∂μ) ≤ C) :
    ∀ᵐ x ∂μ, Summable (fun j => ‖f j x‖) := by
  have meas (j) := (hi j).aestronglyMeasurable.enorm
  have nn (j) : 0 ≤ ∫ x, ‖f j x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  have sum := summable_of_sum_range_le nn cost
  have bound : (∫⁻ x, ∑' j, ‖f j x‖ₑ ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum meas]
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hi _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg nn sum]
    exact ENNReal.ofReal_ne_top
  exact (ae_lt_top' (AEMeasurable.tsum meas) bound).mono fun _ h =>
    tsum_enorm_ne_top_iff_summable_norm.mp h.ne

def scaledSlope (a : State) (H r : ℝ) (N : ℕ) :=
  sizeAt 1 (PeriodicIVP.flow.value a (phaseTime H N r)).val ^ 2 / (N:ℝ)^2

private theorem clock_cost (hn : 0 < N) (hs : 0 ≤ start H N)
    (live : finish H N ∈ (flowPrefix a).attained) :
    IntegrableOn (fun r => scaledSlope a H r N) (Ioc (1/2 : ℝ) 1) ∧
    (∫ r in Ioc (1/2 : ℝ) 1, ‖scaledSlope a H r N‖) =
      (energy (PeriodicIVP.flow.value a (start H N)) -
        energy (PeriodicIVP.flow.value a (finish H N))) / 2 := by
  let Y := fun s => sizeAt 1 (PeriodicIVP.flow.value a s).val ^ 2
  have c : ContinuousOn (fun r => Y (phaseTime H N r)) (Icc (1/2:ℝ) 1) := by
    apply ((sobolev_path PeriodicIVP.flow a (by decide : 1 ≤ 3) live.1 live.2).pow 2).comp
      (show Continuous (phaseTime H N) by unfold phaseTime; fun_prop).continuousOn
    intro r hr
    have p := phase_mem H N hr
    exact ⟨hs.trans p.1,p.2⟩
  refine ⟨((c.div_const _).integrableOn_Icc).mono_set Ioc_subset_Icc_self,?_⟩
  have np : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have eq (r : ℝ) : ‖scaledSlope a H r N‖ = Y (phaseTime H N r) / (N:ℝ)^2 :=
    Real.norm_of_nonneg (by unfold scaledSlope; positivity)
  simp_rw [eq]
  rw [← intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 1),
    intervalIntegral.integral_div]
  unfold phaseTime
  rw [intervalIntegral.integral_comp_div (fun x => Y (H-x))
    (by positivity : (N:ℝ)^2 ≠ 0),smul_eq_mul,intervalIntegral.integral_comp_sub_left,
    div_div,mul_div_cancel_left₀ _ (by positivity : (N:ℝ)^2 ≠ 0)]
  have b := FlowEnergy.balance a hs (window H hn).1.le live.2
  unfold start finish at b ⊢
  unfold Y energy
  linarith only [b]

private theorem disjoint_step (H : ℝ) (j : ℕ) :
    finish H (2^j) ≤ start H (2^(j+1)) := by
  unfold start finish
  apply sub_le_sub_left
  push_cast
  rw [pow_succ (2:ℝ) j,mul_pow]
  apply one_div_le_one_div_of_le (by positivity)
  linarith only [sq_nonneg ((2:ℝ)^j)]

/-- The disjoint observation intervals charge each energy drop at most
once. The factor 1/N² in the observed slope is the change of clock. -/
theorem slope_sum (hp : 0 < H) (past : Ico 0 H ⊆ (flowPrefix a).attained) :
    ∀ᵐ r ∂volume.restrict (Ioc (1/2 : ℝ) 1),
      Summable (fun j : ℕ => ‖scaledSlope a H r (2^j)‖) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (powers.eventually (starts_late hp))
  let n (j : ℕ) := (2:ℕ)^(j+J)
  have hs (j) : 0 ≤ start H (n j) := hJ (j+J) (Nat.le_add_left ..)
  have hn (j) : 0 < n j := by unfold n; positivity
  have live (j) : finish H (n j) ∈ (flowPrefix a).attained :=
    past ⟨(hs j).trans (window H (hn j)).1.le,(window H (hn j)).2.1⟩
  let E (j) := energy (PeriodicIVP.flow.value a (start H (n j)))
  have fall (j) : E (j+1) ≤ energy (PeriodicIVP.flow.value a (finish H (n j))) := by
    have sep : finish H (n j) ≤ start H (n (j+1)) := by
      simpa only [n,show j+1+J = j+J+1 by omega] using disjoint_step H (j+J)
    obtain ⟨lt,ht,_⟩ := window H (hn (j+1))
    have l := past (show start H (n (j+1)) ∈ Ico 0 H from ⟨hs _,lt.trans ht⟩)
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (FlowEnergy.nonincrease_from a (live j).1 sep l.2) 2
  let f (j : ℕ) (r : ℝ) := scaledSlope a H r (n j)
  have sum : ∀ᵐ r ∂volume.restrict (Ioc (1/2 : ℝ) 1), Summable (fun j => ‖f j r‖) := by
    apply ae_sum f (fun j => (clock_cost (hn j) (hs j) (live j)).1) (C := E 0 / 2)
    intro m
    apply le_trans (b := ∑ j ∈ Finset.range m, (E j - E (j+1)) / 2)
    · apply Finset.sum_le_sum
      intro j _
      have cost : (∫ r in Ioc (1/2 : ℝ) 1, ‖f j r‖) = (E j -
          energy (PeriodicIVP.flow.value a (finish H (n j)))) / 2 :=
        (clock_cost (hn j) (hs j) (live j)).2
      rw [cost]
      linarith only [fall j]
    · rw [← Finset.sum_div,Finset.sum_range_sub']
      exact div_le_div_of_nonneg_right (sub_le_self _ (energy_nn _)) (by norm_num)
  exact sum.mono fun _ h => (summable_nat_add_iff J).mp h

/-- At failure, the capped samples actually equal one from some visit on. -/
theorem saturates (stop : PeriodicIVP.flow.limit a = some H) :
    ∀ᵐ r ∂volume.restrict (Ioc (1/2 : ℝ) 1), ∀ᶠ j in atTop, sample a H r j = 1 := by
  obtain ⟨hp,past,_⟩ := (endpoint_iff a H).mp stop
  filter_upwards [ae_restrict_mem measurableSet_Ioc,slope_sum hp past] with r hr paid
  filter_upwards [powers.eventually (starts_late hp),
    paid.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4096))] with j hs hy
  have hn : 0 < (2:ℕ)^j := by positivity
  have np := Nat.cast_pos (α := ℝ) |>.mpr hn
  have ht := phase_mem H (2^j) (Ioc_subset_Icc_self hr)
  have live := past (show phaseTime H (2^j) r ∈ Ico 0 H from
    ⟨hs.trans ht.1,ht.2.trans_lt (window H hn).2.1⟩)
  have y := (le_abs_self _).trans (show |scaledSlope a H r (2^j)| ≤ 1/4096 from hy.le)
  rw [scaledSlope,div_le_iff₀ (by positivity)] at y
  have q := large_of_miss hn ht.1 live (fun l => lt_irrefl _ (l.2 _ stop)) hp.le
    (by rw [Nat.cast_pow]; linarith only [y])
  exact min_eq_left ((le_div_iff₀ np).mpr (by linarith only [q]))

/-- For each fixed datum, one full-measure set of phases works for
every candidate horizon. There is at most one missed horizon with a
completely attained strict past. -/
theorem one_clock (a : State) :
    ∀ᵐ r ∂volume.restrict (Ioc (1/2 : ℝ) 1), ∀ H : ℝ, 0 < H →
      Ico 0 H ⊆ (flowPrefix a).attained →
      (H ∈ (flowPrefix a).attained ∧ Tendsto (sample a H r) atTop (𝓝 0)) ∨
      (PeriodicIVP.flow.limit a = some H ∧ (∀ᶠ j in atTop, sample a H r j = 1)) := by
  have fails : ∀ᵐ r ∂volume.restrict (Ioc (1/2 : ℝ) 1), ∀ T : ℝ,
      PeriodicIVP.flow.limit a = some T → ∀ᶠ j in atTop, sample a T r j = 1 := by
    cases eq : PeriodicIVP.flow.limit a with
    | none => exact Eventually.of_forall fun _ _ h => (by contradiction)
    | some T => exact (saturates eq).mono fun r h t e => (Option.some.inj e) ▸ h
  filter_upwards [ae_restrict_mem measurableSet_Ioc, fails] with r hr fail H hp past
  by_cases live : H ∈ (flowPrefix a).attained
  · exact Or.inl ⟨live,sample_zero hp live (Ioc_subset_Icc_self hr)⟩
  have eq := (endpoint_iff a H).mpr ⟨hp,past,score_one hp past live⟩
  exact Or.inr ⟨eq,fail H eq⟩

/-- Compare visits j and 2j on the very same clock. Both dates approach
the putative endpoint. The net increase on the descendants of every
fixed depth must eventually exceed c·4^j for every c below 1/16384. -/
theorem shrinking_work (stop : PeriodicIVP.flow.limit a = some H) :
    ∀ᵐ r ∂volume.restrict (Ioc (1/2 : ℝ) 1), ∀ d : ℕ, ∀ c : ℝ, c < 1/16384 →
      ∀ᶠ j : ℕ in atTop,
        let N := (2:ℕ)^j
        let b := phaseTime H N r
        let t := phaseTime H (N^2) r
        0 ≤ b ∧ b ≤ t ∧ t < H ∧ d ≤ 2*(N^2)^2 ∧
          c * (N:ℝ)^2 < work a d (2*(N^2)^2) b t := by
  obtain ⟨hp,past,_⟩ := (endpoint_iff a H).mp stop
  filter_upwards [ae_restrict_mem measurableSet_Ioc,slope_sum hp past,saturates stop]
    with r hr paid sat d c hc
  obtain ⟨C,cap⟩ := Q_uniform d a
  let ε := (1/16384 - c)/2
  have ep : 0 < ε := half_pos (sub_pos.mpr hc)
  have cm : Tendsto (fun j : ℕ => C / (((2:ℕ)^j:ℕ):ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (n := 2) (by decide)).comp
      (tendsto_natCast_atTop_atTop.comp powers))
  have dbl : Tendsto (fun j : ℕ => j*2) atTop atTop :=
    tendsto_atTop_mono (fun j => show j ≤ j*2 by omega) tendsto_id
  filter_upwards [powers.eventually (starts_late hp),powers.eventually (eventually_ge_atTop d),
    paid.tendsto_atTop_zero.eventually (gt_mem_nhds ep),cm.eventually (gt_mem_nhds ep),
    dbl.eventually sat] with j hs hd hy small hit
  intro N b t
  have hn : 0 < N := by unfold N; positivity
  have np : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hnb : N ≤ N^2 := by simpa using Nat.pow_le_pow_right hn (by decide : 1 ≤ 2)
  have dn : d ≤ 2*(N^2)^2 :=
    (show d ≤ N from hd).trans (hnb.trans ((show N^2 ≤ (N^2)^2 by
      simpa using Nat.pow_le_pow_right (pow_pos hn 2) (by decide : 1 ≤ 2)).trans (by omega)))
  have hb : 0 ≤ b := hs.trans (phase_mem H N (Ioc_subset_Icc_self hr)).1
  have bt : b ≤ t := sub_le_sub_left (div_le_div_of_nonneg_left
    (by linarith [hr.1] : 0 ≤ r) (by positivity)
    (pow_le_pow_left₀ np.le (Nat.cast_le.mpr hnb) 2)) _
  have ht : t < H := (phase_mem H (N^2) (Ioc_subset_Icc_self hr)).2.trans_lt
    (window H (pow_pos hn 2)).2.1
  have live : t ∈ (flowPrefix a).attained := past ⟨hb.trans bt,ht⟩
  refine ⟨hb,bt,ht,dn,?_⟩
  rw [work_eq dn hb bt live]
  have opening : sizeAt 1 (PeriodicIVP.flow.value a b).val ^ 2 / (N:ℝ)^2 < ε :=
    lt_of_le_of_lt (le_abs_self _) hy
  have opening' := (div_lt_iff₀ (sq_pos_of_pos np)).mp opening
  have small' := (div_lt_iff₀ (sq_pos_of_pos np)).mp small
  change C < ε * (N:ℝ)^2 at small'
  unfold sample at hit
  rw [pow_mul] at hit
  have high : 1 ≤ 16384 * Q (2*(N^2)^2) (PeriodicIVP.flow.value a t) / ((N^2:ℕ):ℝ) :=
    hit.ge.trans (min_le_right ..)
  rw [Nat.cast_pow, le_div_iff₀ (sq_pos_of_pos np)] at high
  unfold ε at opening' small'
  linarith only [high,opening',small',cap t live.1 live.2,
    Q_le (2*(N^2)^2) (PeriodicIVP.flow.value a b),Q_nonneg d (PeriodicIVP.flow.value a b)]

end
end APulso.Brocot
