import APulso.SecondRate
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Polynomial.Basic

/-! A fixed reading at late times. The scalar expansion and the bounded
complex continuation are explicit hypotheses. They play different roles
when every coefficient of the expansion vanishes. -/

namespace APulso
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section

namespace LateSign

/-- A change of time into the tail on which the reading has a bounded
holomorphic continuation to the right half-plane. -/
def HalfPlaneTail (S : ℝ → ℝ) : Prop :=
  ∃ (τ : ℝ → ℝ) (f : ℂ → ℂ),
    (∀ t : ℝ, 0 ≤ t → t ≤ τ t) ∧
    (∀ᶠ t : ℝ in atTop, ∃ u : ℝ, 0 ≤ u ∧ τ u = t) ∧
    DiffContOnCl ℂ f {z | 0 < z.re} ∧
    (∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ C) ∧
    ∀ t : ℝ, 0 ≤ t → f t = (S (τ t) : ℂ)

/-- Each finite truncation has its own error estimate. No infinite
series is required to converge. -/
def Expansion (S : ℝ → ℝ) : Prop :=
  ∃ P : ℕ → Polynomial ℝ, ∀ n : ℕ,
    Tendsto (fun t => exp t ^ n *
      (S t - ∑ k ∈ Finset.range (n + 1), (P k).eval t / exp t ^ k)) atTop (𝓝 0)

variable {S : ℝ → ℝ} {n d : ℕ} {c : ℝ}

/-- The first surviving polynomial has degree `d` and leading coefficient
`c`. The corresponding scale in the reading is `t^d exp(-nt)`. -/
def Leading (S : ℝ → ℝ) (n d : ℕ) (c : ℝ) : Prop :=
  c ≠ 0 ∧ Tendsto (fun t => exp t ^ n * S t / t ^ d) atTop (𝓝 c)

private theorem divide_power {g : ℝ → ℝ} (d : ℕ) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t => g t / t ^ d) atTop (𝓝 0) := by
  cases d with
  | zero => simpa using hg
  | succ d => exact hg.div_atTop (tendsto_pow_atTop (Nat.succ_ne_zero d))

/-- Extract a leading term at the first nonzero coefficient. If none
survives, the expansion alone yields only superexponential decay. -/
theorem Expansion.leading_or_flat (h : Expansion S) :
    (∃ n d c, Leading S n d c) ∨ SuperpolynomialDecay atTop exp S := by
  classical
  obtain ⟨P,approx⟩ := h
  by_cases hit : ∃ n, P n ≠ 0
  · left
    let n := Nat.find hit
    have nonzero : P n ≠ 0 := Nat.find_spec hit
    let d := (P n).natDegree
    refine ⟨n,d,(P n).leadingCoeff,Polynomial.leadingCoeff_ne_zero.mpr nonzero,?_⟩
    have main : Tendsto (fun t => (P n).eval t / t ^ d) atTop (𝓝 (P n).leadingCoeff) := by
      simpa using (P n).div_tendsto_atTop_leadingCoeff_div_of_degree_eq
        (Polynomial.X ^ d) (by rw [Polynomial.degree_X_pow,Polynomial.degree_eq_natDegree nonzero])
    have err : Tendsto (fun t => exp t ^ n * S t - (P n).eval t) atTop (𝓝 0) := by
      apply (approx n).congr
      intro t
      have before : ∑ k ∈ Finset.range n, (P k).eval t / exp t ^ k = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have e : P k = 0 := not_ne_iff.mp (Nat.find_min hit (Finset.mem_range.mp hk))
        simp [e]
      rw [Finset.sum_range_succ,before,zero_add,mul_sub,mul_div_cancel₀ _ (by positivity)]
    have lim := (divide_power d err).add main
    rw [zero_add] at lim
    exact lim.congr fun t => by rw [sub_div,sub_add_cancel]
  right
  push Not at hit
  intro n
  simpa [hit] using approx n

theorem Leading.direction (h : Leading S n d c) :
    (∀ᶠ t in atTop, 0 < S t) ∨ (∀ᶠ t in atTop, S t < 0) := by
  rcases lt_or_gt_of_ne h.1 with hc | hc
  · right
    filter_upwards [eventually_gt_atTop (0 : ℝ),h.2.eventually (gt_mem_nhds hc)] with t ht neg
    rw [div_lt_iff₀ (by positivity),zero_mul] at neg
    exact neg_of_mul_neg_right neg (by positivity)
  left
  filter_upwards [eventually_gt_atTop (0 : ℝ),h.2.eventually (lt_mem_nhds hc)] with t ht pos
  rw [div_pos_iff_of_pos_right (by positivity)] at pos
  exact pos_of_mul_pos_right pos (by positivity)

/-- A bounded holomorphic continuation on the entire right half-plane
rules out a nonzero tail below every exponential scale. -/
theorem HalfPlaneTail.zero_of_flat (h : HalfPlaneTail S)
    (flat : SuperpolynomialDecay atTop exp S) : ∀ᶠ t in atTop, S t = 0 := by
  obtain ⟨τ,f,delay,reach,holo,⟨C,bound⟩,trace⟩ := h
  have late : Tendsto τ atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono delay) tendsto_id
  have decay : SuperpolynomialDecay atTop exp (fun t : ℝ => ‖f t‖) := by
    intro n
    have lim := tendsto_zero_iff_norm_tendsto_zero.mp ((flat n).comp late)
    refine squeeze_zero' (Eventually.of_forall fun t => by positivity) ?_ lim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [trace t ht,Complex.norm_real,Function.comp_apply,norm_mul,
      Real.norm_of_nonneg (show 0 ≤ exp (τ t) ^ n by positivity)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr (delay t ht)) n) (norm_nonneg _)
  have zero : EqOn f 0 {z : ℂ | 0 ≤ z.re} := by
    refine PhragmenLindelof.eq_zero_on_right_half_plane_of_superexponential_decay
      holo ?_ decay ⟨C,fun x => bound _ (by simp)⟩
    refine ⟨0,by norm_num,0,isBigO_iff.mpr ⟨C,eventually_inf_principal.mpr ?_⟩⟩
    exact Eventually.of_forall fun z hz => by simpa using bound z (le_of_lt hz)
  filter_upwards [reach] with t ht
  obtain ⟨u,hu,rfl⟩ := ht
  apply Complex.ofReal_eq_zero.mp
  rw [← trace u hu]
  exact zero (show 0 ≤ (u : ℂ).re from hu)

/-- Eventual zeros already rule out arbitrarily late strict sign changes.
This version needs no analyticity near release. -/
theorem Expansion.trichotomy (h : Expansion S) (tail : HalfPlaneTail S) :
    (∀ᶠ t in atTop, 0 < S t) ∨ (∀ᶠ t in atTop, S t < 0) ∨ (∀ᶠ t in atTop, S t = 0) := by
  rcases h.leading_or_flat with ⟨n,d,c,lead⟩ | flat
  · exact or_assoc.mp (Or.inl lead.direction)
  exact Or.inr (Or.inr (tail.zero_of_flat flat))

/-- Analyticity at positive times lets a zero tail propagate back to
every positive time. -/
theorem Expansion.leading_or_zero (h : Expansion S) (tail : HalfPlaneTail S)
    (analytic : AnalyticOnNhd ℝ S (Ioi 0)) :
    (∃ n d c, Leading S n d c) ∨ EqOn S 0 (Ioi 0) := by
  rcases h.leading_or_flat with lead | flat
  · exact Or.inl lead
  right
  obtain ⟨T,hT⟩ := eventually_atTop.mp (tail.zero_of_flat flat)
  obtain ⟨s,pos,late⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (eventually_gt_atTop T)).exists
  apply analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi
    (show s ∈ Ioi 0 from pos)
  exact (lt_mem_nhds late).mono fun t ht => hT t ht.le

/-- For one reading, even the touches of zero are finite after any
positive delay. No bound uniform over different readings is given. -/
theorem Leading.finite_zeros (h : Leading S n d c) (analytic : AnalyticOnNhd ℝ S (Ioi 0))
    {a : ℝ} (ha : 0 < a) : {t | a ≤ t ∧ S t = 0}.Finite := by
  have nz : ∀ᶠ t in atTop, S t ≠ 0 := by
    rcases h.direction with pos | neg
    · exact pos.mono fun _ p => p.ne'
    exact neg.mono fun _ p => p.ne
  obtain ⟨T,hT⟩ := eventually_atTop.mp nz
  have discrete : ∀ᶠ t in codiscreteWithin (Ioi 0), S t ≠ 0 := by
    apply (analytic.eqOn_zero_or_eventually_ne_zero_of_preconnected
      isPreconnected_Ioi).resolve_left
    obtain ⟨s,pos,nonzero⟩ := ((eventually_gt_atTop (0 : ℝ)).and nz).exists
    exact fun zero => nonzero (zero pos)
  have sub : Icc a T ⊆ Ioi 0 := fun _ ht => ha.trans_le ht.1
  have onInterval : {t | S t ≠ 0} ∈ codiscreteWithin (Icc a T) :=
    codiscreteWithin_mono sub discrete
  apply (isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin onInterval).subset
  rintro t ⟨ht,zero⟩
  exact ⟨⟨ht,le_of_not_ge fun late => hT t late zero⟩,fun ne => ne zero⟩

end LateSign

namespace SlowMode
open Toromi.SuccessorProcedure LateSign

variable {x : State}

/-- A vanishing amplitude and the second-rate estimate exclude
all terms up to and including the second exponential scale. -/
theorem order_of_zero_amplitude (q : SlowMode) (live : Global x) (zero : q.amplitude x = 0)
    {n d : ℕ} {c : ℝ} (lead : Leading (q.signal x) n d c) : 3 ≤ n := by
  by_contra! h
  have vanish : Tendsto (fun t => exp t ^ n * q.signal x t) atTop (𝓝 0) := by
    interval_cases n
    · simpa using q.signal_limit live
    · simpa only [pow_one,zero] using! q.center_limit live
    exact q.second_rate live zero
  exact lead.1 (tendsto_nhds_unique lead.2 (LateSign.divide_power d vanish))

/-- On a global coast, one nonzero reading at any attained time,
including release, excludes the identically zero branch. The analytic
inputs are explicit, and the sign concerns this fixed coast. -/
theorem late_sign_of_zero_amplitude (q : SlowMode) (live : Global x)
    (zero : q.amplitude x = 0) (series : Expansion (q.signal x))
    (tail : HalfPlaneTail (q.signal x)) (analytic : AnalyticOnNhd ℝ (q.signal x) (Ioi 0))
    (active : ∃ t, 0 ≤ t ∧ q.signal x t ≠ 0) :
    (∃ n d c, 3 ≤ n ∧ Leading (q.signal x) n d c) ∧
    ((∀ᶠ t in atTop, 0 < q.signal x t) ∨ (∀ᶠ t in atTop, q.signal x t < 0)) ∧
    ∀ a, 0 < a → {t | a ≤ t ∧ q.signal x t = 0}.Finite := by
  rcases series.leading_or_zero tail analytic with ⟨n,d,c,lead⟩ | silent
  · exact ⟨⟨n,d,c,q.order_of_zero_amplitude live zero lead,lead⟩,lead.direction,
      fun _ ha => lead.finite_zeros analytic ha⟩
  obtain ⟨t,ht,ne⟩ := active
  have sub : Ioc 0 (t+1) ⊆ Ioi 0 := fun _ h => h.1
  have pos : 0 < t+1 := by positivity
  have all := (silent.mono sub).of_subset_closure (q.signal_cont (live _ pos.le))
    continuousOn_const Ioc_subset_Icc_self (by rw [closure_Ioc pos.ne])
  exact (ne (all ⟨ht,(lt_add_one t).le⟩)).elim

end SlowMode
end
end APulso
