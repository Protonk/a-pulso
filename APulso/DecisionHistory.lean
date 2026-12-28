import APulso.ContactCount
import APulso.ContactTrace
import APulso.ContactBound

/-! Two ways to exclude permanent silence. One central reading with a
certified margin suffices. For the five-row reference, any interval of
agreement in just the real component of the recipient also suffices. -/

namespace APulso.Interference.Cosine
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open Toromi.Lifetime APulso.Brocot APulso.Slice Set Filter Topology
noncomputable section

namespace ComplexCoast

theorem real_row {c : ℤ → ℂ} {B : ℝ} (cap : ∀ j, ‖c j‖ ≤ B) (j : ℤ) :
    AnalyticOnNhd ℝ (fun t => (path c j t).re) (Ioi 0) := by
  have h : AnalyticOnNhd ℂ (row c j) (Complex.ofReal '' Ioi 0) := by
    apply ((holo cap j).differentiableOn.analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re)).mono
    rintro _ ⟨t,ht,rfl⟩
    exact ht
  exact h.re_ofReal

end ComplexCoast

open ComplexCoast

variable {u : State} {B δ t : ℝ}

theorem InWind.from_reading (h : InWind u 0) (cap : ∀ j, ‖initial u j‖ ≤ B)
    (live : t ∈ (flowPrefix u).attained)
    (seen : δ ≤ ‖Contact.scaled (trace u) 0 t‖^2 - 4*(ceiling B)^2 * Real.exp (-t)) :
    initial u ∈ family B δ := by
  rw [Contact.scaled_eq,h.trace_path live,← Contact.scaled_eq] at seen
  exact ⟨cap,one_reading cap live.1 seen⟩

/-- Equality on an arbitrary open interval of positive attained dates.
The interval can be different for each launch. -/
def Reference (u : State) :=
  ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ ∀ t ∈ Ioo a b, t ∈ (flowPrefix u).attained ∧
    (trace u 0 t).re = ((Profile.core 1).z 0 t).re

private theorem real_record (h : InWind u 0) (film : Reference u) :
    ∀ t : ℝ, 0 ≤ t → (path (initial u) 0 t).re = ((Profile.core 1).z 0 t).re := by
  let p := Profile.core 1
  obtain ⟨a,b,nonneg,lt,first⟩ := film
  obtain ⟨s,sa,sb⟩ := exists_between lt
  have agree : EqOn (fun t => (path (initial u) 0 t).re)
      (fun t => (path (initial p.state) 0 t).re) (Ioi 0) := by
    apply (real_row (initial_bound u) 0).eqOn_of_preconnected_of_eventuallyEq
      (real_row (initial_bound p.state) 0) isPreconnected_Ioi
      (show s ∈ Ioi 0 from nonneg.trans_lt sa)
    filter_upwards [Ioo_mem_nhds sa sb] with x hx
    obtain ⟨live,eq⟩ := first x hx
    rw [← h.trace_path live,← p.gap.trace_path (p.live live.1)]
    exact eq
  intro t ht
  have pos : 0 < t+1 := by positivity
  have c (v : State) : ContinuousOn (fun s => (path (initial v) 0 s).re) (Icc 0 (t+1)) :=
    Complex.continuous_re.comp_continuousOn
      ((chain (initial_bound v) _ pos.le).cont 0)
  have closed := (agree.mono (show Ioo 0 (t+1) ⊆ Ioi 0 from Ioo_subset_Ioi_self)).of_subset_closure
    (c u) (c p.state) Ioo_subset_Icc_self (by rw [closure_Ioo pos.ne])
  have e := closed (show t ∈ Icc 0 (t+1) from ⟨ht,(lt_add_one _).le⟩)
  exact e.trans (congrArg Complex.re (p.gap.trace_path (p.live ht) 0).symm)

theorem InWind.from_reference (h : InWind u 0) (stock : Stock (initial u) B)
    (film : Reference u) : initial u ∈ family B (9/16) := by
  refine ⟨stock.single,fun s hs => ?_⟩
  have low : 3/4 ≤ (Contact.scaled (path (initial u)) 0 s).re := by
    have r := Contact.Core.lower hs
    rw [Contact.scaled_eq,Complex.re_ofReal_mul] at r ⊢
    rwa [real_record h film _ hs]
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply (show (9:ℝ)/16 = (3/4:ℝ)^2 by norm_num).trans_le
  exact pow_le_pow_left₀ (by norm_num)
    (low.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))) _

/-- On the actual coast, a uniform finite test through the deadline,
strict hindrance afterwards and a bound on all distinct zero dates.
Each conclusion is restricted to attained dates. -/
theorem history (B : ℝ) (pos : 0 < δ) :
    ∃ N L : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ u : State, InWind u 0 → initial u ∈ family B δ →
      let D := fun t => effect (PeriodicIVP.flow.value u t) (V (-1))
        (PeriodicIVP.flow.value u t).val (V 0)
      (∀ a ∈ (flowPrefix u).attained, a ≤ deadline B δ →
        ∃ n ≤ N, ε ≤ |Contact.order (trace u) n a|) ∧
      (∀ t ∈ (flowPrefix u).attained, deadline B δ < t → D t < 0) ∧
      (∀ S : Finset ℝ, (∀ t ∈ S, t ∈ (flowPrefix u).attained ∧ D t = 0) → S.card ≤ L) := by
  obtain ⟨⟨N,ε,e,hit⟩,L,count⟩ := decisions B pos
  refine ⟨N,L,ε,e,fun v h mem => ⟨?_,?_,?_⟩⟩
  · intro a live ha
    obtain ⟨n,hn,big⟩ := hit _ mem _ ⟨live.1,ha⟩
    exact ⟨n,hn,by rwa [h.order_path live]⟩
  · intro s live late
    exact (h.effect_path live).trans_lt (after_deadline mem.1 pos mem.2 late)
  intro S roots
  apply count _ mem
  intro s hs
  obtain ⟨live,zero⟩ := roots s hs
  exact ⟨live.1,(h.effect_path live).symm.trans zero⟩

end
end APulso.Interference.Cosine
