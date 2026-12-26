import APulso.MixedProfile
import APulso.ReceivingRows
import APulso.RowSilence

/-! The direct response and the measured signal can both return exactly
to zero. A receiving row separates the fresh readings at that same time. -/

namespace APulso.Nine
open Toromi Toromi.Sobolev Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Set Filter DrivenRows
open scoped Topology
noncomputable section

/-- The signal occurs in the open interval. Both of its complex rows
vanish at the horizon, where another row still detects the excursion. -/
structure SignalReturn (s H : ℝ) (v : ℝ → State) : Prop where
  start : test (v s) = 0
  heard : ∃ t ∈ Ioo s H, test (v t) ≠ 0
  quiet : test (v H) = 0
  driven : row (v H) 1 = 0 ∧ row (v H) (-1) = 0
  survives : (row (v H) 0).re ≠ 0 ∨ (row (v H) 2).re ≠ 0

variable {ε s H p q : ℝ}

theorem SignalReturn.distinct {v : ℝ → State} (h : SignalReturn s H v) (ε : ℝ) :
    v H ≠ carrier ε s H := by
  intro eq
  simpa only [eq,row_carrier,Complex.zero_re,ne_eq,not_true_eq_false,or_self] using h.survives

theorem signalReturn_of_rows {a : ℝ → ℝ} {v : ℝ → State}
    (hz : RowSystem (change v a ε) a ε s H) (hH : a H = 0)
    (ne : ε ≠ 0) (st : s ≤ H) (small : |ε| * (H-s) < 1) (quiet : test (v H) = 0)
    (live : (row (v H) 0).re ≠ 0 ∨ (row (v H) 2).re ≠ 0) : SignalReturn s H v := by
  have nz : (ε:ℂ) ≠ 0 := by exact_mod_cast ne
  have init (i : ℤ) : row (v s) i = row (ux a s) i := by
    have hi := hz.init i
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hi).resolve_right nz)
  have start : test (v s) = 0 := by simpa only [test,init] using test_x a s
  refine ⟨start,?_,quiet,driven_zero hz ne st small quiet,live⟩
  by_contra! all
  have silence (t : ℝ) (ht : t ∈ Icc s H) : test (v t) = 0 := by
    rcases ht.1.eq_or_lt with rfl|hs
    · exact start
    rcases ht.2.eq_or_lt with rfl|hh
    · exact quiet
    exact all _ ⟨hs,hh⟩
  have zero (i : ℤ) : row (v H) i = 0 := by
    have h := quiet_zero hz ne st small silence i
    rwa [change,row_rest hH,sub_zero,div_eq_zero_iff,or_iff_left nz] at h
  simp [zero] at live

/-- Intersect the kernel of a single scalar measurement with a prescribed
coefficient sphere. This covers the case when both readings already vanish. -/
theorem cancel_one (x y : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ p q : ℝ, |p| + |q| = δ ∧ p*x + q*y = 0 := by
  by_cases h : |x| + |y| = 0
  · have zero : x = 0 := abs_eq_zero.mp (by linarith [abs_nonneg x, abs_nonneg y])
    exact ⟨δ,0,by simp [hd.le],by simp [zero]⟩
  let c := δ / (|x| + |y|)
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨c*y,-(c*x),?_,by ring⟩
  rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg hc,add_comm,← mul_add]
  exact div_mul_cancel₀ _ h

private theorem independent {u v w : State}
    (x₀ : (row u 0).re < 0) (y₀ : (row v 0).re < 0)
    (x₂ : 0 < (row u 2).re) (y₂ : (row v 2).re < 0)
    (mixing : ∀ i, row w i = p • row u i + q • row v i) (live : p ≠ 0 ∨ q ≠ 0) :
    (row w 0).re ≠ 0 ∨ (row w 2).re ≠ 0 := by
  have det := sub_pos.mpr ((mul_neg_of_pos_of_neg x₂ y₀).trans (mul_pos_of_neg_of_neg x₀ y₂))
  by_contra! h
  simp [mixing,Complex.real_smul] at h
  have hp : p * ((row u 0).re * (row v 2).re - (row u 2).re * (row v 0).re) = 0 := by
    linear_combination (row v 2).re * h.1 - (row v 0).re * h.2
  have hq : q * ((row u 0).re * (row v 2).re - (row u 2).re * (row v 0).re) = 0 := by
    linear_combination (row u 0).re * h.2 - (row u 2).re * h.1
  exact live.elim (fun e => e ((mul_eq_zero.mp hp).resolve_right det.ne'))
    (fun e => e ((mul_eq_zero.mp hq).resolve_right det.ne'))

/-- After ε is prescribed choose one linear combination of the two
profiles. Every replay of that combination has an exact signal return.
The total coefficient size can be fixed independently of ε. -/
theorem tune_return {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ ε in 𝓝[≠] (0:ℝ), ∃ p q : ℝ, |p| + |q| = δ ∧
      ∀ v : ℝ → State,
        RowSystem (change v (mixedPulse p q) ε) (mixedPulse p q) ε (1/2) 1 →
        SignalReturn (1/2) 1 v := by
  filter_upwards [independent_rows,small_feedback (1/2) 1] with ε basis he
  obtain ⟨x,y,hx,hy,x₀,y₀,x₂,y₂⟩ := basis
  obtain ⟨p,q,size,cancel⟩ := cancel_one (test (x 1)) (test (y 1)) hd
  have nonzero : p ≠ 0 ∨ q ≠ 0 := by
    by_contra! h
    simp [h.1,h.2,hd.ne] at size
  refine ⟨p,q,size,?_⟩
  intro v hv
  have st : (1/2:ℝ) ≤ 1 := by norm_num
  have mixing := combine_rows (p := p) (q := q) hx hy hv
    (returnPulse_end _).1 (returnPulse'_end _).1 he.1 st he.2
  exact signalReturn_of_rows hv (mixedPulse_end p q).1 he.1 st he.2
    ((combine_test mixing).trans cancel) (independent x₀ y₀ x₂ y₂ mixing nonzero)

/-- What survives when the two measured responses vanish at the same
horizon. The record contains the entire original prefix, the signed
suffix impulse, terminal state and force, and three scalar profiles. -/
structure Simultaneous (p q ε : ℝ) : Prop where
  budget : 3 * ((∫ t in (0:ℝ)..1, |(mixedPulse' p q + mixedPulse p q) t|) + |ε|) < 1
  impulse : (∫ t in (1/2:ℝ)..1, (mixedPulse' p q + mixedPulse p q) t) = 0
  matched : record (ux (mixedPulse p q)) (ux (mixedPulse' p q + mixedPulse p q)) =
    record (uy (mixedPulse p q)) (uy (mixedPulse' p q + mixedPulse p q))
  direct_present : ∃ t ∈ Ioo (1/2:ℝ) 1, response 2 (1/2) t (input (mixedPulse p q) (1/2)) ≠ 0
  direct_zero : response 2 (1/2) 1 (input (mixedPulse p q) (1/2)) = 0
  comparison : Separation (mixedPulse p q) (mixedPulse' p q + mixedPulse p q) (1/2) 1 ε
    (SignalReturn (1/2) 1)

/-- Fix the coefficient size first. For every sufficiently small nonzero
kick of either sign, a profile of this size cancels the direct heat
response AND the actual driven rows while the fresh G readings differ. -/
theorem simultaneous_return :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ ε in 𝓝[≠] (0:ℝ), ∃ p q : ℝ, |p| + |q| = δ ∧ Simultaneous p q ε := by
  obtain ⟨δ,hd,hcost⟩ := mixedPulse_budget
  have small : ∀ᶠ ε in 𝓝[≠] (0:ℝ), |ε| < δ :=
    (continuous_abs.continuousWithinAt (x := (0:ℝ))).tendsto.eventually_lt_const (by simpa)
  refine ⟨δ,hd,?_⟩
  filter_upwards [tune_return hd,small,small_feedback (1/2) 1] with ε tuned he lim
  obtain ⟨p,q,size,detect⟩ := tuned
  have live : p ≠ 0 ∨ q ≠ 0 := by
    by_contra! h
    simp [h.1,h.2,hd.ne] at size
  have budget := hcost p q ε (by linarith [abs_nonneg q]) (by linarith [abs_nonneg p]) he.le
  refine ⟨p,q,size,budget,mixedPulse_impulse p q,mixedPulse_record p q,
    mixedPulse_present live,mixedPulse_cancel p q,?_⟩
  have da := mixedPulse_deriv p q
  have ca' := mixedPulse_cont p q
  have h0 := (mixedPulse_prefix p q (by norm_num : (0:ℝ) ≤ 1/2)).1
  have h1 := (mixedPulse_end p q).1
  have price := discount_of_budget da ca' h0 h1
    (show (1/2:ℝ) ∈ Icc 0 1 by constructor <;> norm_num) budget
  apply rotate_of_witness da ca' h0 h1 (by norm_num) (by norm_num) price
  intro v hv jump
  have proof := detect v (change_system (x_arc _ _ da (1/2) 1) hv jump lim.1)
  exact ⟨proof,proof.distinct ε⟩

end
end APulso.Nine
