import APulso.Intrinsic

/-! The external budget constructs an original path with reserve.
The reserve in turn certifies every intervention in the stated ball. -/

namespace APulso
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure Set
noncomputable section
variable {g u : ℝ → State} {H m r τ : ℝ}

/-- The initial state and continuous force suffice. Every actual
prefix retains the same reserve, which allows the path to continue. -/
theorem forced_of_budget (g : ℝ → State) (hH : 0 ≤ H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (a : State) (hm : 0 < m) (hr : 0 ≤ r)
    (budget : 3 * ((∫ x in (0:ℝ)..H, minusOne (g x).val) + r) ≤ observable a - m) :
    ∃ u : ℝ → State, u 0 = a ∧ Arc u (fun x => (g x).val) 0 H ∧
      m + 3*r ≤ arcWeight u 0 H * observable (u H) := by
  have cont := (path_masses (Primitive.continuous3 cg) (fun t _ => (g t).property.1.1)
    (fun _ _ _ => rfl)).1
  have floor (t : ℝ) (ht : t ∈ Icc 0 H) (v : ℝ → State) (init : v 0 = a)
      (hv : Arc v (fun x => (g x).val) 0 t) : m + 3*r ≤ arcWeight v 0 t := by
    have sub : (∫ x in (0:ℝ)..t, minusOne (g x).val) ≤ ∫ x in 0..H, minusOne (g x).val :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall (fun x => minusOne_nonneg (g x).val))
        (cont.intervalIntegrable_of_Icc hH)
    apply le_trans _ (mul_le_of_le_one_right (arcWeight_pos v 0 t).le (G_le_one (flowPrefix (v t))))
    apply hv.reserve_of_budget ht.1 (cg.mono (Icc_subset_Icc_right ht.2))
    rw [init]
    linarith only [sub,budget]
  obtain ⟨u,init,hu⟩ := forced_of_discount (left_mem_Icc.mpr hH) cg a (by positivity) floor
  exact ⟨u,init,hu,hu.reserve_of_budget hH cg (by rw [init]; exact budget)⟩

/-- The original reserve pays for the full edited history, including
the unchanged prefix. The loss is discounted at the insertion time. -/
theorem Arc.replay_of_reserve (hu : Arc u (fun x => (g x).val) 0 H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (hm : 0 < m) (reserve : m + 3*r ≤ arcWeight u 0 H * observable (u H))
    (hτ : τ ∈ Icc 0 H) (d : State) (size : minusOne d.val ≤ r) :
    ∃ v : ℝ → State, v τ = addKick (u τ) d ∧ Arc v (fun x => (g x).val) τ H ∧
      m ≤ arcWeight u 0 τ * (arcWeight v τ H * observable (v H)) := by
  have high := reserve.trans
    (mul_le_of_le_one_right (arcWeight_pos _ _ _).le (G_le_one (flowPrefix (u H))))
  have small : 3 * minusOne d.val < arcWeight u τ H :=
    lt_of_lt_of_le (by linarith only [high, hm, size]) (hu.weight_suffix hτ)
  obtain ⟨v,init,hv⟩ := hu.replay cg hτ d small
  refine ⟨v, init, hv, ?_⟩
  have e := (hu.restrict hτ.1 le_rfl).observable_gap hv hτ.2
  rw [init, show (addKick (u τ) d).val - (u τ).val = d.val from add_sub_cancel_left _ _] at e
  have gap := mul_le_mul_of_nonneg_left (abs_le.mp e).1 (arcWeight_pos u 0 τ).le
  have loss := mul_le_of_le_one_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 3)
    (minusOne_nonneg d.val)) (arcWeight_le_one u hτ.1)
  rw [← hu.weight_mul le_rfl hτ.1 hτ.2 le_rfl] at reserve
  linarith only [reserve, gap, loss, size]

/-- The order of choices is significant. One original path works for
every subsequent choice of the time and the signed kick. -/
theorem replays_of_budget (g : ℝ → State) (hH : 0 ≤ H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (a : State) (hm : 0 < m) (hr : 0 ≤ r)
    (budget : 3 * ((∫ x in (0:ℝ)..H, minusOne (g x).val) + r) ≤ observable a - m) :
    ∃ u : ℝ → State, u 0 = a ∧ Arc u (fun x => (g x).val) 0 H ∧
      m + 3*r ≤ arcWeight u 0 H * observable (u H) ∧
      ∀ τ ∈ Icc 0 H, ∀ d : State, minusOne d.val ≤ r →
        ∃ v : ℝ → State, v τ = addKick (u τ) d ∧ Arc v (fun x => (g x).val) τ H ∧
          m ≤ arcWeight u 0 τ * (arcWeight v τ H * observable (v H)) := by
  obtain ⟨u,init,hu,reserve⟩ := forced_of_budget g hH cg a hm hr budget
  exact ⟨u,init,hu,reserve,fun _ ht => hu.replay_of_reserve cg hm reserve ht⟩

end
end APulso
