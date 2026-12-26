import APulso.H3Limit
import APulso.LocalForced

/-! Continue a forced solution if all its attained prefixes retain a
positive discount. Uniform H³ control gives a fixed positive step size. -/

namespace APulso
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set Filter
open scoped Topology
noncomputable section
variable {g u v : ℝ → State} {f : ℝ → Coeffs} {s t H m : ℝ}

/-- Match the states at a join. The equation there comes from the
second piece because derivatives are taken from the right. -/
theorem Arc.glue (hu : Arc u f s t) (hv : Arc v f t H) (st : s ≤ t) (ht : t ≤ H)
    (meet : u t = v t) :
    ∃ w : ℝ → State, w s = u s ∧ Arc w f s H := by
  let w (x : ℝ) := if x < t then u x else v x
  have left (x : ℝ) (hx : x ≤ t) : w x = u x := by
    rcases hx.eq_or_lt with rfl | lt
    · simp [w, meet]
    · exact if_pos lt
  have right (x : ℝ) (hx : t ≤ x) : w x = v x := if_neg hx.not_gt
  refine ⟨w, left _ st, ?_, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc st ht]
    exact (hu.regular.congr (fun x hx => congrArg hilbert3 (left x hx.2))).union_of_isClosed
      (hv.regular.congr (fun x hx => congrArg hilbert3 (right x hx.1))) isClosed_Icc isClosed_Icc
  · intro x hx k
    by_cases h : x < t
    · rw [left _ h.le]
      apply (hu.equation x ⟨hx.1,h⟩ k).congr_of_eventuallyEq_of_mem _ self_mem_Ici
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y hy
      rw [left y (le_of_lt hy)]
    · have tx := le_of_not_gt h
      rw [right _ tx]
      apply (hv.equation x ⟨tx,hx.2⟩ k).congr_of_eventuallyEq_of_mem _ self_mem_Ici
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [right y (tx.trans hy)]

/-- A lower bound valid on every prefix is sufficient for existence.
The premise concerns only arcs which have already been constructed. -/
theorem forced_of_discount (hs : s ∈ Icc 0 H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H)) (a : State) (hm : 0 < m)
    (floor : ∀ t ∈ Icc s H, ∀ v : ℝ → State, v s = a →
      Arc v (fun x => (g x).val) s t → m ≤ arcWeight v s t) :
    ∃ v : ℝ → State, v s = a ∧ Arc v (fun x => (g x).val) s H := by
  obtain ⟨K,b⟩ := isCompact_Icc.bddAbove_image (Primitive.continuous3 cg).norm
  have bound (x : ℝ) (hx : x ∈ Icc 0 H) : ‖hilbert3 (g x)‖ ≤ K :=
    b (mem_image_of_mem _ hx)
  have hK := (norm_nonneg _).trans (bound _ hs)
  let M := (‖hilbert3 a‖ + K*(H-s)) / m^32
  have cap (t : ℝ) (ht : t ∈ Icc s H) (v : ℝ → State) (init : v s = a)
      (hv : Arc v (fun x => (g x).val) s t) : ‖hilbert3 (v t)‖ ≤ M := by
    have sub := Icc_subset_Icc hs.1 ht.2
    have paid := hv.h3_paid ht.1 (cg.mono sub) (fun _ hx => bound _ (sub hx))
    rw [init] at paid
    apply (le_div_iff₀ (pow_pos hm 32)).mpr
    rw [mul_comm]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le (floor t ht v init hv) 32)
      (norm_nonneg _)).trans
    exact paid.trans (by gcongr; exact ht.2)
  obtain ⟨δ,hδ,localArc⟩ := forced_local (hs.1.trans hs.2) cg M
  have run (n : ℕ) : ∀ t ∈ Icc s H, t ≤ s + n*δ →
      ∃ v : ℝ → State, v s = a ∧ Arc v (fun x => (g x).val) s t := by
    induction n with
    | zero =>
      intro t ht near
      have e : t = s := le_antisymm (by simpa using near) ht.1
      subst t
      exact ⟨fun _ => a, rfl, continuousOn_const, by simp⟩
    | succ n ih =>
      intro t ht near
      let b := min t (s+n*δ)
      have cb : s ≤ b := le_min ht.1 (le_add_of_nonneg_right (by positivity))
      have bt : b ≤ t := min_le_left _ _
      have hb : b ∈ Icc s H := ⟨cb,bt.trans ht.2⟩
      obtain ⟨u,init,hu⟩ := ih b hb (min_le_right _ _)
      obtain ⟨v,meet,hv⟩ := localArc b ⟨hs.1.trans cb,hb.2⟩ _ (cap b hb u init hu)
      have short : t ≤ b + δ := by
        unfold b
        rw [← min_add_add_right]
        push_cast at near
        exact le_min (by linarith only [hδ]) (by linarith only [near])
      obtain ⟨w,start,hw⟩ := hu.glue (hv.restrict le_rfl (le_min short ht.2)) cb bt meet.symm
      exact ⟨w,start.trans init,hw⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((H-s)/δ)
  exact run n H (right_mem_Icc.mpr hs.2) (by linarith only [(div_lt_iff₀ hδ).mp hn])

end
end APulso
