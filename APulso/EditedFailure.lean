import APulso.MeshFailure

/-! Discounted responses to an intervention at its exact physical time.
A cut can fall inside the intervention cell. Closing the partial cell
and immediately undoing that closing kick preserves every payoff. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set Filter
open scoped Topology
noncomputable section

variable {v u g P : ℝ → State} {f : ℝ → Coeffs} {s t h H F τ ε : ℝ} {d : State}

theorem Input.restrict (data : Input f P H F) (ht : t ≤ H) : Input f P t F :=
  ⟨data.regular.mono (Icc_subset_Icc_right ht),
    fun x hx => data.deriv x ⟨hx.1, hx.2.trans_le ht⟩, data.nonneg,
    fun a b ha ab hb => data.bound a b ha ab (hb.trans ht),
    fun a b ha ab hb => data.mass a b ha ab (hb.trans ht)⟩

namespace Mesh

private theorem undo (pre tail : List Instruction) (e a : State) :
    payoff (pre ++ tail) a = payoff (pre ++ .kick e :: .kick (cancel e) :: tail) a := by
  apply History.payoff_congr
  intro x
  have eq : addKick (addKick x e) (cancel e) = x := by
    apply Subtype.ext
    change x.val + e.val + (cancel e).val = x.val
    rw [cancel_val, add_neg_cancel_right]
  rw [payoff_kick, payoff_kick, eq]

private theorem cut_coast (pre tail : List Instruction) (e a : State)
    {x y : ℝ} (hx : 0 ≤ x) (xy : x ≤ y) :
    payoff (pre ++ .coast y :: tail) a =
      payoff (pre ++ .coast x :: .kick e :: .kick (cancel e) :: .coast (y-x) :: tail) a := by
  calc
    _ = payoff (pre ++ .coast x :: .coast (y-x) :: tail) a := by
      apply History.payoff_congr
      intro b
      simpa only [add_sub_cancel] using payoff_split_coast tail b hx (sub_nonneg.mpr xy)
    _ = _ := by
      have h := undo (pre ++ [.coast x]) (.coast (y-x) :: tail) e a
      rwa [List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append] at h

/-- Cut just before the edit. The smaller mesh contains no edit. -/
theorem cut_before (p : Mesh h t) (P : ℝ → State) (d : State)
    (ht : τ ∈ Icc 0 t) (tail : List Instruction) :
    ∃ q : Mesh h τ, ∃ rest : List Instruction, ∀ a,
      payoff (p.edited P d τ ++ tail) a = payoff (q.events P ++ rest) a := by
  induction p generalizing tail with
  | start =>
    obtain rfl := le_antisymm ht.2 ht.1
    exact ⟨.start, .kick d :: tail, fun _ => rfl⟩
  | @step c t p order width ih =>
    rw [edited]
    split
    next early =>
      rw [List.append_assoc]
      exact ih ⟨ht.1, early⟩ _
    next late =>
      let e := stateDifference (P τ) (P c)
      let rest := Instruction.kick d :: .coast (t-c-(τ-c)) ::
        .kick (stateDifference (P t) (P c)) :: tail
      refine ⟨p.step (le_of_not_ge late) ((sub_le_sub_right ht.2 c).trans width),
        .kick (cancel e) :: rest, fun a => ?_⟩
      have h := undo (p.events P ++ [.coast (τ-c)]) rest e a
      rw [List.append_assoc, List.append_assoc] at h
      simpa only [events, List.append_assoc, List.cons_append, List.nil_append] using h

/-- Cut at or after the edit, keeping it on the truncated mesh even
when the cut and the edit lie in the same cell. -/
theorem cut_after (p : Mesh h t) (P : ℝ → State) (d : State)
    (lo : 0 ≤ τ) (hs : s ∈ Icc τ t) (tail : List Instruction) :
    ∃ q : Mesh h s, ∃ rest : List Instruction, ∀ a,
      payoff (p.edited P d τ ++ tail) a = payoff (q.edited P d τ ++ rest) a := by
  induction p generalizing tail with
  | start =>
    obtain rfl := le_antisymm hs.2 (lo.trans hs.1)
    exact ⟨.start, tail, fun _ => rfl⟩
  | @step c t p order width ih =>
    rw [edited]
    by_cases early : s ≤ c
    · rw [if_pos (hs.1.trans early), List.append_assoc]
      exact ih ⟨hs.1, early⟩ _
    have cs := le_of_not_ge early
    let e := stateDifference (P s) (P c)
    let rest := Instruction.kick (stateDifference (P t) (P c)) :: tail
    refine ⟨p.step cs ((sub_le_sub_right hs.2 c).trans width),
      .kick (cancel e) :: .coast (t-s) :: rest, fun a => ?_⟩
    rw [edited]
    by_cases edit : τ ≤ c
    · simpa only [if_pos edit, List.append_assoc, List.cons_append, List.nil_append,
        sub_sub_sub_cancel_right] using cut_coast (p.edited P d τ) rest e a
          (sub_nonneg.mpr cs) (sub_le_sub_right hs.2 c)
    · have h := cut_coast (p.events P ++ [.coast (τ-c), .kick d]) rest e a
        (sub_nonneg.mpr (sub_le_sub_right hs.1 c))
        (sub_le_sub_right (sub_le_sub_right hs.2 c) (τ-c))
      rw [List.append_assoc, List.append_assoc] at h
      simpa only [if_neg edit, List.append_assoc, List.cons_append, List.nil_append,
        sub_sub_sub_cancel_right] using h

variable {ι : Type*} {l : Filter ι} {size : ι → ℝ}

private theorem low_prefix (ht : τ ∈ Icc 0 H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (a : State) (failed : ¬ ∃ u : ℝ → State, u τ = a ∧ Arc u (fun x => (g x).val) τ H)
    (he : 0 < ε) :
    ∃ s ∈ Icc τ H, ∃ u : ℝ → State, u τ = a ∧ Arc u (fun x => (g x).val) τ s ∧
      arcWeight u τ s < ε/2 := by
  by_contra! floor
  exact failed (forced_of_discount ht cg a (half_pos he) floor)

/-- A failure on the approach to the edit makes all later instructions
irrelevant to the limiting discounted value. -/
theorem edited_pre_failure (p : ∀ i, Mesh (size i) H) (fine : Tendsto size l (𝓝 0))
    (hH : 0 ≤ H) (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (ht : τ ∈ Icc 0 H) (a d : State)
    (failed : ¬ ∃ v : ℝ → State, v 0 = a ∧ Arc v (fun x => (g x).val) 0 τ) (he : 0 < ε) :
    ∀ᶠ i in l, ∀ tail, payoff ((p i).edited (Primitive.path g hH) d τ ++ tail) a < ε := by
  obtain ⟨s, hs, v, init, hv, small⟩ := low_prefix (left_mem_Icc.mpr ht.1)
    (cg.mono (Icc_subset_Icc_right ht.2)) a failed he
  obtain ⟨F, data⟩ := Primitive.has_input g hH cg
  obtain ⟨M, _, mass⟩ := hv.mass_bound
  have err := meshError_tendsto H F M s fine
  filter_upwards [err.eventually_lt_const (arcWeight_pos v 0 s)] with i near
  intro tail
  obtain ⟨q, rest, eq⟩ := (p i).cut_before (Primitive.path g hH) d ht tail
  rw [eq, ← init]
  exact (q.payoff_le_prefix hv data mass hs ht.2 near rest).trans_lt
    (by linarith only [near, small])

/-- If the post-jump arc fails, cut after the edit at a small
discount. The comparison uses only this attained portion. -/
theorem edited_post_failure (p : ∀ i, Mesh (size i) H) (fine : Tendsto size l (𝓝 0))
    (hH : 0 ≤ H) (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (ht : τ ∈ Icc 0 H) (pre : Arc v (fun x => (g x).val) 0 τ) (d : State)
    (failed : ¬ ∃ u : ℝ → State, u τ = addKick (v τ) d ∧ Arc u (fun x => (g x).val) τ H)
    (he : 0 < ε) :
    ∀ᶠ i in l, ∀ tail, payoff ((p i).edited (Primitive.path g hH) d τ ++ tail) (v 0) < ε := by
  obtain ⟨s, hs, u, jump, post, small⟩ := low_prefix ht cg _ failed he
  obtain ⟨F, data⟩ := Primitive.has_input g hH cg
  obtain ⟨M, track⟩ := edited_rate (data.restrict hs.2) ⟨ht.1, hs.1⟩ pre post jump
  have pos := mul_pos (arcWeight_pos v 0 τ) (arcWeight_pos u τ s)
  have low := (mul_le_of_le_one_left (arcWeight_pos u τ s).le
    (arcWeight_le_one v ht.1)).trans_lt small
  have err := meshError_tendsto s F M s fine
  filter_upwards [err.eventually_lt_const pos] with i near
  intro tail
  obtain ⟨q, rest, eq⟩ := (p i).cut_after (Primitive.path g hH) d ht.1 hs tail
  rw [eq]
  exact ((track q).payoff_le near rest).trans_lt (by linarith only [near, low])

/-- One accuracy threshold works for every finite continuation of
the same attained replay. -/
theorem edited_eventually_close (p : ∀ i, Mesh (size i) H) (fine : Tendsto size l (𝓝 0))
    (hH : 0 ≤ H) (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (ht : τ ∈ Icc 0 H) (pre : Arc v (fun x => (g x).val) 0 τ)
    (post : Arc u (fun x => (g x).val) τ H) (jump : u τ = addKick (v τ) d) (he : 0 < ε) :
    ∀ᶠ i in l, ∀ tail, |payoff ((p i).edited (Primitive.path g hH) d τ ++ tail) (v 0) -
      (arcWeight v 0 τ * arcWeight u τ H) * payoff tail (u H)| < ε := by
  obtain ⟨F, data⟩ := Primitive.has_input g hH cg
  obtain ⟨M, track⟩ := edited_rate data ht pre post jump
  have pos := mul_pos (arcWeight_pos v 0 τ) (arcWeight_pos u τ H)
  have err := meshError_tendsto H F M H fine
  filter_upwards [err.eventually_lt_const pos, err.eventually_lt_const he] with i near small
  exact fun tail => ((track (p i)).payoff_error near tail).trans_lt small

end Mesh
end
end APulso
