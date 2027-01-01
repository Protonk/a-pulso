import APulso.TallyCrowd
import APulso.TallyWeight
import APulso.TallyStripPassage

/-! More than 2j active rows give more than j distinct classes.
The strict tests persist on common open intervals about both dates.
We only need continuity of the quantities entering those tests. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set Filter
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T r a t b σ L x y : ℝ}

private theorem strict_test {P : Prop} [Decidable P] {z : ℝ} :
    0 < (if P then z else 0) ↔ P ∧ 0 < z := by
  split <;> simp [*]

/-- Each strip requires six strict inequalities in continuous quantities.
The two sides use opposite signs for the work and the rate of change. -/
private theorem strips_near (run : Run u g s T) (hr : r ∈ Ico s T) (bt : b < T)
    (hx : x ∈ Ioo r b) (t σ : ℝ) (p : Lattice) :
    (0 < lowerStrip u g r t σ p x → ∀ᶠ q in 𝓝 x, 0 < lowerStrip u g r t σ p q) ∧
    (0 < upperStrip u g r t σ p x → ∀ᶠ q in 𝓝 x, 0 < upperStrip u g r t σ p q) := by
  have rb := hx.1.trans hx.2
  have arc := (run.arc b ⟨hr.1.trans rb.le,bt⟩).restrict hr.1 le_rfl
  have near := Icc_mem_nhds hx.1 hx.2
  have work : ContinuousOn (fun q => LineWork.work (u q) p) (Icc r b) :=
    ((OutputMass.row_cont arc.regular p).inner (𝕜 := ℝ)
      (PairDuhamel.nonlinear_cont arc p)).const_mul 2
  have past := intervalIntegral.continuousOn_primitive_interval'
    (integrable run hr {p}) left_mem_uIcc
  rw [uIcc_of_le hr.2.le] at past
  have earned : ContinuousAt (fun q => gain u r q p) x :=
    (past.continuousAt (Icc_mem_nhds hx.1 (hx.2.trans bt))).neg.max continuousAt_const
  have e := ((rowEnergy_cont run hr.1 bt p).continuousAt near).tendsto
  have w := (work.continuousAt near).tendsto
  have v := ((rowRate_cont run hr.1 rb.le bt p).continuousAt near).tendsto
  simp only [lowerStrip,upperStrip,strict_test,receiving_pos,matched_pos,eventually_and]
  constructor
  · rintro ⟨⟨lo,hi⟩,paid,grew,incoming,growing⟩
    exact ⟨⟨e.eventually_const_lt lo,e.eventually_lt_const hi⟩,
      earned.tendsto.eventually_const_lt paid,e.eventually_const_lt grew,
      w.eventually_const_lt incoming,v.eventually_const_lt growing⟩
  · rintro ⟨⟨lo,hi⟩,paid,grew,outgoing,shrinking⟩
    exact ⟨⟨e.eventually_const_lt lo,e.eventually_lt_const hi⟩,
      earned.tendsto.eventually_const_lt paid,e.eventually_const_lt grew,
      w.eventually_lt_const outgoing,v.eventually_lt_const shrinking⟩

private theorem common_interval (S : Finset Lattice) (A : Lattice → ℝ → ℝ)
    (hx : x ∈ Ioo a t) (near : ∀ p ∈ S, ∀ᶠ q in 𝓝 x, 0 < A p q) :
    ∃ l h, x ∈ Ioo l h ∧ Ioo l h ⊆ Ioo a t ∧ ∀ p ∈ S, ∀ q ∈ Ioo l h, 0 < A p q := by
  have all : ∀ᶠ q in 𝓝 x, ∀ p ∈ S, 0 < A p q := (eventually_all_finset S).mpr near
  obtain ⟨l,h,hit,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (Ioo_mem_nhds hx.1 hx.2) all)
  exact ⟨l,h,hit,fun _ hq => (sub hq).1,fun p hp _ hq => (sub hq).2 p hp⟩

/-- Each class accounts for at most two members of S.
The list may omit the reflection of a selected row. -/
private theorem class_count (S : Finset Lattice) :
    S.card ≤ 2 * (S.image fun p => ({p,-p} : Finset Lattice)).card := by
  refine S.card_le_mul_card_image 2 fun c hc => ?_
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hc
  refine (Finset.card_le_card ?_).trans
    (show ({p,-p} : Finset Lattice).card ≤ 2 by
      simpa using Finset.card_insert_le p ({-p} : Finset Lattice))
  intro k hk
  rw [← (Finset.mem_filter.mp hk).2]
  exact Finset.mem_insert_self ..

/-- More than j classes share two intervals about the given dates.
Every pair of observations across the intervals certifies net receipt
and a strict rise in squared amplitude on every selected row. -/
def Together (u g : ℝ → State) (r a t b x y : ℝ) (F : Finset Lattice) (j : ℕ) : Prop :=
  ∃ S ⊆ F, j < (S.image fun p => ({p,-p} : Finset Lattice)).card ∧
    ∃ l h l' h', x ∈ Ioo l h ∧ y ∈ Ioo l' h' ∧
      Ioo l h ⊆ Ioo a t ∧ Ioo l' h' ⊆ Ioo t b ∧
      ∀ p ∈ S, ∀ x' ∈ Ioo l h, ∀ y' ∈ Ioo l' h',
        0 < receiving u g r x' p ∧ 0 < matched u g r y' p ∧
        0 < gain u x' y' p ∧ 0 < ‖(u y').val p‖^2 - ‖(u x').val p‖^2

/-- Keep the same rows at both dates and intersect their open
neighborhoods on each side of t separately. -/
theorem together_intervals (run : Run u g s T) (hr : r ∈ Ico s T)
    (ra : r ≤ a) (at' : a < t) (tb : t < b) (bt : b < T)
    (F : Finset Lattice) (j : ℕ)
    (net : ∀ p ∈ F, ∀ x ∈ Icc a t, ∀ y ∈ Icc t b, 0 < lowerStrip u g r t σ p x →
      0 < upperStrip u g r t σ p y →
      0 < gain u x y p ∧ 0 < ‖(u y).val p‖^2 - ‖(u x).val p‖^2)
    (hx : x ∈ Ioo a t) (hy : y ∈ Ioo t b)
    (many : 2*j < (F.filter fun p => 0 < weightedStrip u g r a t σ L p x ∧
      0 < upperStrip u g r t σ p y).card) (lp : 0 < L) :
    Together u g r a t b x y F j := by
  let S := F.filter fun p => 0 < weightedStrip u g r a t σ L p x ∧
    0 < upperStrip u g r t σ p y
  have sub : S ⊆ F := Finset.filter_subset _ _
  have left : x ∈ Ioo r b := ⟨ra.trans_lt hx.1,hx.2.trans tb⟩
  have right : y ∈ Ioo r b := ⟨(ra.trans_lt at').trans hy.1,hy.2⟩
  obtain ⟨l,h,hit,inside,lo⟩ := common_interval S (lowerStrip u g r t σ) hx fun p hp =>
    (strips_near run hr bt left t σ p).1 ((Finset.mem_filter.mp hp).2.1.trans_le
      (weightedStrip_le u g r a t σ x lp p).2)
  obtain ⟨l',h',hit',inside',hi⟩ := common_interval S (upperStrip u g r t σ) hy fun p hp =>
    (strips_near run hr bt right t σ p).2 (Finset.mem_filter.mp hp).2.2
  refine ⟨S,sub,Nat.lt_of_mul_lt_mul_left (many.trans_le (class_count S)),
    l,h,l',h',hit,hit',inside,inside',?_⟩
  intro p hp x' hx' y' hy'
  have low := lo p hp x' hx'
  have high := hi p hp y' hy'
  exact ⟨low.trans_le (lowerStrip_le ..),high.trans_le (upperStrip_le ..),
    net p (sub hp) x' (Ioo_subset_Icc_self (inside hx'))
      y' (Ioo_subset_Icc_self (inside' hy')) low high⟩

end
end APulso.CutFlow
