import APulso.HelpGap

/-! Keep the signs of both neighbours' work and the erasure gap
on a closed interval under a small edit. A finite list of strict
observations of the effect can be retained at the same time. -/

namespace APulso.Interference.Cosine.Profile
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open APulso.Brocot APulso.Slice Set Filter Topology
noncomputable section

variable (p : Profile) (r : ℕ) {T : ℝ}

def Margins (T : ℝ) : Prop := ∀ t ∈ Icc 0 T,
  rowWork (p.coast t) (V (-1)) < -2 ∧ 11 < rowWork (p.coast t) (V 1) ∧
  6 < erasureGap (p.coast t) (V (-1)) (V 0)

def Sees (t : ℝ) (b : Bool) : Prop :=
  if b then 0 < contact (p.coast t) t (-1) else contact (p.coast t) t (-1) < 0

private theorem edit_cont (hT : T ≤ 1) (j : ℤ) :
    Continuous (fun x : ℂ × Icc 0 T => (p.edit r x.1).z j x.2) := by
  have c (u : Profile) : Continuous (fun x : ℂ × Icc 0 T => u.z j x.2) :=
    (u.chain.cont j).comp_continuous (continuous_subtype_val.comp continuous_snd)
      (fun x => ⟨x.2.property.1,x.2.property.2.trans hT⟩)
  apply ((c p).add (continuous_fst.mul (c (unitEdit r)))).congr
  intro x
  exact (p.edit_path r _ _ _ x.2.property.1).symm

private theorem work_cont (hT : T ≤ 1) (j : ℤ) :
    Continuous (fun x : ℂ × Icc 0 T => rowWork ((p.edit r x.1).coast x.2) (V j)) := by
  have c := p.edit_cont r hT
  have f : Continuous (fun x : ℂ × Icc 0 T => factor 1 1 2 x.2) := by unfold factor; fun_prop
  apply (Complex.continuous_re.comp ((Complex.conjCLE.continuous.comp (c j)).mul
    (f.mul ((c (j-1)).add (c (j+1)))))).congr
  intro x
  rw [((p.edit r x.1).wind x.2.property.1).work_at]
  simp only [Function.comp_apply,z,trace_eq,coast]
  rfl

private theorem zero_row (t : ℝ) (ht : 0 ≤ t) (i : ℤ) :
    ((p.edit r 0).coast t).val (V i) 2 = (p.coast t).val (V i) 2 := by
  simpa only [zero_mul,add_zero,z,trace_eq] using p.edit_path r 0 i t ht

private theorem work_zero (j : ℤ) (t : ℝ) (ht : 0 ≤ t) :
    rowWork ((p.edit r 0).coast t) (V j) = rowWork (p.coast t) (V j) := by
  rw [((p.edit r 0).wind ht).work_at,(p.wind ht).work_at]
  simp only [p.zero_row r t ht]

private theorem gap_cont (hT : T ≤ 1) :
    Continuous (fun x : ℂ × Icc 0 T =>
      erasureGap ((p.edit r x.1).coast x.2) (V (-1)) (V 0)) := by
  have l := p.edit_cont r hT (-1)
  have y := p.edit_cont r hT 1
  have f : Continuous (fun x : ℂ × Icc 0 T => factor 1 1 2 x.2) := by unfold factor; fun_prop
  apply (((f.mul (l.add y)).norm.pow 2).sub ((f.mul y).norm.pow 2)).congr
  intro x
  rw [((p.edit r x.1).wind x.2.property.1).gap]
  simp only [z,trace_eq,coast]
  rfl

private theorem gap_zero (t : ℝ) (ht : 0 ≤ t) :
    erasureGap ((p.edit r 0).coast t) (V (-1)) (V 0) = erasureGap (p.coast t) (V (-1)) (V 0) := by
  rw [((p.edit r 0).wind ht).gap,(p.wind ht).gap]
  simp only [p.zero_row r t ht]

theorem gap_opening :
    Tendsto (fun t => erasureGap (p.coast t) (V (-1)) (V 0)) (𝓝[>] 0)
      (𝓝 (erasureGap p.state (V (-1)) (V 0))) := by
  have f : Continuous (fun t => factor 1 1 2 t) := by unfold factor; fun_prop
  have l := p.chain.cont (-1)
  have y := p.chain.cont 1
  have c : ContinuousOn (fun t => erasureGap (p.coast t) (V (-1)) (V 0)) (Icc 0 1) := by
    apply (((f.continuousOn.mul (l.add y)).norm.pow 2).sub
      ((f.continuousOn.mul y).norm.pow 2)).congr
    intro t ht
    dsimp only
    rw [(p.wind ht.1).gap]
    simp only [z,coast]
    rfl
  have d : ContinuousWithinAt (fun t => erasureGap (p.coast t) (V (-1)) (V 0)) (Ioi 0) 0 :=
    (c 0 ⟨le_rfl,zero_le_one⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT one_pos)
  simpa only [coast,PeriodicIVP.flow.initial] using d.tendsto

private theorem uniform_signs {X : Type} [TopologicalSpace X] [CompactSpace X]
    {f g e : ℂ × X → ℝ} (cf : Continuous f) (cg : Continuous g) (ce : Continuous e)
    (at_zero : ∀ x, f (0,x) < -2 ∧ 11 < g (0,x) ∧ 6 < e (0,x)) :
    ∀ᶠ w in 𝓝 (0:ℂ), ∀ x, f (w,x) < -2 ∧ 11 < g (w,x) ∧ 6 < e (w,x) := by
  let S := {x | f x < -2} ∩ ({x | 11 < g x} ∩ {x | 6 < e x})
  have op : IsOpen S := (isOpen_lt cf continuous_const).inter
    ((isOpen_lt continuous_const cg).inter (isOpen_lt continuous_const ce))
  have sub : ({0} : Set ℂ) ×ˢ (univ : Set X) ⊆ S := by
    rintro ⟨w,t⟩ ⟨hw,_⟩
    change w = 0 at hw
    subst w
    exact at_zero t
  obtain ⟨U,V,hU,_,hu,hv,sub'⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ op sub
  filter_upwards [hU.mem_nhds (hu (mem_singleton _))] with w hw x
  exact sub' (show (w,x) ∈ U ×ˢ V from ⟨hw,hv (mem_univ _)⟩)

theorem keep_margins (hT : T ≤ 1) (h : p.Margins T) :
    ∀ᶠ w in 𝓝 (0:ℂ), (p.edit r w).Margins T := by
  have hold := uniform_signs (p.work_cont r hT (-1)) (p.work_cont r hT 1)
      (p.gap_cont r hT) (by
    intro t
    simp only [p.work_zero r _ _ t.property.1,p.gap_zero r _ t.property.1]
    exact h t t.property)
  filter_upwards [hold] with w hw t ht
  exact hw ⟨t,ht⟩

theorem edit_contact {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun w => contact ((p.edit r w).coast t) t (-1)) ∧
    contact ((p.edit r 0).coast t) t (-1) = contact (p.coast t) t (-1) := by
  let f := fun w => contact ((p.edit r w).coast t) t (-1)
  have eq (w : ℂ) : f w = (star ((p.coast t).val (V 0) 2) * (factor 1 1 2 t *
      (p.z (-1) t + w * (unitEdit r).z (-1) t))).re := by
    rw [← p.edit_path r w _ t ht]
    simp only [f,contact,p.edit_film r w t ht,z,trace_eq,coast]
  change Continuous f ∧ f 0 = _
  constructor
  · simp_rw [funext eq]; fun_prop
  simp [eq,z,trace_eq,contact,coast]

theorem keep_seen {t : ℝ} {b : Bool} (ht : 0 ≤ t) (h : p.Sees t b) :
    ∀ᶠ w in 𝓝 (0:ℂ), (p.edit r w).Sees t b := by
  obtain ⟨c,zero⟩ := p.edit_contact r ht
  unfold Sees at h ⊢
  rw [← zero] at h
  cases b
  · exact c.continuousAt.eventually (gt_mem_nhds h)
  · exact c.continuousAt.eventually (lt_mem_nhds h)

end
end APulso.Interference.Cosine.Profile
