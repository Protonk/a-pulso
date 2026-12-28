import APulso.ContactTrace
import APulso.HelpDates

/-! Scale only the vertical rows of the common-date examples.
The row equation is linear in exactly those rows. Both the work
and the effect scale quadratically and keep their strict signs. -/

namespace APulso.Interference.Cosine.Profile
open Toromi Toromi.GlobalControl Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open APulso.Slice APulso.Brocot Set
noncomputable section

variable (p : Profile) (s : ℝ) {t : ℝ}

private theorem init (j : ℤ) : initial p.state j = p.c j := by
  rw [← trace_start]
  exact p.start j

/-- Superpose two vertical profiles, leaving the wind untouched. -/
theorem combine_row {p q r : Profile} (a b : ℂ) (eq : ∀ i, r.c i = a * p.c i + b * q.c i)
    (j : ℤ) (ht : 0 ≤ t) : r.z j t = a * p.z j t + b * q.z j t := by
  let y (v : Profile) := ComplexCoast.path (initial v.state)
  let x := fun i u => a * y p i u + b * y q i u
  have h (v) : Chain (y v) 1 1 2 t := ComplexCoast.chain (initial_bound v.state) t ht
  have law : Chain x 1 1 2 t := by
    refine ⟨fun i => (((h p).cont i).const_mul a).add (((h q).cont i).const_mul b),?_⟩
    intro i u hu
    apply ((((h p).law i u hu).const_mul a).add (((h q).law i u hu).const_mul b)).congr_deriv
    simp only [x,Complex.real_smul]
    ring
  let M (v : Profile) := wiener v.state.val * Real.exp (2*t)
  have cap (i) (u) (hu : u ∈ Icc 0 t) :
      ‖x i u‖ ≤ ‖a‖ * M p + ‖b‖ * M q := by
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ComplexCoast.box (initial_bound p.state) i hu) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (ComplexCoast.box (initial_bound q.state) i hu) (norm_nonneg _))
  have start (i) : x i 0 = initial r.state i := by
    simpa [x,y,ComplexCoast.path,ComplexCoast.initial,init] using (eq i).symm
  unfold z
  rw [r.gap.trace_path (r.live ht),p.gap.trace_path (p.live ht),q.gap.trace_path (q.live ht)]
  exact (ComplexCoast.matches_chain law ht cap start j).symm

theorem scale_row (j : ℤ) (ht : 0 ≤ t) :
    (p.scale s).z j t = s * p.z j t := by
  simpa using combine_row (p := p) (q := p) (r := p.scale s) 0 (s:ℂ)
    (fun _ => by simp [scale]) j ht

private theorem component (ht : 0 ≤ t) (j : ℤ) :
    ((p.scale s).coast t).val (V j) 2 = s * (p.coast t).val (V j) 2 := by
  simpa only [z,trace_eq,coast] using p.scale_row s j ht

theorem scale_effect (ht : 0 ≤ t) :
    contact ((p.scale s).coast t) t (-1) = s^2 * contact (p.coast t) t (-1) := by
  simp only [contact,p.component s ht,← Complex.re_ofReal_mul,Complex.ofReal_pow,
    star_mul',Complex.star_def,Complex.conj_ofReal]
  congr 1
  ring

theorem scale_work (ht : 0 ≤ t) (j : ℤ) :
    rowWork ((p.scale s).coast t) (V j) = s^2 * rowWork (p.coast t) (V j) := by
  rw [((p.scale s).wind ht).work_at,(p.wind ht).work_at]
  simp only [p.component s ht,← Complex.re_ofReal_mul,Complex.ofReal_pow,
    star_mul',Complex.star_def,Complex.conj_ofReal]
  congr 1
  ring

/-- Stock alone cannot bound the number of changes of side.
Even the shrunken recipient is common across the lists for each n.
Its size is allowed to change when n changes. -/
theorem small_signs (n : ℕ) {B ρ : ℝ} (hb : 0 < B) (hr : 0 < ρ) :
    ∃ s ∈ Ioo 0 ρ, ∃ T ∈ Ioc 0 ρ, ∃ d : Fin n → ℝ, StrictMono d ∧
      (∀ i, d i ∈ Ioo 0 T) ∧ ∀ b : Fin n → Bool, ∃ q : Profile,
      Stock q.c B ∧ (∀ t, 0 ≤ t → q.z 0 t = s * (core 1).z 0 t) ∧
      (∀ t ∈ Icc 0 T, rowWork (q.coast t) (V (-1)) < 0) ∧
      ∀ i, q.Sees (d i) (b i) := by
  obtain ⟨ref,T,_,pos,film,choose⟩ := common_dates n
  obtain ⟨d,mono,times,records⟩ := choose 1 ρ one_pos hr
  choose p recs using records
  obtain ⟨A,bound⟩ := (finite_range (fun b => (p b).size weight)).bddAbove
  obtain ⟨s,hs,h⟩ := exists_between (lt_min hr (show 0 < B/(|A|+1) by positivity))
  obtain ⟨small,cost⟩ := lt_min_iff.mp h
  refine ⟨s,⟨hs,small⟩,min ρ T,⟨lt_min hr pos,min_le_left ..⟩,d,mono,times,?_⟩
  intro b
  have r := (recs b).2.2.1
  refine ⟨(p b).scale s,?_,?_,?_,?_⟩
  · rw [stock_iff,scale_size _ _ _ hs]
    have le : (p b).size weight ≤ A := bound ⟨b,rfl⟩
    exact (mul_le_mul_of_nonneg_left
      (le.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))) hs.le).trans
      ((lt_div_iff₀ (by positivity)).mp cost).le
  · intro t ht
    rw [scale_row _ _ _ ht]
    have eq := congrArg (fun v => v 2) ((r.film _ ht).trans (film _ ht))
    simp only [z,trace_eq]
    exact congrArg ((s:ℂ) * ·) eq
  · intro t ht
    rw [scale_work _ _ ht.1]
    exact mul_neg_of_pos_of_neg (by positivity)
      ((r.giving t ⟨ht.1,ht.2.trans (min_le_right ..)⟩).1.trans (by norm_num))
  intro i
  have e := r.seen i
  unfold Sees at e ⊢
  rw [scale_effect _ _ (times i).1.le]
  split
  · rename_i yes
    rw [if_pos yes] at e
    exact mul_pos (by positivity) e
  · rename_i no
    rw [if_neg no] at e
    exact mul_neg_of_pos_of_neg (by positivity) e

end
end APulso.Interference.Cosine.Profile
