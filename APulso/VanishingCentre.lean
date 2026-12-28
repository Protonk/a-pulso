import APulso.SmallSigns
import APulso.ContactLimit

/-! A zero limit can hide a moving receiver. With just three
available launch rows its entire record can be kept while the
left input has either strict sign for an initial interval. -/

namespace APulso.Interference.Cosine.Profile
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure APulso.Brocot Set Filter Topology
open Complex (I)
noncomputable section

theorem centre_limit (p : Profile) :
    ∃ L : ℂ, Tendsto (Contact.scaled p.z 0) atTop (𝓝 L) := by
  obtain ⟨L,h⟩ := ComplexCoast.central_limit (initial_bound p.state)
  refine ⟨L,h.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Contact.scaled_eq,Contact.scaled_eq,← p.gap.trace_path (p.live ht)]

private def two (a b : ℂ) : Profile where
  c j := if j = 0 then a else if j = 1 then b else 0
  width := 1
  off j hj := by simp [show j ≠ 0 by omega,show j ≠ 1 by omega]

private theorem limit_two {A B : ℂ}
    (ha : Tendsto (Contact.scaled (two 1 0).z 0) atTop (𝓝 A))
    (hb : Tendsto (Contact.scaled (two 0 1).z 0) atTop (𝓝 B)) (b : ℂ) :
    Tendsto (Contact.scaled (two 1 b).z 0) atTop (𝓝 (A + b*B)) := by
  have init (i) : (two 1 b).c i = 1 * (two 1 0).c i + b * (two 0 1).c i := by
    simp [two]
    split_ifs <;> simp
  apply (ha.add (hb.const_mul b)).congr'
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Contact.scaled_eq,Contact.scaled_eq,Contact.scaled_eq,
    combine_row (p := two 1 0) (q := two 0 1) 1 b init 0 ht]
  ring

private theorem base :
    ∃ (p : Profile) (w : ℂ) (n : ℕ), p.width = 1 ∧
      Tendsto (Contact.scaled p.z 0) atTop (𝓝 0) ∧
      (∀ m < n, Contact.order (p.edit 1 w).z m 0 = 0 ∧
        Contact.order (p.edit 1 (-w)).z m 0 = 0) ∧
      Contact.order (p.edit 1 w).z n 0 = 1 ∧ Contact.order (p.edit 1 (-w)).z n 0 = -1 := by
  obtain ⟨A,ha⟩ := (two 1 0).centre_limit
  obtain ⟨B,hb⟩ := (two 0 1).centre_limit
  by_cases z : B = 0
  · subst B
    refine ⟨two 0 1,1,1,rfl,hb,?_,?_⟩
    · intro m hm
      have e : m = 0 := by omega
      simp [e,Contact.order,Contact.terms,Contact.layer_zero,start,edit,two]
    norm_num [Contact.order,Contact.terms,Contact.layer_step,Contact.layer_zero,start,edit,two,
      Complex.mul_re,Complex.mul_im]
  have lim := limit_two ha hb (-A/B)
  rw [div_mul_cancel₀ _ z,add_neg_cancel] at lim
  refine ⟨two 1 (-A/B),I,0,rfl,lim,fun m hm => by omega,?_⟩
  norm_num [Contact.order,Contact.terms,Contact.layer_zero,start,edit,two,Complex.mul_re,
    Complex.mul_im]

private theorem edit_zero (p : Profile) (w : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    (p.edit 1 w).z 0 t = p.z 0 t := by
  simp only [z,trace_eq]
  exact congrArg (fun v => v 2) (p.edit_film 1 w t ht)

/-- Both global coasts have the same recipient at all dates and
zero limiting rescaled centre. The marked effect can nevertheless
have either sign on a common interval of strictly positive times. -/
theorem moving_zero_limit :
    ∃ p q : Profile, p.width = 1 ∧ q.width = 1 ∧
      (∀ t, 0 ≤ t → p.z 0 t = q.z 0 t) ∧
      Tendsto (Contact.scaled p.z 0) atTop (𝓝 0) ∧
      Tendsto (Contact.scaled q.z 0) atTop (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), p.z 0 t ≠ 0 ∧
        0 < contact (p.coast t) t (-1) ∧ contact (q.coast t) t (-1) < 0 := by
  obtain ⟨r,w,n,width,lim,low,up,down⟩ := base
  let p := r.edit 1 w
  let q := r.edit 1 (-w)
  have vanish (v : ℂ) : Tendsto (Contact.scaled (r.edit 1 v).z 0) atTop (𝓝 0) := by
    apply lim.congr'
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [Contact.scaled_eq,Contact.scaled_eq,edit_zero r v t ht]
  refine ⟨p,q,by simp [p,edit,width],by simp [q,edit,width],fun t ht =>
    (edit_zero r w t ht).trans (edit_zero r (-w) t ht).symm,vanish w,vanish (-w),?_⟩
  have helps := Contact.positive p.chain zero_lt_one (n := n) (fun m h => (low m h).1)
    (zero_lt_one.trans_eq up.symm)
  have hurts := Contact.negative q.chain zero_lt_one (n := n) (fun m h => (low m h).2)
    (down.trans_lt (by norm_num))
  filter_upwards [helps,hurts] with t hp hq
  rw [z,Contact.zero] at hp hq
  refine ⟨?_,hp,hq⟩
  intro empty
  rw [z,trace_eq] at empty
  simp [contact,empty] at hp

end
end APulso.Interference.Cosine.Profile
