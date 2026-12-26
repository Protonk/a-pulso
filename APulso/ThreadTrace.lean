import APulso.ThreadShape
import APulso.ThreadLabels
import Toromi.TorusExtraction

/-! For a vertical wave of longitudinal frequency one with even transverse
profile, the full vertical field is visible on the transported diagonal.
Reflection supplies a second label moving in the opposite direction. -/

namespace APulso.Thread
open Nine Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.TorusSeries
open Set Real Filter
open scoped Topology
noncomputable section

private def phase (x : ℝ) := Complex.exp (Complex.I * (x : ℂ))

private theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase,Complex.ofReal_add,mul_add,Complex.exp_add]
  rfl

private theorem phase_neg (x : ℝ) : phase (-x) = star (phase x) := by
  simp [phase, ← Complex.exp_conj]

private theorem phase_int (m : ℤ) : phase (m * π) = (-1:ℂ)^m := by
  rw [phase, show Complex.I * (((m:ℝ) * π:ℝ):ℂ) = (m:ℂ)*(π*Complex.I) by push_cast; ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]

private theorem phase_shift (m : ℤ) (r : ℝ) :
    phase (m * (π-r)) = (-1:ℂ)^m * star (phase (m*r)) := by
  rw [mul_sub, sub_eq_add_neg, phase_add, phase_int, phase_neg]

private def right (v : State) (k : Sobolev.Lattice) : ℂ :=
  if k.1 = 1 ∧ k.2.2 = 0 then v.val k 2 else 0

private theorem right_sum (v : State) : Summable (fun k => ‖right v k‖) := by
  refine .of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (sum_component v 2)
  intro k
  unfold right
  split <;> simp

private def envelope (v : State) (r : ℝ) : ℂ := ∑' m : ℤ, phase (m*r) * row v m

private theorem key_injective : Function.Injective key :=
  fun _ _ h => congrArg (fun k : Sobolev.Lattice => k.2.1) h

private theorem envelope_cont (v : State) : Continuous (envelope v) := by
  unfold envelope
  refine continuous_tsum (fun m => by unfold phase; fun_prop)
    ((sum_component v 2).comp_injective key_injective) ?_
  intro m r
  rw [norm_mul,phase,Complex.norm_exp_I_mul_ofReal,one_mul]
  exact le_rfl

private theorem right_formula (v : State) (x y z : ℝ) :
    series (right v) ![x,y,z] = phase x * envelope v y := by
  have supp : Function.support (fun k => character k ![x,y,z] * right v k) ⊆ range key := by
    intro k hk
    by_cases h : k.1 = 1 ∧ k.2.2 = 0
    · exact ⟨k.2.1, Prod.ext h.1.symm (Prod.ext rfl h.2.symm)⟩
    exact (hk (by simp [right,h])).elim
  rw [series, ← key_injective.tsum_eq supp, envelope, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have e : character (key m) ![x,y,z] = phase (x+m*y) := by
    simp [character,angle,key,vector,Fin.sum_univ_three,phase]
  rw [e,phase_add,mul_assoc]
  simp [right,key,row]

variable {v : State}

private theorem Shape.split (h : Shape v) (k : Sobolev.Lattice) :
    v.val k 2 = right v k + star (right v (-k)) := by
  have neg : v.val (-k) 2 = star (v.val k 2) := by rw [v.property.1.2.1]; rfl
  by_cases vert : k.2.2 = 0
  · by_cases hp : k.1 = 1
    · simp [right,hp,vert]
    by_cases hm : k.1 = -1
    · simp [right,hm,vert,neg]
    have nz : -k.1 ≠ 1 := by omega
    simp [right,hp,nz,h.off k (.inr ⟨hp,hm⟩)]
  simp [right,vert,h.off k (.inl vert)]

/-- The negative longitudinal frequency is fixed by reality. -/
theorem Shape.flat_of_rows (h : Shape v) (quiet : ∀ m, row v m = 0)
    (k : Sobolev.Lattice) : v.val k 2 = 0 := by
  have zero (j : Sobolev.Lattice) : right v j = 0 := by
    obtain ⟨a,b,c⟩ := j
    simp only [right]
    split
    · next h => obtain ⟨rfl,rfl⟩ := h; exact quiet b
    · rfl
  rw [h.split,zero,zero,star_zero,add_zero]

private theorem full_formula (h : Shape v) (x y z : ℝ) :
    velocity v.val 2 ![x,y,z] = phase x * envelope v y + star (phase x * envelope v y) := by
  let p : Point := ![x,y,z]
  let f := fun k => character k p * right v k
  have abs : Summable f := absolute (right_sum v) p
  have conj : Summable (fun k => star (f (-k))) :=
    (abs.comp_injective (Equiv.neg Sobolev.Lattice).injective).star
  have eq (k) : character k p * v.val k 2 = f k + star (f (-k)) := by
    rw [h.split k,mul_add]
    simp [f,character_neg,mul_comm]
  change (∑' k, character k p * v.val k 2) = _
  rw [tsum_congr eq, abs.tsum_add conj, ← tsum_star,
    show (∑' k, f (-k)) = ∑' k, f k from (Equiv.neg Sobolev.Lattice).tsum_eq f]
  change series (right v) ![x,y,z] + star (series (right v) ![x,y,z]) = _
  rw [right_formula]

/-- Vertical speed at any height in the plane where the horizontal
push is maximal. -/
theorem Shape.at_zero (h : Shape v) (x z : ℝ) :
    (velocity v.val 2 ![x,0,z]).re =
      2 * (Complex.exp ((x:ℂ) * Complex.I) * ∑' j : ℤ, row v j).re := by
  rw [full_formula h]
  simp [phase,envelope,show Complex.I * (x:ℂ) = x * Complex.I by ring,two_mul]

private theorem envelope_detect (all : ∀ r, envelope v r = 0) (m : ℤ) : row v m = 0 := by
  have e := TorusExtraction.extract _ (right_sum v) (key m)
  simp_rw [TorusExtraction.point,right_formula,all,mul_zero] at e
  simpa [Interpretation.fourierCoeff,Interpretation.mean1,right,row,key] using e.symm

private theorem Shape.reverse (h : Shape v) (r : ℝ) :
    envelope v (-r) = envelope v r := by
  have e (m : ℤ) : phase (m * -r) * row v m = phase ((-m:ℤ)*r) * row v (-m) := by
    rw [h.even m,Int.cast_neg,mul_neg,neg_mul]
  exact (tsum_congr e).trans ((Equiv.neg ℤ).tsum_eq (fun m => phase (m*r) * row v m))

private theorem Shape.flip (h : Shape v) (r : ℝ) :
    envelope v (π-r) = star (envelope v r) := by
  rw [envelope,envelope,tsum_star]
  refine tsum_congr fun m => ?_
  have p : (-1:ℂ)^m * row v m = star (row v m) := by
    have e : (-1:ℂ)^m * (-1:ℂ)^m = 1 := by rw [← mul_zpow]; simp
    nth_rw 1 [h.parity m]
    rw [← mul_assoc,e,one_mul]
  rw [phase_shift,star_mul,← p]
  ring

private def sample (v : State) (d r : ℝ) : ℂ := phase (r + d * cos r) * envelope v r

private theorem sample_period (v : State) (d : ℝ) :
    Function.Periodic (sample v d) (2*π) := by
  intro r
  have a : r+2*π + d * cos (r+2*π) = r + d * cos r + 2*π := by
    rw [cos_add_two_pi]
    ring
  have b : envelope v (r+2*π) = envelope v r := by
    apply tsum_congr
    intro m
    simp only [mul_add,phase_add]
    rw [show phase (m*(2*π)) = 1 by
      rw [phase, show Complex.I * (((m:ℝ) * (2*π):ℝ):ℂ) = (m:ℂ)*(2*π*Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I],mul_one]
  rw [sample,a,b,phase_add,show phase (2*π) = 1 by
    simp [phase,mul_comm Complex.I,Complex.exp_two_pi_mul_I],mul_one]
  rfl

private theorem Shape.mirror (h : Shape v) (d r : ℝ) :
    sample v d (π-r) = -star (sample v d r) := by
  have e : π-r + d * cos (π-r) = π + -(r + d * cos r) := by
    rw [cos_pi_sub]
    ring
  rw [sample,e,phase_add,phase_neg,h.flip,sample,star_mul,
    show phase π = -1 by simp [phase,mul_comm Complex.I,Complex.exp_pi_mul_I]]
  ring

/-- If both opposite labels read zero at the instant, they determine the
whole complex amplitude there except at isolated alignments. -/
private theorem Shape.pair (h : Shape v) {d r : ℝ}
    (first : (sample v d r).re = 0) (second : (sample v d (-r)).re = 0) :
    sin (2*r) = 0 ∨ envelope v r = 0 := by
  have e : sample v d r = phase (2*r) * sample v d (-r) := by
    have x : r + d * cos r = 2*r + (-r + d * cos (-r)) := by
      rw [cos_neg]
      ring
    rw [sample, x, phase_add, sample, h.reverse, mul_assoc]
  have im : (phase (2*r)).im = sin (2*r) := by simp [phase,Complex.exp_im]
  rw [e, Complex.mul_re, second, im, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at first
  refine first.imp_right fun hzero => ?_
  have all : sample v d (-r) = 0 := Complex.ext second hzero
  rw [sample,h.reverse,mul_eq_zero] at all
  exact all.resolve_left (Complex.exp_ne_zero _)

private theorem Shape.detect (h : Shape v) (d : ℝ) (hit : ∃ m, row v m ≠ 0) :
    ∃ r ∈ Icc (-π/2) (3*π/2), (sample v d r).re ≠ 0 := by
  by_contra! quiet
  have all (r : ℝ) : (sample v d r).re = 0 := by
    obtain ⟨y,hy,eq⟩ := (sample_period v d).exists_mem_Ico (by positivity) r (-π/2)
    rw [eq]
    exact quiet y ⟨hy.1,by linarith only [hy.2]⟩
  have zero (r : ℝ) : envelope v r = 0 := by
    by_contra nz
    have sinzero (x : ℝ) (ne : envelope v x ≠ 0) : sin (2*x) = 0 :=
      (h.pair (all x) (all (-x))).resolve_right ne
    have d := ((hasDerivAt_id' r).const_mul 2).sin
    have d' : HasDerivAt (fun x => sin (2*x)) (0 : ℝ) r := by
      apply (hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [(envelope_cont v).continuousAt.eventually_ne nz] with x hx using sinzero x hx
    have cr := d.unique d'
    have sq := sin_sq_add_cos_sq (2*r)
    rw [sinzero r nz] at sq
    nlinarith
  obtain ⟨m,ne⟩ := hit
  exact ne (envelope_detect zero m)

/-- Allow any horizontal displacement and any heights on the transported
diagonal. The rising label works for all height assignments at once. -/
theorem Shape.opposite (h : Shape v) (d : ℝ) (hit : ∃ m, row v m ≠ 0) :
    ∃ r ∈ Icc (-π/2) (3*π/2), π-r ∈ Icc (-π/2) (3*π/2) ∧
      ∀ z w : ℝ, 0 < (velocity v.val 2 ![r + d*cos r,r,z]).re ∧
        (velocity v.val 2 ![π-r + d*cos (π-r),π-r,w]).re =
          -(velocity v.val 2 ![r + d*cos r,r,z]).re := by
  have read (r z : ℝ) :
      (velocity v.val 2 ![r + d*cos r,r,z]).re = 2 * (sample v d r).re := by
    rw [full_formula h]
    simp [sample,two_mul]
  obtain ⟨r,hr,ne⟩ := h.detect d hit
  have rev : π-r ∈ Icc (-π/2) (3*π/2) :=
    ⟨by linarith [hr.2],by linarith [hr.1]⟩
  rcases lt_or_gt_of_ne ne with neg|pos
  · refine ⟨π-r,rev,by rwa [sub_sub_cancel],fun z w => ?_⟩
    rw [read,read,sub_sub_cancel,h.mirror d r]
    simp
    linarith
  refine ⟨r,hr,rev,fun z w => ?_⟩
  rw [read,read,h.mirror]
  simp [pos]

variable {u : ℝ → State} {t : ℝ}

private theorem on_line (h : Shape (u t)) (r : ℝ) :
    (velocity (u t).val 2 (blue u r t)).re = 2 * (sample (u t) (4*(1-exp (1/2-t))) r).re := by
  rw [blue,full_formula h]
  simp [sample,two_mul,horizontal]

/-- At the original trough all transverse phases are one. Only the
common longitudinal phase remains when evaluating the Fourier sum. -/
theorem blue_trough (h : Shape (u t)) :
    (velocity (u t).val 2 (blue u 0 t)).re =
      2 * (Complex.exp (Complex.I * (horizontal 0 t : ℂ)) * ∑' m, row (u t) m).re := by
  rw [on_line h]
  simp [sample,envelope,phase,horizontal]

theorem summable_rows (v : State) : Summable (fun m => ‖row v m‖) :=
  (sum_component v 2).comp_injective key_injective

/-- Mirror labels sample opposite vertical velocities whenever the
vertical field has the symmetries of the two-thread experiment. -/
theorem blue_mirror (h : Shape (u t)) (r : ℝ) :
    (velocity (u t).val 2 (blue u (π-r) t)).re = -(velocity (u t).val 2 (blue u r t)).re := by
  rw [on_line h, on_line h, h.mirror]
  simp

/-- A nonzero vertical wave reaches the actual material line. Within
the chosen lift there is a rising label and a reflected label falling
at the same speed. No height measurement is needed. -/
theorem blue_opposite (h : Shape (u t)) (hit : ∃ m, row (u t) m ≠ 0) :
    ∃ r ∈ Icc (-π/2) (3*π/2), π-r ∈ Icc (-π/2) (3*π/2) ∧
      0 < (velocity (u t).val 2 (blue u r t)).re ∧
      (velocity (u t).val 2 (blue u (π-r) t)).re = -(velocity (u t).val 2 (blue u r t)).re := by
  obtain ⟨r,hr,rev,read⟩ := h.opposite (4*(1-exp (1/2-t))) hit
  exact ⟨r,hr,rev,read (blue u r t 2) (blue u (π-r) t 2)⟩

end
end APulso.Thread
