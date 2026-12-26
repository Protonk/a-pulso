import APulso.RowFit
import APulso.SineWindow

/-! The real half-line system behind the sine measurement. Its columns
are full currents. The restriction to nonnegative indices uses the
reflection symmetry and the measurement takes the imaginary part. -/

namespace APulso.Slice.Exact
open Set Filter Real Current Late
open scoped Topology
noncomputable section

abbrev Field := ℤ → ℝ → ℂ

variable {r : ℝ} {z : Field}

def traceRows (z : Field) : Trace := fun i t => (z i t).im

def rates (hr : r ≠ 0) : Rates where
  lower i t := if i = 0 then 0 else r * exp (-t)
  diagonal i _ := -(1+(i:ℝ)^2)
  upper i t := if i = 0 then -2*r * exp (-t) else -r * exp (-t)
  coupled i t _ := by split <;> exact mul_ne_zero (by simp [hr]) (exp_pos _).ne'

structure Column (r : ℝ) (k : ℕ) (z : Field) : Prop where
  flow : Current z (sineWind r) 1
  symm : OddSines (fun j => z j 0)
  initial : ∀ i : ℕ, z i 0 = if i = k then Complex.I else 0

private theorem interior {f g : ℝ → ℂ} (cf : ContinuousOn f (Ici 0))
    (cg : ContinuousOn g (Ici 0))
    (law : ∀ t, 0 ≤ t → HasDerivWithinAt f (g t) (Ici t) t)
    {t : ℝ} (ht : 0 < t) : HasDerivAt f (g t) t := by
  have int {x : ℝ} (hx : 0 ≤ x) : IntervalIntegrable g MeasureTheory.volume 0 x :=
    (cg.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx
  have eq (x : ℝ) (hx : 0 ≤ x) : (∫ u in 0..x, g u) = f x - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx
      (cf.mono Icc_subset_Ici_self) (fun u hu => (law u hu.1.le).Ioi_of_Ici) (int hx)
  have inner := cg.mono Ioi_subset_Ici_self
  have d := intervalIntegral.integral_hasDerivAt_right (int ht.le)
    (inner.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (inner.continuousAt (isOpen_Ioi.mem_nhds ht))
  apply (d.add_const (f 0)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with x hx using by rw [eq x hx.le,sub_add_cancel]

theorem evolves (hr : r ≠ 0) (hz : Current z (sineWind r) 1)
    (s : OddSines (fun j => z j 0)) : Evolves (rates hr) (traceRows z) := by
  refine ⟨fun i => Complex.continuous_im.comp_continuousOn (hz.cont i),fun i t ht => ?_⟩
  let w (a : ℝ) := -(1+((i:ℤ):ℂ)^2)* z i a +
    (r:ℂ) * damp 1 a * (z (i-1:ℤ) a - z (i+1:ℤ) a)
  have c : ContinuousOn w (Ici 0) :=
    (continuousOn_const.mul (hz.cont i)).add
      ((show Continuous (fun a => (r:ℂ) * damp 1 a) by unfold damp; fun_prop).continuousOn.mul
        ((hz.cont _).sub (hz.cont _)))
  have d := interior (hz.cont i) c (fun _ hs => hz.sine_law i hs) ht
  apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t d).congr_deriv
  change (w t).im = _
  have eq : - (1 + ((i:ℤ):ℂ)^2) = ((-(1 + (i:ℝ)^2) : ℝ) : ℂ) := by push_cast; rfl
  unfold w
  rw [eq]
  simp only [damp,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.add_im,Complex.sub_im,zero_mul,mul_zero,add_zero,sub_zero,neg_mul,one_mul]
  cases i with
  | zero =>
    have flip : z (-1) t = -z 1 t := by
      simpa using hz.reflect_at s.reflect ht.le 1
    simp [rates,traceRows,flip]
    ring
  | succ i =>
    simp [rates,traceRows]
    ring

end
end APulso.Slice.Exact
