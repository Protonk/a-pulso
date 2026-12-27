import APulso.EraseSystem
import APulso.TracerPair

/-! Integrate on the actual path of the label at the origin. This
experiment starts at the push, and the height is a real lift. -/

namespace APulso.Erase
open Set Real Nine Toromi Toromi.SuccessorProcedure Toromi.TorusSeries Toromi.Sobolev
noncomputable section

def X (t : ℝ) := 4 * (1 - p t)
def phase (t : ℝ) := Complex.exp ((X t:ℂ) * Complex.I)
def tail (F : Rows) (t : ℝ) := ∑' n : ℕ, side F (n+1) t
def reading (F : Rows) (t : ℝ) :=
  2 * (phase t * ((F 0 t:ℂ) + 2 * tail F t)).re
def height (F : Rows) (t : ℝ) := ∫ x in 0..t, reading F x
def position (F : Rows) (t : ℝ) : Point := ![X t,0,height F t]

variable {d H t : ℝ} {a g b f : ℝ → ℝ} {F G : Rows} {v : ℝ → State}

theorem System.summable (h : System a g F) (t : ℝ) :
    Summable fun n => side F n t := by
  obtain ⟨b,sb,cap⟩ := h.cap
  exact .of_norm_bounded sb fun n => by rw [side_norm]; exact cap _ _

theorem System.absolute (h : System a g F) (t : ℝ) :
    Summable fun n => side F (n+1) t := (summable_nat_add_iff 1).mpr (h.summable t)

theorem System.read_cont (h : System a g F) : Continuous (reading F) := by
  have c : Continuous (F 0) := continuous_iff_continuousAt.mpr fun t => (h.central t).continuousAt
  have ct : Continuous (tail F) := by
    obtain ⟨b,sb,cap⟩ := h.cap
    refine continuous_tsum ?_ ((summable_nat_add_iff 1).mpr sb) ?_
    · intro n
      have cn := continuous_iff_continuousAt.mpr (fun t => (h.next t n).continuousAt)
      unfold side
      fun_prop
    intro n t
    rw [side_norm]
    exact cap _ _
  unfold reading phase X
  fun_prop

theorem System.read_linear (h : System a g F) (k : System b f G) (c e t : ℝ) :
    reading (Erase.combine c e F G) t = c*reading F t - e*reading G t := by
  have lt : tail (Erase.combine c e F G) t = c*tail F t - e*tail G t := by
    unfold tail
    rw [← tsum_mul_left,← tsum_mul_left,
      ← ((h.absolute t).mul_left (c:ℂ)).tsum_sub ((k.absolute t).mul_left (e:ℂ))]
    apply tsum_congr
    intro m
    unfold side Erase.combine mix
    push_cast
    ring
  unfold reading
  rw [lt]
  simp only [Erase.combine,mix,Complex.ofReal_sub,Complex.ofReal_mul,Complex.mul_re,
    Complex.add_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im,
    Complex.sub_im,Complex.add_im,Complex.re_ofNat,Complex.im_ofNat]
  ring

theorem System.height_linear (h : System a g F) (k : System b f G) (c e t : ℝ) :
    height (Erase.combine c e F G) t = c*height F t - e*height G t := by
  unfold height
  simp only [h.read_linear k]
  rw [intervalIntegral.integral_sub (f := fun x => c * reading F x) (g := fun x => e * reading G x)
    ((continuous_const.mul h.read_cont).intervalIntegrable _ _)
    ((continuous_const.mul k.read_cont).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

private theorem System.band (h : System a g F) (t : ℝ) :
    (∑' j : ℤ, both F j t) = (F 0 t:ℂ) + 2*tail F t := by
  have hn (n : ℕ) : both F (n:ℤ) t = side F n t := by simp [both]
  have hm (n : ℕ) : both F (-((n:ℤ)+1)) t = side F (n+1) t := by
    rw [both,show (-((n:ℤ)+1)).natAbs = n+1 by omega]
  rw [tsum_of_nat_of_neg_add_one (by simp_rw [hn]; exact h.summable t)
    (by simp_rw [hm]; exact h.absolute t),tsum_congr hn,tsum_congr hm,
    (h.summable t).tsum_eq_zero_add]
  simp [tail,two_mul,add_assoc,side]

theorem System.readout (h : System a g F) (hv : Transverse a g 0 H 4 v)
    (ht : t ∈ Icc 0 H) (z : ℝ) :
    (velocity (v t).val 2 ![X t,0,z]).re = reading F t := by
  have path : Transverse a g 0 t 4 v := ⟨hv.path.restrict le_rfl ht.2,hv.jump⟩
  rw [(Thread.shape path ht.1).at_zero,tsum_congr (fun j => h.rows hv j t ht),h.band]
  rfl

@[simp] theorem at_origin (F : Rows) : position F 0 = ![0,0,0] := by
  simp [position,X,p,height]

theorem System.follows (h : System a g F) (hv : Transverse a g 0 H 4 v)
    (ht : t ∈ Icc 0 H) (j : Fin 3) :
    HasDerivAt (fun u => position F u j) (velocity (v t).val j (position F t)).re t := by
  have vertical := vertical_replay hv.path hv.jump t ht
  have eq (i : Fin 3) (hh : ∀ k, ((v t).val - (carrier 4 0 t).val) k i = 0) :
      velocity (v t).val i (position F t) = velocity (carrier 4 0 t).val i (position F t) := by
    apply tsum_congr
    intro k
    have e := hh k
    rw [Pi.sub_apply,PiLp.sub_apply, sub_eq_zero] at e
    exact congrArg (_ * ·) e
  fin_cases j <;> simp only [Fin.reduceFinMk]
  · rw [eq 0 vertical.first]
    simp [position,carrier,kick,Thread.read_cosine,angle,vector,hMode,Fin.sum_univ_three,speed]
    apply (((dp t).const_sub 1).const_mul 4).congr_deriv
    simp [p]
  · rw [eq 1 vertical.second]
    simp [position,carrier,kick,Thread.read_cosine,angle,vector,hMode,Fin.sum_univ_three]
    exact hasDerivAt_const t 0
  rw [position,h.readout hv ht]
  have c := h.read_cont
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt


theorem System.terminal (h : System a g F) (hv : Transverse a g 0 H 4 v)
    (ht : t ∈ Icc 0 H) (zero : ∀ n, F n t = 0) : v t = carrier 4 0 t := by
  have path : Transverse a g 0 t 4 v := ⟨hv.path.restrict le_rfl ht.2,hv.jump⟩
  apply (Thread.terminal_tests path ht.1 (fun _ => 0)).1.mp
  intro j
  simp [h.rows hv j t ht,both,side,zero]

def lift (d : ℝ) := ∫ t in d..d+1, reading (R d) t

theorem read_off (hd : 0 ≤ d) (ht : t ∉ Ioo d (d+1)) : reading (R d) t = 0 := by
  simp [reading,tail,side,off hd ht]

theorem pulse_integral (hd : 0 ≤ d) (ht : d+1 ≤ t) {w : ℝ → ℝ}
    (c : Continuous w) (z : ∀ {x}, x ∉ Ioo d (d+1) → w x = 0) :
    (∫ b in 0..t, w b) = ∫ b in d..d+1, w b := by
  have i := c.intervalIntegrable (μ := MeasureTheory.volume)
  have empty {x y : ℝ} (xy : x ≤ y) (out : y ≤ d ∨ d+1 ≤ x) :
      (∫ b in x..y, w b) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0),intervalIntegral.integral_zero]
    rw [uIcc_of_le xy]
    intro b hb
    exact z (by simp only [mem_Icc,mem_Ioo] at *; grind)
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 d) (i d t),
    ← intervalIntegral.integral_add_adjacent_intervals (i d (d+1)) (i (d+1) t),
    empty hd (.inl le_rfl),empty ht (.inr le_rfl),zero_add,add_zero]

theorem height_late (hd : 0 ≤ d) (ht : d+1 ≤ t) : height (R d) t = lift d :=
  pulse_integral hd ht (system hd).read_cont (read_off hd)

end
end APulso.Erase
