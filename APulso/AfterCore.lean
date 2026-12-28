import APulso.AfterRows
import APulso.HelpBalance

/-! Only one real component of the symmetrised rows is needed to keep
the central row away from zero. Truncate its squared norm at a free
index, absorb the boundary term in the last row's heat loss and let
the index tend to infinity. -/

namespace APulso.Interference.Cosine.Contact
open Toromi Toromi.Sobolev Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Lifetime Toromi.PeriodicStability APulso.Slice Set Real Filter Topology
open Complex (I)
noncomputable section

namespace Core

private abbrev c := (Profile.core 1).z
private abbrev y := scaled (pair c)
private def x (n : ℕ) (t : ℝ) := (I^n * y n t).re / 2

variable {T t : ℝ}

private theorem law (h : 0 ≤ T) : Chain (pair c) 1 1 2 T :=
  ((Profile.core 1).gap.law ((Profile.core 1).live h)).paired

private theorem bounded (h : 0 ≤ T) : ∃ M, 0 ≤ M ∧
    ∀ n, ∀ t ∈ Icc 0 T, |x n t| ≤ M := by
  let p := Profile.core 1
  let W (t) := wiener (p.coast t).val
  have cont : ContinuousOn W (Icc 0 T) :=
    (path_masses (Arc.of_coast (p.live h)).regular
      (fun t _ => (p.coast t).property.1.1) (fun _ _ _ => rfl)).2.1
  obtain ⟨r,_,big⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h) cont
  have b (j : ℤ) (t : ℝ) (ht : t ∈ Icc 0 T) : ‖c j t‖ ≤ W r :=
    (trace_bound p.state j t).trans (big ht)
  have nn := (norm_nonneg _).trans (b 0 0 (left_mem_Icc.mpr h))
  refine ⟨exp T * W r,by positivity,?_⟩
  intro n s hs
  rw [x,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul,y,scaled_eq,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,mul_assoc]
  exact mul_le_mul (exp_le_exp.mpr hs.2) ((norm_add_le ..).trans
    (by rw [mul_two]; exact add_le_add (b _ _ hs) (b _ _ hs))) (norm_nonneg _) (exp_pos _).le

private theorem x_cont (h : 0 ≤ T) (n) : ContinuousOn (x n) (Icc 0 T) :=
  (Complex.continuous_re.comp_continuousOn
    ((scaled_cont (law h) n).const_mul (I^n))).div_const _

private theorem x_zero (t) : x 0 t = (scaled c 0 t).re := by
  simp [x,y,scaled_eq,pair]
  ring

private theorem zero_rate (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (x 0) (-2 * exp (-t) * x 1 t) (Ici t) t := by
  have d := scaled_rate (law (ht.1.trans ht.2.le)) 0 ht
  apply ((Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t
    (d.const_mul (I^0))).div_const 2).congr_deriv
  have sym : y (-1) t = y 1 t := by simp [y,scaled_eq,pair,add_comm]
  rw [Complex.reCLM_apply,Int.cast_zero]
  change (I^0 * (-((0:ℂ)^2) * y 0 t +
    -I * (exp (-t) : ℂ) * (y (0-1) t + y (0+1) t))).re / 2 = _
  norm_num [sym,x,Complex.mul_re,Complex.mul_im, -Complex.ofReal_exp]
  ring

private theorem step_rate (n : ℕ) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (x (n+1))
      (-((n:ℝ)+1)^2 * x (n+1) t + exp (-t) * (x n t - x (n+2) t)) (Ici t) t := by
  have d := scaled_rate (law (ht.1.trans ht.2.le)) (n+1) ht
  apply ((Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t
    (d.const_mul (I^(n+1)))).div_const 2).congr_deriv
  have eq (a b c : ℂ) : I^(n+1) * (-(((n:ℂ)+1)^2) * b +
      -I * (exp (-t) : ℂ) * (a+c)) =
      -(((n:ℂ)+1)^2) * (I^(n+1)*b) + (exp (-t) : ℂ) * (I^n*a - I^(n+2)*c) := by
    rw [pow_add I n 2,Complex.I_sq,pow_succ]
    linear_combination -I^n * (exp (-t) : ℂ) * (a+c) * Complex.I_sq
  change (I^(n+1) * (-((((n:ℤ)+1:ℤ):ℂ)^2) * y (n+1) t +
    -I * (exp (-t) : ℂ) * (y (n+1-1) t + y (n+1+1) t))).re / 2 = _
  simp only [add_sub_cancel_right,Int.cast_add,Int.cast_natCast,Int.cast_one,eq,x,
    Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,show (n:ℤ)+1+1=n+2 by omega]
  rw [show ((n:ℂ)+1)^2 = ((((n:ℝ)+1)^2:ℝ):ℂ) by push_cast; rfl]
  simp only [Complex.add_re,Complex.sub_re,neg_mul,Complex.neg_re,Complex.re_ofReal_mul]
  ring

private def total : ℕ → ℝ → ℝ
  | 0,t => x 0 t ^ 2
  | n+1,t => total n t + 2 * x (n+1) t ^ 2

private def loss : ℕ → ℝ → ℝ
  | 0,_ => 0
  | n+1,t => loss n t + ((n:ℝ)+1)^2 * x (n+1) t ^ 2

private theorem loss_nn (n : ℕ) (t : ℝ) : 0 ≤ loss n t := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg ih (by positivity)

private theorem total_cont (h : 0 ≤ T) (n : ℕ) : ContinuousOn (total n) (Icc 0 T) := by
  induction n with
  | zero => exact (x_cont h 0).pow 2
  | succ n ih => exact ih.add (((x_cont h (n+1)).pow 2).const_mul 2)

private theorem total_rate (n : ℕ) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (total n)
      (-4 * loss n t - 4 * exp (-t) * x n t * x (n+1) t) (Ici t) t := by
  induction n with
  | zero =>
    apply ((zero_rate ht).fun_pow 2).congr_deriv
    norm_num [loss]
    ring
  | succ n ih =>
    apply (ih.add (((step_rate n ht).fun_pow 2).const_mul 2)).congr_deriv
    norm_num [loss]
    ring

private theorem x_tail (n : ℕ) (hn : 2 ≤ n) : x n 0 = 0 := by
  by_cases hn' : n = 2
  · subst n
    norm_num [x,y,scaled,layer_zero,pair,c,Profile.start,Profile.core,Complex.mul_re,Complex.mul_im]
  have off (j : ℤ) (hj : 2 < j.natAbs) : (Profile.core 1).c j = 0 :=
    (Profile.core 1).off _ hj
  simp [x,y,scaled,layer_zero,pair,c,Profile.start,
    off (n:ℤ) (by omega),off (-(n:ℤ)) (by omega)]

private theorem start : x 0 0 = 1 ∧ x 1 0 = -1/2 := by
  norm_num [x,y,scaled,layer_zero,pair,c,Profile.start,Profile.core,Complex.mul_re,Complex.mul_im]

private theorem total_start (n : ℕ) : total (n+1) 0 = 3/2 := by
  induction n with
  | zero => norm_num [total,start.1,start.2]
  | succ n ih => rw [total,ih,x_tail (n+2) (by omega)]; ring

private theorem inside (n : ℕ) :
    x 0 t ^ 2 + 2 * x 2 t ^ 2 ≤ total (n+2) t := by
  induction n with
  | zero =>
    norm_num [total]
    linarith [sq_nonneg (x 1 t)]
  | succ n ih =>
    rw [total]
    exact ih.trans (le_add_of_nonneg_right (by positivity))

private theorem leakage {M : ℝ} (B : ∀ n, ∀ t ∈ Icc 0 T, |x n t| ≤ M)
    (n : ℕ) (ht : t ∈ Ico 0 T) :
    -4 * loss (n+1) t - 4 * exp (-t) * x (n+1) t * x (n+2) t ≤
      M^2 / ((n:ℝ)+1)^2 := by
  have edge : |exp (-t) * x (n+2) t| ≤ M := by
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr ht.1))).trans
      (B _ _ ⟨ht.1,ht.2.le⟩)
  have sq := sq_le_sq.mpr (edge.trans (le_abs_self _))
  rw [loss,le_div_iff₀ (by positivity)]
  linarith only [sq,sq_nonneg (2 * ((n:ℝ)+1)^2 * x (n+1) t + exp (-t) * x (n+2) t),
    mul_nonneg (loss_nn n t) (sq_nonneg ((n:ℝ)+1))]

private theorem finite_bound {M : ℝ} (B : ∀ n, ∀ t ∈ Icc 0 T, |x n t| ≤ M)
    (h : 0 ≤ T) (n : ℕ) :
    total (n+1) T ≤ 3/2 + M^2 / ((n:ℝ)+1)^2 * T := by
  let d := M^2 / ((n:ℝ)+1)^2
  apply image_le_of_deriv_right_le_deriv_boundary (total_cont h (n+1))
    (fun _ ht => total_rate (n+1) ht)
    (B := fun u => 3/2 + d * u) (B' := fun _ => d) _ (by fun_prop)
    (fun u _ => ?_) (fun _ ht => leakage B n ht) (right_mem_Icc.mpr h)
  · simp [total_start]
  simpa using (((hasDerivAt_id' _).const_mul d).const_add (3/2)).hasDerivWithinAt

private theorem estimate (h : 0 ≤ T) : x 0 T - x 2 T ≤ 3/2 := by
  obtain ⟨M,_,cap⟩ := bounded h
  have tend : Tendsto (fun n : ℕ => ((n:ℝ)+1+1)^2) atTop atTop :=
    (tendsto_pow_atTop (n := 2) (by decide)).comp
      (tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ (n:ℝ)+1+1 by linarith)
        tendsto_natCast_atTop_atTop)
  have decay := (tendsto_const_nhds (x := (3/2:ℝ))).add
    (((tendsto_const_nhds (x := M^2)).div_atTop tend).mul_const T)
  rw [zero_mul,add_zero] at decay
  have b : x 0 T^2 + 2*x 2 T^2 ≤ 3/2 := by
    apply ge_of_tendsto decay
    filter_upwards with n
    simpa using (inside n).trans (finite_bound cap h (n+1))
  nlinarith only [b,sq_nonneg (x 0 T + 2*x 2 T)]

private theorem first (h : 0 ≤ T) : exp T * x 1 T ≤ -1/2 + 3/2 * T := by
  have d (s : ℝ) (hs : s ∈ Ico 0 T) :
      HasDerivWithinAt (fun t => exp t * x 1 t) (x 0 s - x 2 s) (Ici s) s := by
    apply ((hasDerivAt_exp s).hasDerivWithinAt.mul (step_rate 0 hs)).congr_deriv
    norm_num [exp_neg]
    field_simp
    ring
  apply image_le_of_deriv_right_le_deriv_boundary
    (continuous_exp.continuousOn.mul (x_cont h 1)) d
    (B := fun t => -1/2 + 3/2 * t) (B' := fun _ => 3/2) _ (by fun_prop)
    (fun t _ => ?_) (fun _ ht => estimate ht.1) (right_mem_Icc.mpr h)
  · simp [start.2]
  simpa using (((hasDerivAt_id' _).const_mul (3/2:ℝ)).const_add (-1/2)).hasDerivWithinAt

/-- The central component retains at least three quarters of its
initial real amplitude after removing the common heat factor. -/
theorem lower (h : 0 ≤ T) : 3/4 ≤ (scaled (Profile.core 1).z 0 T).re := by
  let b := fun s => -(3/4 + (1+6*s)/4 * exp (-s)^2)
  have d (s : ℝ) : HasDerivAt b ((3*s-1)*exp (-s)^2) s := by
    have ds := hasDerivAt_id' s
    apply ((((((ds.const_mul 6).const_add 1).div_const 4).mul
      (ds.neg.exp.fun_pow 2)).const_add (3/4)).neg).congr_deriv
    simp only [Pi.neg_apply]
    norm_num
    ring
  have cmp (s : ℝ) (hs : s ∈ Ico 0 T) :
      -(-2 * exp (-s) * x 1 s) ≤ (3*s-1)*exp (-s)^2 := by
    have a := mul_le_mul_of_nonneg_left (first hs.1) (sq_nonneg (exp (-s)))
    have eq : exp (-s)^2 * (exp s * x 1 s) = exp (-s) * x 1 s := by
      rw [sq,mul_assoc,← mul_assoc (exp (-s)) (exp s),← exp_add,neg_add_cancel,exp_zero,one_mul]
    rw [eq] at a
    linarith only [a]
  have w := image_le_of_deriv_right_le_deriv_boundary (x_cont h 0).neg
    (fun _ ht => (zero_rate ht).neg) (B := b) (B' := fun s => (3*s-1)*exp (-s)^2)
    (by norm_num [b,start.1]) (by unfold b; fun_prop)
    (fun _ _ => (d _).hasDerivWithinAt) cmp (right_mem_Icc.mpr h)
  change -x 0 T ≤ -(3/4 + (1+6*T)/4 * exp (-T)^2) at w
  rw [x_zero] at w
  change 3/4 ≤ (scaled c 0 T).re
  exact (le_add_of_nonneg_right (by positivity)).trans (neg_le_neg_iff.mp w)

end Core
end
end APulso.Interference.Cosine.Contact
