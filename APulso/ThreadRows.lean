import APulso.Clamped
import APulso.RowSilence

/-! Signed detection by the central row after a kick of four.
The same estimate serves every nonnegative profile on that suffix.
The proof uses the real row at zero and the symmetric imaginary row
at one. Neither a truncation nor a small-amplitude expansion is needed. -/

namespace APulso.Nine.RowSystem
open Toromi Toromi.Sobolev Toromi.PeriodicStability Set Real
noncomputable section

variable {z : ℤ → ℝ → ℂ} {a : ℝ → ℝ} {s H t : ℝ}

private def p (s t : ℝ) := exp (-(t-s))
private def e (s t : ℝ) := exp (t-s)

private theorem pe (s t : ℝ) : p s t * e s t = 1 := by
  rw [p, e, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne']

private theorem p_le (h : s ≤ t) : |p s t| ≤ 1 := by
  rw [p, abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (by linarith)

private theorem e_deriv (s t : ℝ) : HasDerivAt (e s) (e s t) t := by
  unfold e
  simpa using (((hasDerivAt_id' t).sub_const s).exp)

private def mode (z : ℤ → ℝ → ℂ) (m : ℤ) (t : ℝ) : ℝ :=
  if m % 2 = 0 then ((z m t).re + (z (-m) t).re) / 2
  else ((z m t).im + (z (-m) t).im) / 2

private theorem mode_cont (hz : RowSystem z a 4 s H) (m : ℤ) :
    ContinuousOn (mode z m) (Icc s H) := by
  unfold mode
  split_ifs
  · exact ((Complex.continuous_re.comp_continuousOn (hz.cont m)).add
      (Complex.continuous_re.comp_continuousOn (hz.cont (-m)))).div_const _
  exact ((Complex.continuous_im.comp_continuousOn (hz.cont m)).add
    (Complex.continuous_im.comp_continuousOn (hz.cont (-m)))).div_const _

private theorem mode_init (hz : RowSystem z a 4 s H) (m : ℤ) : mode z m s = 0 := by
  simp [mode,hz.init]

private theorem mode_bound (hz : RowSystem z a 4 s H) :
    ∃ b, ∀ m, ∀ t ∈ Icc s H, |mode z m t| ≤ b := by
  obtain ⟨b,u⟩ := hz.bounded
  refine ⟨b,fun m t ht => ?_⟩
  have pair {x y : ℝ} (hx : |x| ≤ b) (hy : |y| ≤ b) : |(x+y)/2| ≤ b := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_add_le x y]
  unfold mode
  split
  · exact pair ((Complex.abs_re_le_norm _).trans (u _ t ht))
      ((Complex.abs_re_le_norm _).trans (u _ t ht))
  exact pair ((Complex.abs_im_le_norm _).trans (u _ t ht))
    ((Complex.abs_im_le_norm _).trans (u _ t ht))

private theorem rate (m : ℤ) : length (key m)^2 = 1 + (m:ℝ)^2 := by
  simp [key,length,vector,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]

private theorem center (hz : RowSystem z a 4 s H) (ht : t ∈ Ico s H) :
    HasDerivWithinAt (mode z 0)
      (-mode z 0 t + 4*p s t * mode z 1 t) (Ici t) t := by
  have d := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hz.law 0 t ht)
  simp only [Function.comp_def, Complex.reCLM_apply] at d
  have eq : mode z 0 = fun t => (z 0 t).re := by
    funext t
    norm_num [mode]
  rw [eq]
  apply d.congr_deriv
  norm_num [rate, feed, direction, speed, mode, p, Complex.real_smul,-Complex.ofReal_exp]
  ring

private def forcing (z : ℤ → ℝ → ℂ) (a : ℝ → ℝ) (s : ℝ) (m : ℤ) (t : ℝ) :=
  -(1+(m:ℝ)^2)*mode z m t +
  (if m % 2 = 0 then 2 else -2) * p s t * (mode z (m-1) t + mode z (m+1) t) -
  (if m = 1 then p s t * a t / 4 else 0)

private theorem outer (hz : RowSystem z a 4 s H) {m : ℤ} (hm : 1 ≤ m) (ht : t ∈ Ico s H) :
    HasDerivWithinAt (mode z m) (forcing z a s m t) (Ici t) t := by
  have dir : direction m = (if m = 1 then -Complex.I else 0) := by simp [direction,show m ≠ -1 by omega]
  have dir' : direction (-m) = (if m = 1 then -Complex.I else 0) := by
    simp [direction,show -m ≠ 1 by omega]
  have eq : -m-1 = -(m+1) := by omega
  have eq' : -m+1 = -(m-1) := by omega
  by_cases h : m % 2 = 0
  · have dl := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hz.law m t ht)
    have dr := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hz.law (-m) t ht)
    unfold mode
    simp only [if_pos h]
    apply ((dl.add dr).div_const 2).congr_deriv
    simp [forcing,mode,h,show (m-1)%2 ≠ 0 by omega,show (m+1)%2 ≠ 0 by omega,
      rate,feed,dir,dir',show m ≠ 1 by omega,speed,p,Complex.real_smul,eq,eq',-Complex.ofReal_exp,-Complex.ofReal_pow]
    ring
  have dl := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t (hz.law m t ht)
  have dr := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t (hz.law (-m) t ht)
  unfold mode
  simp only [if_neg h]
  apply ((dl.add dr).div_const 2).congr_deriv
  simp only [dir,dir']
  by_cases j : m = 1 <;>
    simp [forcing,mode,h,show (m-1)%2 = 0 by omega,show (m+1)%2 = 0 by omega,
      rate,feed,j,speed,p,input,Complex.real_smul,eq,eq',-Complex.ofReal_exp,-Complex.ofReal_pow] <;> ring

-- Rescaled central row, its slope and its acceleration.
private def F (z : ℤ → ℝ → ℂ) (s t : ℝ) := -(e s t)^2 * mode z 0 t / 4
private def D (z : ℤ → ℝ → ℂ) (s t : ℝ) := F z s t - e s t * mode z 1 t
private def A (z : ℤ → ℝ → ℂ) (a : ℝ → ℝ) (s t : ℝ) :=
  (1 - 8*p s t^2) * F z s t + 2*mode z 2 t + a t/4

private theorem recover (z : ℤ → ℝ → ℂ) (s t : ℝ) :
    mode z 0 t = -4*p s t^2 * F z s t := by
  unfold F
  linear_combination -(p s t * e s t + 1) * mode z 0 t * pe s t

private theorem Fc (hz : RowSystem z a 4 s H) : ContinuousOn (F z s) (Icc s H) :=
  ((ContinuousOn.neg (ContinuousOn.pow
    (show ContinuousOn (e s) (Icc s H) by unfold e; fun_prop) 2)).mul
    (mode_cont hz 0)).div_const 4

private theorem Dc (hz : RowSystem z a 4 s H) : ContinuousOn (D z s) (Icc s H) :=
  (Fc hz).sub (ContinuousOn.mul (by unfold e; fun_prop) (mode_cont hz 1))

private theorem dF (hz : RowSystem z a 4 s H) (t : ℝ) (ht : t ∈ Ico s H) :
    HasDerivWithinAt (F z s) (D z s t) (Ici t) t := by
  have d := ((e_deriv s t).fun_pow 2).neg.hasDerivWithinAt (s := Ici t)
  apply ((d.mul (center hz ht)).div_const 4).congr_deriv
  simp only [D,F,Nat.cast_ofNat,Nat.reduceSub,Pi.neg_apply]
  linear_combination -(e s t * mode z 1 t) * pe s t

private theorem dD (hz : RowSystem z a 4 s H) (t : ℝ) (ht : t ∈ Ico s H) :
    HasDerivWithinAt (D z s) (A z a s t) (Ici t) t := by
  have d := (e_deriv s t).hasDerivWithinAt.mul (outer hz (show (1:ℤ) ≤ 1 by decide) ht)
  apply ((dF hz t ht).sub d).congr_deriv
  norm_num [D,A,forcing]
  rw [recover z s t]
  linear_combination (2*(-4*p s t^2 * F z s t + mode z 2 t) + a t/4) * pe s t

-- The combination cancels the first neighbor exactly. This lets the
-- tail be estimated using F alone, without a bound on its slope.
private def aux (z : ℤ → ℝ → ℂ) (t : ℝ) := mode z 2 t - mode z 0 t/2

private theorem aux_law (hz : RowSystem z a 4 s H) (t : ℝ) (ht : t ∈ Ico s H) :
    HasDerivWithinAt (aux z)
      (-5*aux z t - 2*mode z 0 t + 2*p s t*mode z 3 t) (Ici t) t := by
  apply ((outer hz (show (1:ℤ) ≤ 2 by decide) ht).sub ((center hz ht).div_const 2)).congr_deriv
  norm_num [forcing, aux]
  ring

private theorem central_bound {M : ℝ} (ht : s ≤ t) (cap : |F z s t| ≤ M) :
    |mode z 0 t| ≤ 4*M := by
  rw [recover z s t, abs_mul, abs_mul, abs_pow]
  have w := pow_le_pow_left₀ (abs_nonneg _) (p_le ht) 2
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left w (abs_nonneg _)) (abs_nonneg _)).trans
  norm_num
  linarith

private theorem tail_bound (hz : RowSystem z a 4 s H) (st : s ≤ H) {M : ℝ}
    (nn : 0 ≤ M) (cap : ∀ t ∈ Icc s H, |F z s t| ≤ M) :
    ∀ t ∈ Icc s H, |mode z 2 t| ≤ 6*M := by
  let S := {y : ℝ | ∃ m : ℤ, 2 ≤ m ∧ ∃ t ∈ Icc s H, |mode z m t| = y}
  let Y := sSup S
  have ne : S.Nonempty := ⟨_,2,le_rfl,s,left_mem_Icc.mpr st,rfl⟩
  have high (m : ℤ) (hm : 2 ≤ m) (x : ℝ) (hx : x ∈ Icc s H) : |mode z m x| ≤ Y := by
    apply le_csSup _ (show |mode z m x| ∈ S from ⟨m,hm,x,hx,rfl⟩)
    obtain ⟨b,hb⟩ := mode_bound hz
    refine ⟨b,?_⟩
    rintro _ ⟨i,_,y,hy,rfl⟩
    exact hb i y hy
  have ny := (abs_nonneg _).trans (high 2 le_rfl s (left_mem_Icc.mpr st))
  have lim : Y ≤ (18*M+2*Y)/5 := by
    apply csSup_le ne
    rintro _ ⟨m,hm,t,ht,rfl⟩
    rcases hm.eq_or_lt with rfl | lt
    · have small : 5 * |aux z t| ≤ 8*M+2*Y := by
        apply heat_barrier ((mode_cont hz 2).sub ((mode_cont hz 0).div_const 2))
          (aux_law hz) _ (by simp [mode_init hz]) (by norm_num) (by positivity) ht
        intro x hx
        change |-5*aux z x - 2*mode z 0 x + 2*p s x*mode z 3 x + 5*aux z x| ≤ _
        rw [show -5*aux z x - 2*mode z 0 x + 2*p s x*mode z 3 x + 5*aux z x =
          -2*mode z 0 x + 2*p s x*mode z 3 x by ring]
        have xx : x ∈ Icc s H := ⟨hx.1,hx.2.le⟩
        apply (abs_add_le _ _).trans
        rw [abs_mul,abs_mul,abs_mul]
        have q := mul_le_mul (p_le hx.1) (high 3 (by decide) x xx) (abs_nonneg _) zero_le_one
        norm_num
        linarith only [q,central_bound hx.1 (cap x xx)]
      have dec : mode z 2 t = aux z t + mode z 0 t/2 := by unfold aux; ring
      rw [dec]
      apply (abs_add_le _ _).trans
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith only [small,central_bound ht.1 (cap t ht)]
    have far : (1+(m:ℝ)^2)*|mode z m t| ≤ 4*Y := by
      apply heat_barrier (mode_cont hz m) (fun _ h => outer hz (show 1 ≤ m by omega) h)
        _ (mode_init hz m) (by positivity) (by positivity) ht
      intro x hx
      have xx : x ∈ Icc s H := ⟨hx.1,hx.2.le⟩
      rw [forcing,if_neg (by omega : m ≠ 1),sub_zero,neg_mul,neg_add_cancel_comm]
      rw [abs_mul,abs_mul,show |(if m%2 = 0 then (2:ℝ) else -2)| = 2 by split <;> norm_num]
      have w := (abs_add_le _ _).trans (add_le_add (high (m-1) (by omega) x xx)
        (high (m+1) (by omega) x xx))
      have q := mul_le_mul (p_le hx.1) w (abs_nonneg _) zero_le_one
      linarith
    have ml : (3:ℝ) ≤ m := by exact_mod_cast (by omega : (3:ℤ) ≤ m)
    have ten := pow_le_pow_left₀ (by norm_num) ml 2
    linarith only [far,nn,mul_le_mul_of_nonneg_right ten (abs_nonneg (mode z m t))]
  intro t ht
  linarith only [lim,high 2 le_rfl t ht]

private theorem right_zero {f : ℝ → ℝ} (quiet : ∀ x ∈ Ico s H, f x = 0)
    (ht : t ∈ Ico s H) : HasDerivWithinAt f 0 (Ici t) t := by
  apply (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt.congr_of_eventuallyEq _ (quiet t ht)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)]
    with x hx hx' using quiet x ⟨ht.1.trans hx,hx'⟩

private theorem prefix_bound (hz : RowSystem z a 4 s H) (pos : ∀ t ∈ Icc s H, 0 ≤ a t)
    (b : ℝ) (hb : b ∈ Icc s H) (M : ℝ) (nn : 0 ≤ M)
    (cap : ∀ t ∈ Icc s b, |F z s t| ≤ M) :
    ∀ t ∈ Ico s b, -(19*M) ≤ A z a s t := by
  have tail := tail_bound (hz.restrict hb.2) hb.1 nn cap
  intro t ht
  have ht' : t ∈ Icc s b := ⟨ht.1,ht.2.le⟩
  have gain : |1-8*p s t^2| ≤ 7 := by
    have b := pow_le_pow_left₀ (abs_nonneg _) (p_le ht.1) 2
    rw [sq_abs] at b
    rw [abs_le]
    constructor <;> nlinarith
  have v := mul_le_mul gain (cap t ht') (abs_nonneg _) (by norm_num)
  rw [← abs_mul, abs_le] at v
  unfold A
  linarith only [v.1,(abs_le.mp (tail t ht')).1,pos t ⟨ht'.1,ht'.2.trans hb.2⟩]

/-- A single signed row detects every nonnegative profile with a
positive value before the end. No terminal condition on the profile
is needed to detect the change from the original wave. -/
theorem four_negative (hz : RowSystem z a 4 s H) (st : s < H)
    (short : 19*(H-s)^2 < 8) (pos : ∀ t ∈ Icc s H, 0 ≤ a t)
    (hit : ∃ t ∈ Ico s H, 0 < a t) : (z 0 H).re < 0 := by
  have finish : 0 < F z s H := by
    by_contra! stop
    have zero := zero_of_prefix_curvature (Fc hz) (Dc hz) (dF hz) (dD hz)
      (prefix_bound hz pos) (by norm_num) st short
      (by simp [F,mode_init hz]) (by simp [D,F,mode_init hz]) stop
    have quiet (t : ℝ) (ht : t ∈ Ico s H) : F z s t = 0 := zero t ⟨ht.1,ht.2.le⟩
    have flat (t : ℝ) (ht : t ∈ Ico s H) : D z s t = 0 :=
      (uniqueDiffWithinAt_Ici t).eq_deriv (Ici t) (dF hz t ht) (right_zero quiet ht)
    obtain ⟨t,ht,positive⟩ := hit
    have acc := (uniqueDiffWithinAt_Ici t).eq_deriv (Ici t) (dD hz t ht) (right_zero flat ht)
    have dead := tail_bound hz st.le (le_refl (0:ℝ)) (by intro x hx; simp [zero x hx])
      t ⟨ht.1,ht.2.le⟩
    rw [mul_zero,abs_nonpos_iff] at dead
    rw [A,quiet t ht, dead] at acc
    linarith
  have neg : mode z 0 H < 0 := by
    rw [recover]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num)
      (pow_pos (exp_pos _) _)) finish
  norm_num [mode] at neg
  linarith

/-- The earlier three-row test follows from the central sign alone. -/
theorem four_detect (hz : RowSystem z a 4 s H) (st : s < H) (short : H-s ≤ 1/2)
    (pos : ∀ t ∈ Icc s H, 0 ≤ a t) (hit : ∃ t ∈ Ico s H, 0 < a t) :
    z 0 H ≠ 0 ∨ z 1 H ≠ 0 ∨ z (-1) H ≠ 0 := by
  have neg := hz.four_negative st (by
    linarith [pow_le_pow_left₀ (sub_nonneg.mpr st.le) short 2]) pos hit
  exact .inl (fun h => by simp [h] at neg)

end
end APulso.Nine.RowSystem
