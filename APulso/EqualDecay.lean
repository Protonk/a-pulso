import APulso.AgreementFuture
import APulso.Incoming

/-! A cosine shear preserves odd vertical data. The two terms reaching the
central row then cancel even when both are nonzero at every finite date. -/

namespace APulso.EqualDecay
open Slice Set Real
open Complex (I)
noncomputable section

variable {z : ℤ → ℝ → ℂ} {d H t M : ℝ}

/-- Reflection commutes with the cosine coupling. Apply uniqueness to the sum. -/
theorem antisymmetric (hz : Strip z (fun _ : Unit => 1) 1 d H)
    (odd : ∀ j, z (-j) 0 = -z j 0) (j : ℤ) (ht : t ∈ Icc 0 H) :
    z (-j) t = -z j t := by
  have h : Strip (pair z) (fun _ : Unit => 1) 1 d H := by
    refine ⟨fun i => (hz.cont i).add (hz.cont (-i)), ?_, ?_⟩
    · obtain ⟨B, cap⟩ := hz.bounded
      exact ⟨B+B, fun i s hs => (norm_add_le ..).trans (add_le_add (cap i s hs) (cap (-i) s hs))⟩
    intro i s hs
    apply ((hz.law i s hs).add (hz.law (-i) s hs)).congr_deriv
    simp [pair, Complex.real_smul, show -i-1 = -(i+1) by omega, show -i+1 = -(i-1) by omega]
    ring
  have e := h.silent (fun i => by simp [pair, odd]) j t ht
  exact eq_neg_of_add_eq_zero_right e

private def scale (z : ℤ → ℝ → ℂ) (j : ℤ) (s : ℝ) : ℂ := (exp (2*s) : ℂ) * z j s

private theorem law (hz : Strip z (fun _ : Unit => 1) 1 d H) (j : ℤ) (ht : t ∈ Ico 0 H) :
    HasDerivWithinAt (scale z j)
      (-(((j:ℂ)^2)-1) * scale z j t +
        -I * (d:ℂ) * (exp (-t) : ℂ) * (scale z (j-1) t + scale z (j+1) t)) (Ici t) t := by
  apply (((((hasDerivAt_id' t).const_mul 2).exp.ofReal_comp).hasDerivWithinAt).mul
    (hz.law j t ht)).congr_deriv
  simp [scale, Complex.real_smul]
  ring

private theorem continuous (hz : Strip z (fun _ : Unit => 1) 1 d H) (j : ℤ) :
    ContinuousOn (scale z j) (Icc 0 H) :=
  ContinuousOn.mul (by fun_prop) (hz.cont j)

private theorem speed (d s : ℝ) : ‖-I * (d:ℂ) * (exp (-s) : ℂ)‖ = |d| * exp (-s) := by
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]

/-- The scaled first row changes only through the scaled second row. -/
private theorem first (hz : Strip z (fun _ : Unit => 1) 1 d H)
    (zero : ∀ s ∈ Icc 0 H, z 0 s = 0)
    (cap : ∀ s ∈ Icc 0 H, ‖scale z 2 s‖ ≤ M) (ht : t ∈ Icc 0 H) :
    ‖scale z 1 t - z 1 0‖ ≤ |d| * M * (1 - exp (-t)) := by
  apply image_norm_le_of_norm_deriv_right_le_deriv_boundary
    ((continuous hz 1).sub continuousOn_const)
    (f' := fun s => -I * (d:ℂ) * (exp (-s) : ℂ) * scale z 2 s)
    (B := fun s => |d| * M * (1 - exp (-s))) (B' := fun s => |d| * M * exp (-s))
    _ (by simp [scale]) _ _ ht
  · intro s hs
    apply ((law hz 1 hs).sub_const _).congr_deriv
    norm_num [scale, zero s (Ico_subset_Icc_self hs)]
  · intro s
    simpa using (((hasDerivAt_id' s).neg.exp.const_sub 1).const_mul (|d| * M))
  intro s hs
  rw [norm_mul, speed, mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cap _ (Ico_subset_Icc_self hs)) (abs_nonneg _)) (exp_pos _).le

private theorem upper (hz : Strip z (fun _ : Unit => 1) 1 d H) (small : |d| ≤ 1)
    {j : ℤ} (hj : 2 ≤ j) (empty : z j 0 = 0) (nn : 0 ≤ M)
    (cap : ∀ s ∈ Icc 0 H, ‖scale z (j-1) s‖ + ‖scale z (j+1) s‖ ≤ 3*M)
    (ht : t ∈ Icc 0 H) : ‖scale z j t‖ ≤ M := by
  let r := (j:ℝ)^2 - 1
  let p (s : ℝ) := exp (r*s)
  have dr (s) : HasDerivAt p (p s * r) s := by
    simpa [p] using ((hasDerivAt_id' s).const_mul r).exp
  have ge : 3 ≤ r := by
    unfold r
    nlinarith [show (2:ℝ) ≤ j by exact_mod_cast hj]
  apply le_of_mul_le_mul_left _ (show 0 < p t from exp_pos _)
  conv_lhs =>
    rw [← Real.norm_of_nonneg (show 0 ≤ p t from (exp_pos _).le), ← Complex.norm_real,
      ← norm_mul]
  apply image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (((show Continuous (fun s => (p s:ℂ)) by unfold p; fun_prop).continuousOn).mul (continuous hz j))
    (f' := fun s => (p s:ℂ) * (-I * d * (exp (-s) : ℂ) *
      (scale z (j-1) s + scale z (j+1) s)))
    (B := fun s => p s * M) (B' := fun s => p s * r * M)
    _ _ (fun s => (dr s).mul_const M) _ ht
  · intro s hs
    apply ((dr s).ofReal_comp.hasDerivWithinAt.mul (law hz j hs)).congr_deriv
    unfold r
    push_cast
    ring
  · simpa [scale, p, empty] using nn
  intro s hs
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ p s from (exp_pos _).le),
    mul_assoc (p s) r M]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [norm_mul, speed]
  have slow := (mul_le_of_le_one_right (abs_nonneg d)
    (exp_le_one_iff.mpr (neg_nonpos.mpr hs.1))).trans small
  exact (mul_le_of_le_one_left (norm_nonneg _) slow).trans
    ((norm_add_le ..).trans ((cap _ (Ico_subset_Icc_self hs)).trans
      (mul_le_mul_of_nonneg_right ge nn)))

/-- The extra heat loss on rows j ≥ 2 is at least three after scaling.
This closes the estimate on the second row without a tail condition. -/
theorem first_bound (hz : Strip z (fun _ : Unit => 1) 1 d H) (small : |d| ≤ 1)
    (odd : ∀ j, z (-j) 0 = -z j 0) (empty : ∀ j, 2 ≤ j → z j 0 = 0)
    (ht : t ∈ Icc 0 H) :
    ‖(exp (2*t) : ℂ) * z 1 t - z 1 0‖ ≤ |d| * ‖z 1 0‖ * (1 - exp (-t)) := by
  let S := {a | ∃ j : ℤ, 2 ≤ j ∧ ∃ s ∈ Icc 0 H, ‖scale z j s‖ = a}
  let B := sSup S
  have cap (j : ℤ) (hj : 2 ≤ j) (s) (hs : s ∈ Icc 0 H) : ‖scale z j s‖ ≤ B := by
    apply le_csSup _ (show ‖scale z j s‖ ∈ S from ⟨j,hj,s,hs,rfl⟩)
    obtain ⟨C,c⟩ := hz.bounded
    refine ⟨exp (2*H) * C, ?_⟩
    rintro _ ⟨i,_,x,hx,rfl⟩
    rw [scale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul (exp_le_exp.mpr (by linarith only [hx.2])) (c _ _ hx)
      (norm_nonneg _) (exp_pos _).le
  have bn := (norm_nonneg _).trans (cap 2 le_rfl t ht)
  have zero (s) (hs : s ∈ Icc 0 H) : z 0 s = 0 := by
    exact neg_eq_self.mp (by simpa using (antisymmetric hz odd 0 hs).symm)
  have lower (j : ℤ) (hj : 1 ≤ j) (s) (hs : s ∈ Icc 0 H) :
      ‖scale z j s‖ ≤ B + ‖z 1 0‖ := by
    rcases hj.eq_or_lt with e | l
    · subst j
      have f := first hz zero (cap 2 le_rfl) hs
      have b := (mul_le_of_le_one_right (mul_nonneg (abs_nonneg d) bn)
        (sub_le_self 1 (exp_pos (-s)).le)).trans (mul_le_of_le_one_left bn small)
      exact (norm_le_norm_sub_add _ _).trans (add_le_add (f.trans b) le_rfl)
    exact (cap j (by omega) _ hs).trans (le_add_of_nonneg_right (norm_nonneg _))
  have improve : B ≤ (2*B + ‖z 1 0‖)/3 := by
    apply csSup_le (show S.Nonempty from ⟨_,2,le_rfl,t,ht,rfl⟩)
    rintro _ ⟨j,hj,s,hs,rfl⟩
    apply upper hz small hj (empty j hj) (by positivity) _ hs
    intro x hx
    linarith only [lower (j-1) (by omega) x hx, cap (j+1) (by omega) x hx]
  exact first hz zero (fun s hs => (cap 2 le_rfl s hs).trans (by linarith only [improve])) ht

open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability Agreement Brocot
open scoped InnerProductSpace

theorem same_decay {q : Lattice} (hq : q = key 1 1 1 ∨ q = key 1 1 (-1)) :
    length (key 1 1 0 - q)^2 + length q^2 = 3 := by
  rcases hq with rfl | rfl <;>
    norm_num [key, length, vector, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      Matrix.cons_val_two]

/-- The two transported vertical rows survive projection. Every other order,
including the reversed order of either pair, contributes zero. -/
theorem incoming_eq {u : State} (hu : overShear u d) (q : Lattice) :
    incoming u (key 1 1 0) q =
      if q = key 1 1 1 ∨ q = key 1 1 (-1) then
        PiLp.single 2 2 (-I * d * u.val q 2) else 0 := by
  rw [incoming, advectTerm, sub_sub_cancel]
  unfold overShear at hu
  by_cases plane : q.2.2 = 0
  · have dot := hu.transverse q (key 1 1 0 - q) plane
    rw [Pi.sub_apply, inner_sub_right, sub_eq_zero] at dot
    rw [dot]
    split
    · rename_i hq
      have x := hu.first q
      have y := hu.second q
      simp only [Pi.sub_apply, PiLp.sub_apply, sub_eq_zero] at x y
      rcases hq with rfl | rfl <;>
        norm_num [wind, Wave.cosine, Wave.harmonic, Wave.rows, horizontal, key] at x y <;>
        ext i <;> fin_cases i <;>
        norm_num [projection, wind, Wave.cosine, Wave.harmonic, Wave.rows, horizontal, key,
          PiLp.single_apply, freq, PiLp.inner_apply, Fin.sum_univ_three, x, y, Matrix.cons_val_two,
          Fin.ext_iff] <;> exact Or.inl rfl
    · rename_i off
      have e : (wind (N := 1) one_pos (2*d)).val (key 1 1 0 - q) = 0 := by
        apply Wave.rows_off
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h|h)
        · exact off (.inr (by rw [← sub_sub_cancel (key 1 1 0) q, h]; rfl))
        · exact off (.inl (by rw [← sub_sub_cancel (key 1 1 0) q, h]; rfl))
      simp [e, projection]
  have e := hu.plane q plane
  rw [Pi.sub_apply, wind_plane _ _ q plane, sub_zero] at e
  have off : ¬(q = key 1 1 1 ∨ q = key 1 1 (-1)) := by
    rintro (rfl | rfl) <;> exact plane rfl
  rw [if_neg off]
  simp [e, projection]

/-- The two distinct transported rows give opposite nonzero vectors at every
attained date, including the endpoint of the unforced arc. -/
theorem cancellation {u : ℝ → State} (hu : Arc u (fun _ => 0) 0 H)
    (start : overShear (u 0) d) (hd : d ≠ 0) (small : |d| ≤ 1)
    (odd : ∀ j, rows 1 1 u (-j) 0 = -rows 1 1 u j 0)
    (empty : ∀ j, 2 ≤ j → rows 1 1 u j 0 = 0) (active : rows 1 1 u 1 0 ≠ 0)
    (ht : t ∈ Icc 0 H) :
    let P := incoming (u t) (key 1 1 0)
    P (key 1 1 1) ≠ 0 ∧ P (key 1 1 (-1)) = -P (key 1 1 1) ∧
      bilinear (u t).val (u t).val (key 1 1 0) = 0 := by
  have shear := start.along hu (fun _ _ => Vertical.zero)
  have hz : Strip (rows 1 1 u) (fun _ : Unit => 1) 1 d H := by
    refine ⟨row_continuous hu 1, row_bound hu 1, ?_⟩
    intro j s hs
    apply (row_law hu hs (shear s (Ico_subset_Icc_self hs)) 1 j).congr_deriv
    simp [key_sq]
    ring
  have nonzero : (u t).val (key 1 1 1) 2 ≠ 0 := by
    intro e
    change rows 1 1 u 1 t = 0 at e
    have b := first_bound hz small odd empty ht
    rw [e, mul_zero, zero_sub, norm_neg] at b
    have h := mul_le_of_le_one_left (norm_nonneg (rows 1 1 u 1 0)) small
    linarith only [b, h,
      mul_pos (mul_pos (abs_pos.mpr hd) (norm_pos_iff.mpr active)) (exp_pos (-t))]
  have eq := incoming_eq (shear _ ht)
  have neg : incoming (u t) (key 1 1 0) (key 1 1 (-1)) =
      -incoming (u t) (key 1 1 0) (key 1 1 1) := by
    have a := antisymmetric hz odd 1 ht
    unfold rows at a
    rw [eq, eq, if_pos (.inr rfl), if_pos (.inl rfl), a]
    ext i
    by_cases hi : i = 2 <;> simp [hi]
  refine ⟨?_, neg, ?_⟩
  · intro h
    rw [eq, if_pos (.inl rfl)] at h
    have z := congrArg (fun v : CVec => v 2) h
    simp [hd, nonzero] at z
  rw [← (incoming_sum _ _).tsum_eq, tsum_eq_sum (s := {key 1 1 1, key 1 1 (-1)})]
  · rw [Finset.sum_pair (by decide : key 1 1 1 ≠ key 1 1 (-1)), neg, add_neg_cancel]
  intro q off
  rw [eq, if_neg (by simpa using off)]

end
end APulso.EqualDecay
