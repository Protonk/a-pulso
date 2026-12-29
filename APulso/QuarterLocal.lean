import APulso.ReleaseBarrier
import Toromi.LifetimeComparisonWeight

/-! Compare two quarter powers up to a prescribed cap on the
inverse-length gap. A differentiable upper support handles the gap
even at zeros of individual Fourier coefficients. The support argument
adapts Toromi.LifetimeDiscount at the pinned revision. Copyright (c)
2026 Toromi contributors, MIT license (see LICENSE). -/

namespace APulso.QuarterComparison
open Toromi.Lifetime Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

/-- An upper support suffices. We test its derivative against a line
of small positive slope only at contact with that line. -/
private theorem fence {T C : ℝ} (ht : 0 ≤ T) (p d : ℝ → ℝ)
    (cp : ContinuousOn p (Icc 0 T)) (start : p 0 ≤ C)
    (touch : ∀ t ∈ Ico 0 T, ∃ f : ℝ → ℝ, f t = p t ∧
      (∀ s ∈ Icc t T, p s ≤ f s) ∧ HasDerivWithinAt f (d t) (Ici t) t)
    (bound : ∀ t ∈ Ico 0 T, C ≤ p t → d t ≤ 0) : p T ≤ C := by
  by_contra! excess
  let ε := (p T-C)/(T+1)
  have ep : 0 < ε := div_pos (sub_pos.mpr excess) (by positivity)
  have slope_bound : ∀ t ∈ Ico (0:ℝ) T, ∀ r, d t < r → ∃ᶠ s in 𝓝[>] t, slope p t s < r := by
    intro t ht r hr
    obtain ⟨f,eq,le,der⟩ := touch t ht
    have lim := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp der.Ioi_of_Ici
    apply Filter.Eventually.frequently
    filter_upwards [lim.eventually_lt_const hr,self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with s hs (gt : t < s) (ltb : s < T)
    refine lt_of_le_of_lt ?_ hs
    rw [slope_def_field,slope_def_field,eq]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (le s ⟨gt.le,ltb.le⟩) _)
      (sub_nonneg.mpr gt.le)
  have line (t : ℝ) : HasDerivAt (fun r => C + ε*r) ε t := by
    simpa using ((hasDerivAt_id' t).const_mul ε).const_add C
  have endpt : p T ≤ C + ε*T := by
    refine image_le_of_liminf_slope_right_lt_deriv_boundary cp slope_bound
      (B := fun r => C + ε*r) (B' := fun _ => ε) (by simpa using start) line
      (fun t ht eq => ?_) (right_mem_Icc.mpr ht)
    exact (bound t ht ((le_add_of_nonneg_right (mul_nonneg ep.le ht.1)).trans_eq eq.symm)).trans_lt ep
  have eq : ε*(T+1) = p T - C := div_mul_cancel₀ _ (by positivity)
  linarith

/-- Complete the square with the room left by the cap η. -/
private theorem absorb {a x y z η : ℝ} (nx : 0 ≤ x) (nz : 0 ≤ z)
    (interp : y^2 ≤ x*z) (cap : x ≤ η) (lt : η < 1) :
    2*(1-η)*(a*y+y^2/2-z/2) ≤ a^2*x := by
  let d := 1-η
  have hd : 0 ≤ d := (sub_pos.mpr lt).le
  have core : 2*d*a*y ≤ a^2*x + d^2*z := by
    rcases nx.eq_or_lt with eq|pos
    · have hy : y = 0 := by rw [← eq] at interp; nlinarith
      rw [hy, ← eq, mul_zero, mul_zero, zero_add]
      exact mul_nonneg (sq_nonneg _) nz
    apply le_of_mul_le_mul_left _ pos
    nlinarith only [mul_le_mul_of_nonneg_left interp (sq_nonneg d),
      sq_nonneg (a*x - d*y)]
  have yz := mul_le_mul_of_nonneg_left (interp.trans (mul_le_mul_of_nonneg_right cap nz)) hd
  unfold d at core yz
  linarith only [core,yz]

private theorem threshold {η K : ℝ} (hη : η ∈ Ioo (0:ℝ) 1) (hk : 0 ≤ K) :
    K ≤ 2*K/(1-η) := by
  rw [le_div_iff₀ (sub_pos.mpr hη.2)]
  nlinarith only [hk,mul_nonneg hk hη.1.le]

/-- At and above the boundary the reference weight p is at least q.
This gives the needed sign when comparing the squared Wiener masses. -/
private theorem nonpos {a b x y z p q K η : ℝ} (hη : η ∈ Ioo (0:ℝ) 1)
    (na : 0 ≤ a) (nb : 0 ≤ b) (nx : 0 ≤ x) (ny : 0 ≤ y) (nz : 0 ≤ z)
    (np : 0 ≤ p) (nq : 0 ≤ q) (interp : y^2 ≤ x*z) (diff : |b-a| ≤ y)
    (cap : x ≤ η) (weighted : p*x ≤ K) (large : 2*K/(1-η) ≤ p-q+p*x/2) :
    -(a/2)^2*p - (-(b/2)^2*q) +
      (-(a/2)^2*p*x + p*(a*y+y^2/2-z))/2 ≤ 0 := by
  have hk := (mul_nonneg np nx).trans weighted
  have pq : q ≤ p := by linarith only [hk,weighted,(threshold hη hk).trans large]
  have gap : b^2 ≤ (a+y)^2 :=
    pow_le_pow_left₀ nb (by linarith only [(abs_le.mp diff).2]) 2
  have err : (b^2-a^2)*q ≤ (2*a*y+y^2)*p :=
    mul_le_mul (by linarith only [gap]) pq nq (by positivity)
  have main := absorb (a := a) nx nz interp cap hη.2
  have d := sub_pos.mpr hη.2
  have barrier := (div_le_iff₀ d).mp large
  have pay : p*(a*y+y^2/2-z/2) ≤ a^2*(p-q+p*x/2)/4 := by
    apply le_of_mul_le_mul_left _ d
    linarith only [mul_le_mul_of_nonneg_left main np, mul_le_mul_of_nonneg_left
      (show 2*(p*x) ≤ (p-q+p*x/2)*(1-η) by linarith only [barrier,weighted]) (sq_nonneg a)]
  linarith only [pay,err]

/-- Dividing the Wiener mass by two takes the fourth root of its
discount. This form reuses the derivative of the original discount. -/
private theorem quarter (A : ℝ → ℝ) (t : ℝ) :
    pathWeight (fun s => A s / 2) t =
      exp (-(∫ s in (0:ℝ)..t, A s ^ 2)/4) := by
  simp only [pathWeight, div_pow, intervalIntegral.integral_div]
  congr 1
  ring

private theorem paid {T η : ℝ} (hT : 0 ≤ T) (hη : η ∈ Ioo (0:ℝ) 1)
    (A x y z : ℝ → ℝ)
    (cA : ContinuousOn A (Icc 0 T)) (cx : ContinuousOn x (Icc 0 T))
    (cy : ContinuousOn y (Icc 0 T)) (cz : ContinuousOn z (Icc 0 T))
    (nn : ∀ s ∈ Icc 0 T, 0 ≤ A s ∧ 0 ≤ x s ∧ 0 ≤ y s ∧ 0 ≤ z s)
    (interp : ∀ s ∈ Icc 0 T, y s ^ 2 ≤ x s * z s ∧ x s ≤ η)
    (increment : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      x t + (∫ w in s..t, z w) ≤ x s + ∫ w in s..t, A w*y w+y w^2/2) :
    pathWeight (fun s => A s / 2) T * x T ≤ exp (η/2) * x 0 := by
  have b := Release.stopped_from hT A x y z (fun _ => 0) cA cx cy cz continuousOn_const
    (fun s hs => by
      obtain ⟨na,nx,ny,nz⟩ := nn s hs
      exact ⟨na,nx,ny,nz,le_rfl⟩)
    (fun s hs => ⟨(interp s hs).1,(interp s hs).2.trans (by linarith only [hη.2])⟩)
    (fun s t hs st ht => by simpa only [add_zero] using increment s t hs st ht)
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at b
  have nx := (nn 0 (left_mem_Icc.mpr hT)).2.1
  have last := (interp T (right_mem_Icc.mpr hT)).2
  rw [quarter]
  calc
    _ = exp (x T/2) * (exp (-(∫ s in (0:ℝ)..T, A s ^ 2)/4) *
        (x T * exp (-(x T)/2))) := by
      rw [show -(x T)/2 = -(x T/2) by ring, exp_neg (x T/2)]
      field_simp
    _ ≤ exp (x T/2) * (x 0 * exp (-(x 0)/2)) :=
      mul_le_mul_of_nonneg_left b (exp_pos _).le
    _ ≤ _ := mul_le_mul (exp_le_exp.mpr (by linarith only [last]))
      (mul_le_of_le_one_right nx (exp_le_one_iff.mpr (by linarith only [nx])))
      (mul_nonneg nx (exp_pos _).le) (exp_pos _).le

/-- The integrated difference inequality supplies a differentiable
upper support, touching x at the start of the subinterval. -/
private theorem support {T : ℝ} (hT : 0 ≤ T) (A x y z : ℝ → ℝ)
    (cA : ContinuousOn A (Icc 0 T)) (cy : ContinuousOn y (Icc 0 T))
    (cz : ContinuousOn z (Icc 0 T))
    (increment : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      x t + (∫ w in s..t, z w) ≤ x s + ∫ w in s..t, A w*y w+y w^2/2)
    (s : ℝ) (hs : s ∈ Ico 0 T) :
    ∃ X : ℝ → ℝ, X s = x s ∧ (∀ t ∈ Icc s T, x t ≤ X t) ∧
      HasDerivWithinAt X (A s*y s + y s^2/2-z s) (Ici s) s := by
  let g := fun t => A t*y t+y t^2/2-z t
  have cg : ContinuousOn g (Icc 0 T) := ((cA.mul cy).add ((cy.pow 2).div_const 2)).sub cz
  let G := IccExtend hT (fun s : Icc 0 T => g s)
  have cG : Continuous G := (continuousOn_iff_continuous_domRestrict.mp cg).Icc_extend'
  have agree (r : ℝ) (hr : r ∈ Icc 0 T) : G r = g r := IccExtend_of_mem hT _ hr
  refine ⟨fun t => x s + ∫ w in s..t, G w, by simp, ?_, ?_⟩
  · intro t ht
    have subI : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs.1 ht.2
    have eqg : (∫ w in s..t, G w) = ∫ w in s..t, g w := intervalIntegral.integral_congr (by
      rw [uIcc_of_le ht.1]; exact fun w hw => agree w (subI hw))
    simp only [eqg,g]
    rw [intervalIntegral.integral_sub (f := fun w => A w*y w+y w^2/2) (g := z)
      ((((cA.mul cy).add ((cy.pow 2).div_const 2)).mono subI).intervalIntegrable_of_Icc ht.1)
      ((cz.mono subI).intervalIntegrable_of_Icc ht.1)]
    linarith only [increment s t hs.1 ht.1 ht.2]
  · have der := ((intervalIntegral.integral_hasDerivAt_right (cG.intervalIntegrable s s)
      cG.stronglyMeasurable.stronglyMeasurableAtFilter cG.continuousAt).const_add (x s))
    rw [agree s ⟨hs.1,hs.2.le⟩] at der
    exact der.hasDerivWithinAt

/-- A one-sided comparison. The first mass A pays for the mixed
term and supplies the reference discount. -/
theorem one_sided {T η : ℝ} (ht : 0 ≤ T) (hη : η ∈ Ioo (0:ℝ) 1)
    (A B x y z : ℝ → ℝ)
    (cA : ContinuousOn A (Icc 0 T)) (cB : ContinuousOn B (Icc 0 T))
    (cx : ContinuousOn x (Icc 0 T)) (cy : ContinuousOn y (Icc 0 T))
    (cz : ContinuousOn z (Icc 0 T))
    (nn : ∀ s ∈ Icc 0 T, 0 ≤ A s ∧ 0 ≤ B s ∧ 0 ≤ x s ∧ 0 ≤ y s ∧ 0 ≤ z s)
    (interp : ∀ s ∈ Icc 0 T, y s ^ 2 ≤ x s * z s ∧ |B s-A s| ≤ y s ∧ x s ≤ η)
    (increment : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      x t + (∫ w in s..t, z w) ≤ x s + ∫ w in s..t, A w*y w+y w^2/2) :
    (pathWeight A T)^((1:ℝ)/4) - (pathWeight B T)^((1:ℝ)/4) ≤
      2*exp (η/2)/(1-η) * x 0 := by
  let p := pathWeight (fun s => A s/2)
  let q := pathWeight (fun s => B s/2)
  let K := exp (η/2) * x 0
  have w (s : ℝ) (hs : s ∈ Icc 0 T) : p s * x s ≤ K := by
    have sub := Icc_subset_Icc (le_refl (0:ℝ)) hs.2
    refine paid hs.1 hη A x y z (cA.mono sub) (cx.mono sub) (cy.mono sub) (cz.mono sub)
      (fun t m => ?_) (fun t m => ?_) (fun a b ha ab hb => increment a b ha ab (hb.trans hs.2))
    · exact ⟨(nn t (sub m)).1,(nn t (sub m)).2.2⟩
    exact ⟨(interp t (sub m)).1,(interp t (sub m)).2.2⟩
  have dp := pathWeight_regular ht (cA.div_const 2)
  have dq := pathWeight_regular ht (cB.div_const 2)
  let P (s : ℝ) := p s - q s + p s*x s/2
  let d (s : ℝ) := -(A s/2)^2*p s - (-(B s/2)^2*q s) +
      (-(A s/2)^2*p s*x s + p s*(A s*y s+y s^2/2-z s))/2
  have cp : ContinuousOn P (Icc 0 T) := (dp.1.sub dq.1).add ((dp.1.mul cx).div_const 2)
  have start : P 0 ≤ 2*K/(1-η) := by
    have init := w 0 (left_mem_Icc.mpr ht)
    simp only [P,p,q,pathWeight_zero,one_mul,sub_self,zero_add] at init ⊢
    have x0 := (nn 0 (left_mem_Icc.mpr ht)).2.2.1
    exact (by linarith only [x0,init] : x 0/2 ≤ K).trans (threshold hη (x0.trans init))
  have pay : P T ≤ 2*K/(1-η) := by
    refine fence ht P d cp start ?_ ?_
    · intro s hs
      obtain ⟨X,eq,dom,der⟩ := support ht A x y z cA cy cz increment s hs
      refine ⟨fun t => p t-q t+p t*X t/2,by simp only [P,eq],?_,?_⟩
      · intro t ht'
        exact add_le_add le_rfl (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (dom t ht') (pathWeight_pos _ _).le) (by norm_num))
      · have diff := ((dp.2 s hs).sub (dq.2 s hs)).add (((dp.2 s hs).mul der).div_const 2)
        rw [eq] at diff
        exact diff
    · intro s hs large
      have m : s ∈ Icc 0 T := ⟨hs.1,hs.2.le⟩
      obtain ⟨na,nb,nx,ny,nz⟩ := nn s m
      obtain ⟨hi,hg,hc⟩ := interp s m
      exact nonpos hη na nb nx ny nz (pathWeight_pos _ _).le (pathWeight_pos _ _).le
        hi hg hc (w s m) large
  have eq (U : ℝ → ℝ) :
      (pathWeight U T)^((1:ℝ)/4) = pathWeight (fun s => U s/2) T := by
    rw [quarter, pathWeight, ← exp_mul]
    congr 1
    ring
  rw [eq A, eq B]
  have nnT := mul_nonneg (show 0 ≤ p T from (pathWeight_pos _ _).le)
    (nn T (right_mem_Icc.mpr ht)).2.2.1
  exact ((le_add_of_nonneg_right (div_nonneg nnT zero_le_two)).trans pay).trans_eq (by unfold K; ring)

end
end APulso.QuarterComparison
