import APulso.TimeContinuationHeat
import APulso.TimeContinuationQuad
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.LocallyUniformLimit

namespace APulso.TimeContinuation
open Toromi Toromi.Sobolev Toromi.PeriodicStability Set Filter Topology
noncomputable section

variable {R : ℝ}

/-- Integrating a bounded holomorphic function along rays from a boundary
point. Truncating the ray away from zero gives a difference of primitives. -/
private theorem ray_analytic (hR : 0 < R) {f : ℂ → CVec}
    (hc : ContinuousOn f (insert 0 (Metric.ball (R:ℂ) R)))
    (ha : DifferentiableOn ℂ f (Metric.ball (R:ℂ) R))
    {C : ℝ} (hb : ∀ z ∈ Metric.ball (R:ℂ) R, ‖f z‖ ≤ C) :
    ContinuousOn (fun z : ℂ => z • ∫ s : ℝ in 0..1, f (s • z))
      (insert 0 (Metric.ball (R:ℂ) R)) ∧
    DifferentiableOn ℂ (fun z : ℂ => z • ∫ s : ℝ in 0..1, f (s • z))
      (Metric.ball (R:ℂ) R) := by
  let U := Metric.ball (R:ℂ) R
  let F := fun z : ℂ => z • ∫ s : ℝ in 0..1, f (s • z)
  obtain ⟨g,hg⟩ := ha.isExactOn_ball
  have dg : DifferentiableOn ℂ g U := fun z hz =>
    (hg z hz).differentiableAt.differentiableWithinAt
  have int (z : ℂ) (hz : z ∈ U) {a b : ℝ} (lo : 0 ≤ a) (hi : b ≤ 1) (ab : a ≤ b) :
      IntervalIntegrable (fun s : ℝ => f (s • z)) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ab]
    apply hc.comp (show Continuous (fun s : ℝ => s • z) by fun_prop).continuousOn
    intro s hs
    rcases (lo.trans hs.1).eq_or_lt with h|h
    · simp [←h]
    exact Or.inr (scaled_mem hz ⟨h,hs.2.trans hi⟩)
  have bound (z : ℂ) (hz : z ∈ U) (t : ℝ) (ht : t ∈ Ioc 0 1) :
      ‖∫ s : ℝ in 0..t, f (s • z)‖ ≤ C * t := by
    rw [show C * t = C * |t - 0| by rw [sub_zero,abs_of_pos ht.1]]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
      rw [uIoc_of_le ht.1.le] at hs
      exact hb _ (scaled_mem hz ⟨hs.1,hs.2.trans ht.2⟩)
  let G := fun (t : ℝ) (z : ℂ) => g z - g (t • z)
  have exact_ray (t : ℝ) (ht : t ∈ Ioc 0 1) (z : ℂ) (hz : z ∈ U) :
      z • (∫ s : ℝ in t..1, f (s • z)) = G t z := by
    have ray (s : ℝ) (hs : s ∈ Icc t 1) := scaled_mem hz ⟨ht.1.trans_le hs.1,hs.2⟩
    have der (s : ℝ) (hs : s ∈ Icc t 1) :
        HasDerivAt (fun r : ℝ => g (r • z)) (z • f (s • z)) s := by
      have h := ((hasDerivAt_id' (s:ℂ)).mul_const z).comp_ofReal
      simpa only [Function.comp_def,Complex.real_smul,one_mul] using
        (hg _ (ray s hs)).scomp s (by simpa only [Complex.real_smul,one_mul] using h :
          HasDerivAt (fun r : ℝ => r • z) z s)
    rw [←intervalIntegral.integral_smul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2
      (fun s hs => (der s hs).continuousAt.continuousWithinAt)
      (fun s hs => der s (Ioo_subset_Icc_self hs))
      ((int z hz ht.1.le le_rfl ht.2).smul z)]
    simp [G]
  have conv : TendstoUniformlyOn G F (𝓝[>] (0:ℝ)) U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    have lim : Tendsto (fun t : ℝ => (2*R)*(C*t)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)).const_mul C).const_mul (2*R)
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one,lim.eventually_lt_const he] with t ht h z hz
    rw [dist_eq_norm,←exact_ray t ht z hz]
    unfold F
    rw [←intervalIntegral.integral_add_adjacent_intervals (int z hz le_rfl ht.2 ht.1.le)
      (int z hz ht.1.le le_rfl ht.2),smul_add,add_sub_cancel_right,norm_smul]
    have nz := (norm_le_norm_sub_add z (R:ℂ)).trans
      (add_le_add (by exact (show ‖z-(R:ℂ)‖ < R by rwa [←dist_eq_norm,←Metric.mem_ball]).le)
        (by simp [abs_of_pos hR] : ‖(R:ℂ)‖ ≤ R))
    apply lt_of_le_of_lt _ h
    exact mul_le_mul (by linarith) (bound z hz t ht) (norm_nonneg _) (by positivity)
  have d : DifferentiableOn ℂ F U := by
    refine conv.tendstoLocallyUniformlyOn.differentiableOn ?_ Metric.isOpen_ball
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    exact dg.sub (dg.comp (show Differentiable ℂ (fun z : ℂ => t • z) by fun_prop).differentiableOn
      (fun z hz => scaled_mem hz ht))
  refine ⟨?_,d⟩
  intro z hz
  rcases hz with rfl|hz
  · rw [Metric.continuousWithinAt_iff]
    intro ε he
    obtain ⟨δ,hd,hh⟩ := exists_pos_mul_lt he C
    refine ⟨δ,hd,fun y hy h => ?_⟩
    rcases hy with rfl|hy
    · simpa using he
    rw [dist_zero_right] at h
    simp only [zero_smul,dist_zero_right,norm_smul]
    apply lt_of_le_of_lt _ hh
    rw [mul_comm C]
    apply mul_le_mul h.le _ (norm_nonneg _) hd.le
    simpa using bound y hy 1 ⟨zero_lt_one,le_rfl⟩
  exact (d.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).continuousAt.continuousWithinAt

/-- A heat step with the nonlinear term integrated on the straight ray
from zero to the requested complex time. -/
def step (a : Coeffs) (u : ℂ → Coeffs) (z : ℂ) (k : Lattice) : CVec :=
  Complex.exp (-z * (length k ^ 2 : ℝ)) • a k +
    z • ∫ s : ℝ in 0..1, Complex.exp (-((1-s : ℝ) : ℂ) * z *
      (length k ^ 2 : ℝ)) • quad (u (s • z)) k

/-- The actual convolution in a Picard step is integrable on the
whole ray, including its starting point. -/
theorem step_integrable {u : ℂ → Coeffs} {M : Lattice → ℝ} {z : ℂ} (hm : Summable M)
    (hu : ∀ s ∈ Icc (0:ℝ) 1, ∀ k, ‖u (s • z) k‖ ≤ M k)
    (cu : ∀ k, ContinuousOn (fun s : ℝ => u (s • z) k) (Icc 0 1)) (k : Lattice) :
    IntervalIntegrable (fun s : ℝ => Complex.exp (-((1-s : ℝ) : ℂ) * z *
      (length k ^ 2 : ℝ)) • quad (u (s • z)) k) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact (show Continuous (fun s : ℝ => Complex.exp (-((1-s : ℝ) : ℂ) * z *
    (length k ^ 2 : ℝ))) by fun_prop).continuousOn.smul
    (quad_continuous (u := fun s : ℝ => u (s • z)) hm hu cu k)

theorem step_analytic (hR : 0 < R) (a : Coeffs) {u : ℂ → Coeffs} {M : Lattice → ℝ}
    (hm : Summable M)
    (hu : ∀ z ∈ insert 0 (Metric.ball (R : ℂ) R), ∀ k, ‖u z k‖ ≤ M k)
    (hc : ∀ k, ContinuousOn (fun z => u z k) (insert 0 (Metric.ball (R : ℂ) R)))
    (hd : ∀ k, DifferentiableOn ℂ (fun z => u z k) (Metric.ball (R : ℂ) R)) (k : Lattice) :
    ContinuousOn (fun z => step a u z k) (insert 0 (Metric.ball (R : ℂ) R)) ∧
    DifferentiableOn ℂ (fun z => step a u z k) (Metric.ball (R : ℂ) R) := by
  let E := fun z : ℂ => Complex.exp (z * (length k ^ 2 : ℝ))
  let f := fun z : ℂ => E z • quad (u z) k
  have de : Differentiable ℂ E := by unfold E; fun_prop
  have cf := de.continuous.continuousOn.smul (quad_continuous hm hu hc k)
  have df := de.differentiableOn.smul (quad_analytic hm (u := u)
    (fun z h => hu z (Or.inr h)) hd Metric.isOpen_ball k)
  let C := length k * ∑' p, M p * M (k-p)
  have hb (z : ℂ) (hz : z ∈ Metric.ball (R:ℂ) R) :
      ‖f z‖ ≤ Real.exp (2*R*length k^2) * C := by
    rw [show f z = _ from rfl,norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _) |>.trans
      (mul_le_mul_of_nonneg_left (quad_bound hm (hu z (Or.inr hz)) k) (Real.exp_pos _).le)
    simp only [E,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,Real.exp_le_exp]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have ht := (disc_bound hz).2
    have pos := (disc_bound hz).1
    nlinarith [sq_le_sq.mpr (by simpa using (Complex.abs_re_le_norm z) :
      |z.re| ≤ |‖z‖|)]
  obtain ⟨cr,dr⟩ := ray_analytic (f := f) hR cf df hb
  have eq (z : ℂ) : step a u z k = E (-z) • (a k + z • ∫ s : ℝ in 0..1, f (s • z)) := by
    simp only [step,smul_add]
    congr 1
    rw [smul_comm (E (-z)) z]
    congr 1
    rw [←intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [f,E]
    rw [smul_smul,←Complex.exp_add,Complex.real_smul]
    congr 2
    push_cast
    ring
  simp_rw [eq]
  have e : Differentiable ℂ (fun z : ℂ => E (-z)) := de.comp differentiable_id.neg
  exact ⟨e.continuous.continuousOn.smul (continuousOn_const.add cr),
    e.differentiableOn.smul ((differentiableOn_const _).add dr)⟩

end
end APulso.TimeContinuation
