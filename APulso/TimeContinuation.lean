import APulso.TimeContinuationHeat
import APulso.TimeContinuationStep
import APulso.TimeMajorant

/-! Recover analyticity mode by mode on a complex time disc. The summable
envelope controls all iterates, while the contraction only needs a
uniform bound on their differences. The same estimate compares them
with the given real trajectory on the diameter. -/

namespace APulso.TimeContinuation
open Toromi Toromi.Sobolev Toromi.PeriodicStability Set Filter Topology
noncomputable section

variable {R δ : ℝ} {A M : Lattice → ℝ} {a : Coeffs} {u v : ℂ → Coeffs}

/-- One Picard step keeps the common summable envelope. -/
theorem step_bound (hd : 0 < δ) (hr : 2 * R ≤ δ ^ 2)
    (hm : Summable M) (hna : ∀ p, 0 ≤ A p) (ham : ∀ p, A p ≤ M p)
    (hs : ∀ k, A k + δ * ∑' p, M p * M (k-p) ≤ M k) (ha : ∀ k, ‖a k‖ ≤ A k)
    (hu : ∀ z ∈ insert 0 (Metric.ball (R : ℂ) R), ∀ k, ‖u z k‖ ≤ M k)
    (z : ℂ) (hz : z ∈ insert 0 (Metric.ball (R : ℂ) R)) (k : Lattice) :
    ‖step a u z k‖ ≤ M k := by
  rcases hz with h|h
  · simp only [step,h,neg_zero,zero_mul,Complex.exp_zero,one_smul,zero_smul,add_zero]
    exact (ha k).trans (ham k)
  apply (norm_add_le _ _).trans
  apply le_trans _ (hs k)
  apply add_le_add
  · rw [norm_smul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
    apply le_trans _ (ha k)
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (disc_bound h).1.le) (sq_nonneg _)))
  · have pos (p) := (hna p).trans (ham p)
    refine ray_bound hd hr h k (tsum_nonneg fun p => mul_nonneg (pos p) (pos (k-p))) ?_
    exact fun s hs => quad_bound hm (hu _ (Or.inr (scaled_mem h ⟨hs.1,hs.2.le⟩))) k

private theorem step_diff (hd : 0 < δ) (hr : 2 * R ≤ δ ^ 2)
    (hm : Summable M) (hn : ∀ p, 0 ≤ M p) (hs : δ * (∑' p, M p) ≤ 1/4)
    (a : Coeffs) {z : ℂ} (hz : z ∈ Metric.ball (R : ℂ) R)
    (hu : ∀ s ∈ Icc (0:ℝ) 1, ∀ k, ‖u (s • z) k‖ ≤ M k)
    (hv : ∀ s ∈ Icc (0:ℝ) 1, ∀ k, ‖v (s • z) k‖ ≤ M k)
    (cu : ∀ k, ContinuousOn (fun s : ℝ => u (s • z) k) (Icc 0 1))
    (cv : ∀ k, ContinuousOn (fun s : ℝ => v (s • z) k) (Icc 0 1))
    {D : ℝ} (hD : 0 ≤ D)
    (diff : ∀ s ∈ Ioo (0:ℝ) 1, ∀ k, ‖u (s • z) k - v (s • z) k‖ ≤ D)
    (k : Lattice) : ‖step a u z k - step a v z k‖ ≤ D * (1/2) := by
  unfold step
  rw [add_sub_add_left_eq_sub,←smul_sub,←intervalIntegral.integral_sub
    (step_integrable hm hu cu k) (step_integrable hm hv cv k)]
  simp_rw [←smul_sub]
  have pos : 0 ≤ ∑' p, M p := tsum_nonneg hn
  apply (ray_bound hd hr hz k (show 0 ≤ 2 * (∑' p, M p) * D by positivity)
    (fun s h => quad_diff hm (hu s (Ioo_subset_Icc_self h)) (hv s (Ioo_subset_Icc_self h))
      (diff s h) k)).trans
  nlinarith [mul_le_mul_of_nonneg_right hs hD]

/-- Start from zero. Each iterate uses the same launch and all the rows
of the previous iterate along the integration ray. -/
def picard (a : Coeffs) : ℕ → ℂ → Coeffs
  | 0 => fun _ _ => 0
  | n+1 => step a (picard a n)

private theorem admissible (hR : 0 < R) (hd : 0 < δ) (hr : 2 * R ≤ δ ^ 2)
    (hm : Summable M) (hna : ∀ p, 0 ≤ A p) (ham : ∀ p, A p ≤ M p)
    (hs : ∀ k, A k + δ * ∑' p, M p * M (k-p) ≤ M k) (ha : ∀ k, ‖a k‖ ≤ A k)
    (n : ℕ) :
    (∀ z ∈ insert 0 (Metric.ball (R : ℂ) R), ∀ k, ‖picard a n z k‖ ≤ M k) ∧
    (∀ k, ContinuousOn (fun z => picard a n z k) (insert 0 (Metric.ball (R : ℂ) R))) ∧
    ∀ k, DifferentiableOn ℂ (fun z => picard a n z k) (Metric.ball (R : ℂ) R) := by
  induction n with
  | zero =>
    exact ⟨fun _ _ k => by rw [picard,norm_zero]; exact (hna k).trans (ham k),
      fun _ => continuousOn_const,fun _ => differentiableOn_const _⟩
  | succ n ih =>
    have h := step_analytic hR a hm ih.1 ih.2.1 ih.2.2
    exact ⟨step_bound hd hr hm hna ham hs ha ih.1,fun k => (h k).1,fun k => (h k).2⟩

private theorem ray_mem {z : ℂ} (hz : z ∈ Metric.ball (R : ℂ) R)
    {s : ℝ} (hs : s ∈ Icc 0 1) : s • z ∈ insert 0 (Metric.ball (R : ℂ) R) := by
  rcases hs.1.eq_or_lt with h|h
  · simp [←h]
  exact Or.inr (scaled_mem hz ⟨h,hs.2⟩)

private theorem ray_cont {z : ℂ} (hz : z ∈ Metric.ball (R : ℂ) R)
    (cu : ∀ k, ContinuousOn (fun z => u z k) (insert 0 (Metric.ball (R : ℂ) R))) (k : Lattice) :
    ContinuousOn (fun s : ℝ => u (s • z) k) (Icc 0 1) :=
  (cu k).comp (show Continuous (fun s : ℝ => s • z) by fun_prop).continuousOn
    (fun _ hs => ray_mem hz hs)

private theorem disc_real {t : ℝ} (ht : t ∈ Ioo (0:ℝ) (2*R)) :
    (t : ℂ) ∈ Metric.ball (R : ℂ) R := by
  rw [Metric.mem_ball]
  simp only [dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
  constructor <;> linarith [ht.1,ht.2]

theorem restrict_analytic {f : ℂ → CVec} {g : ℝ → CVec}
    (hf : DifferentiableOn ℂ f (Metric.ball (R : ℂ) R))
    (hg : ∀ t ∈ Ioo (0:ℝ) (2*R), g t = f t) :
    AnalyticOnNhd ℝ g (Ioo 0 (2*R)) := by
  intro t ht
  have h := hf.analyticOnNhd Metric.isOpen_ball _ (disc_real ht)
  apply (h.restrictScalars.comp (Complex.ofRealCLM.analyticAt t)).congr
  filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx using (hg x hx).symm

/-- On any closed real segment short enough for the contraction, the
iterates converge to the given solution. No solution past its end or
off the real segment is needed. -/
theorem picard_tendsto {t : ℝ} (hd : 0 < δ) (ht : 0 < t) (short : t < δ ^ 2)
    (ha : Summable A) (hna : ∀ p, 0 ≤ A p) (hs : δ * (∑' p, A p) ≤ 1/8)
    (u : ℂ → Coeffs) (hu : ∀ x ∈ Icc (0:ℝ) t, ∀ k, ‖u x k‖ ≤ A k)
    (hc : ∀ k, ContinuousOn (fun x : ℝ => u x k) (Icc 0 t))
    (hf : ∀ x ∈ Ioc (0:ℝ) t, ∀ k, u x k = step (u 0) u x k) (k : Lattice) :
    Tendsto (fun n => picard (u 0) n t k) atTop (𝓝 (u t k)) := by
  let R := δ ^ 2 / 2
  have hR : 0 < R := by unfold R; positivity
  have hr : 2 * R = δ ^ 2 := by unfold R; ring
  obtain ⟨M,hm,hmass,ham,henv⟩ := exists_majorant ha hna hd hs
  have hn (p) := (hna p).trans (ham p)
  let C := ∑' p, M p
  have pos : 0 ≤ C := tsum_nonneg hn
  have cap (p) : M p ≤ C := hm.le_tsum p fun q _ => hn q
  have small : δ * (∑' p, M p) ≤ 1/4 := by
    nlinarith [mul_le_mul_of_nonneg_left hmass hd.le]
  let a := u 0
  let P := picard a
  have good := admissible hR hd hr.le hm hna ham henv
    (a := a) (by simpa [a] using hu 0 ⟨le_rfl,ht.le⟩)
  let b := fun n : ℕ => C * (1/2 : ℝ)^n
  have nonneg (n) : 0 ≤ b n := by unfold b; positivity
  have geo : Summable b := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left C
  have real_bound (n) : ∀ x ∈ Ioc (0:ℝ) t, ∀ p, ‖P n x p - u x p‖ ≤ b n := by
    induction n with
    | zero =>
      intro x hx p
      rw [show P 0 x p = 0 by rfl,zero_sub,norm_neg,show b 0 = C by simp [b]]
      exact ((hu x ⟨hx.1.le,hx.2⟩ p).trans (ham p)).trans (cap p)
    | succ n ih =>
      intro x hx p
      have mem (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) : s*x ∈ Icc (0:ℝ) t :=
        ⟨mul_nonneg h.1 hx.1.le,(mul_le_of_le_one_left hx.1.le h.2).trans hx.2⟩
      have scale (s : ℝ) : s • (x : ℂ) = ((s*x : ℝ) : ℂ) := by simp [Complex.real_smul]
      rw [show b (n+1) = b n * (1/2) by unfold b; rw [pow_succ,mul_assoc],hf x hx p]
      have inside := disc_real (show x ∈ Ioo (0:ℝ) (2*R) from
        ⟨hx.1,hr.symm ▸ hx.2.trans_lt short⟩)
      apply step_diff hd hr.le hm hn small a inside
        (fun _ h => (good n).1 _ (ray_mem inside h)) _
        (ray_cont inside (good n).2.1) _ (nonneg n) _ p
      · intro s h q
        rw [scale]
        exact (hu _ (mem s h) q).trans (ham q)
      · intro q
        simp_rw [scale]
        exact (hc q).comp (show Continuous (fun s => s*x) by fun_prop).continuousOn mem
      · intro s h q
        rw [scale]
        exact ih _ ⟨mul_pos h.1 hx.1,(mem s (Ioo_subset_Icc_self h)).2⟩ q
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => real_bound n t ⟨ht,le_rfl⟩ k) geo.tendsto_atTop_zero)

/-- Extend all rows to one time disc with a common summable envelope.
On the real diameter compare directly with the prescribed solution. -/
theorem disc (hR : 0 < R) (hd : 0 < δ) (hr : 2 * R ≤ δ ^ 2)
    (ha : Summable A) (hna : ∀ p, 0 ≤ A p) (hs : δ * (∑' p, A p) ≤ 1/8)
    (u : ℂ → Coeffs) (hu : ∀ t ∈ Ico (0:ℝ) (2*R), ∀ k, ‖u t k‖ ≤ A k)
    (hc : ∀ k, ContinuousOn (fun t : ℝ => u t k) (Ico 0 (2*R)))
    (hf : ∀ t ∈ Ioo (0:ℝ) (2*R), ∀ k, u t k = step (u 0) u t k) :
    ∃ (M : Lattice → ℝ) (w : ℂ → Coeffs), Summable M ∧
      (∀ z ∈ Metric.ball (R : ℂ) R, ∀ k, ‖w z k‖ ≤ M k) ∧
      (∀ k, DifferentiableOn ℂ (fun z => w z k) (Metric.ball (R : ℂ) R)) ∧
      ∀ t ∈ Ioo (0:ℝ) (2*R), ∀ k, u t k = w t k := by
  obtain ⟨M,hm,hmass,ham,henv⟩ := exists_majorant ha hna hd hs
  have hn (p) := (hna p).trans (ham p)
  let C := ∑' p, M p
  have pos : 0 ≤ C := tsum_nonneg hn
  have cap (p) : M p ≤ C := hm.le_tsum p fun q _ => hn q
  have small : δ * (∑' p, M p) ≤ 1/4 := by
    nlinarith [mul_le_mul_of_nonneg_left hmass hd.le]
  let a := u 0
  let P := picard a
  have good := admissible hR hd hr hm hna ham henv
    (a := a) (by simpa [a] using hu 0 ⟨le_rfl,by positivity⟩)
  let b := fun n : ℕ => C * (1/2 : ℝ)^n
  have nonneg (n) : 0 ≤ b n := by unfold b; positivity
  have geo : Summable b := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left C
  have inc (n) : ∀ z ∈ Metric.ball (R : ℂ) R, ∀ p,
      ‖P (n+1) z p - P n z p‖ ≤ b n := by
    induction n with
    | zero =>
      intro z hz p
      rw [show P 0 z p = 0 by rfl,sub_zero,show b 0 = C by simp [b]]
      exact ((good 1).1 z (Or.inr hz) p).trans (cap p)
    | succ n ih =>
      intro z hz p
      rw [show b (n+1) = b n * (1/2) by unfold b; rw [pow_succ,mul_assoc]]
      exact step_diff hd hr hm hn small a hz
        (fun _ h => (good (n+1)).1 _ (ray_mem hz h))
        (fun _ h => (good n).1 _ (ray_mem hz h))
        (ray_cont hz (good (n+1)).2.1) (ray_cont hz (good n).2.1) (nonneg n)
        (fun _ h => ih _ (scaled_mem hz ⟨h.1,h.2.le⟩)) p
  let F := fun k n z => P (n+1) z k - P n z k
  let w := fun z k => ∑' n, F k n z
  have limit (z) (hz : z ∈ Metric.ball (R : ℂ) R) (k : Lattice) :
      Tendsto (fun n => P n z k) atTop (𝓝 (w z k)) := by
    have sum : Summable (fun n => ‖F k n z‖) :=
      Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => inc n z hz k) geo
    have h := (hasSum_iff_tendsto_nat_of_summable_norm sum).mp sum.of_norm.hasSum
    simpa only [F, Finset.sum_range_sub (fun n => P n z k), show P 0 z k = 0 by rfl,
      sub_zero] using h
  refine ⟨M, w, hm, ?_, ?_, ?_⟩
  · intro z hz k
    exact le_of_tendsto (limit z hz k).norm (Eventually.of_forall fun n => (good n).1 z (Or.inr hz) k)
  · intro k
    exact Complex.differentiableOn_tsum_of_summable_norm (F := F k) geo
      (fun n => ((good (n+1)).2.2 k).sub ((good n).2.2 k)) Metric.isOpen_ball
      (fun n z h => inc n z h k)
  intro t ht k
  have sub : Icc 0 t ⊆ Ico 0 (2*R) := fun _ hx => ⟨hx.1,hx.2.trans_lt ht.2⟩
  exact tendsto_nhds_unique (picard_tendsto hd ht.1 (ht.2.trans_le hr) ha hna hs u
    (fun x hx => hu x (sub hx)) (fun p => (hc p).mono sub)
    (fun x hx => hf x ⟨hx.1,hx.2.trans_lt ht.2⟩) k) (limit t (disc_real ht) k)

/-- Restrict a single row of the common extension to the real diameter. -/
theorem continuation (hR : 0 < R) (hd : 0 < δ) (hr : 2 * R ≤ δ ^ 2)
    (ha : Summable A) (hna : ∀ p, 0 ≤ A p) (hs : δ * (∑' p, A p) ≤ 1/8)
    (u : ℂ → Coeffs) (hu : ∀ t ∈ Ico (0:ℝ) (2*R), ∀ k, ‖u t k‖ ≤ A k)
    (hc : ∀ k, ContinuousOn (fun t : ℝ => u t k) (Ico 0 (2*R)))
    (hf : ∀ t ∈ Ioo (0:ℝ) (2*R), ∀ k, u t k = step (u 0) u t k) (k : Lattice) :
    AnalyticOnNhd ℝ (fun t : ℝ => u t k) (Ioo 0 (2*R)) := by
  obtain ⟨_, w, _, _, hw, same⟩ := disc hR hd hr ha hna hs u hu hc hf
  exact restrict_analytic (hw k) (fun t ht => same t ht k)

end
end APulso.TimeContinuation
