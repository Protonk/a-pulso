import APulso.SpatialHeat
import APulso.TimeContinuation

/-! The spatial weight is propagated by the same Picard iteration used
on a complex time disc. Only real times are weighted. -/

namespace APulso.TimeContinuation
open Toromi Toromi.Sobolev Toromi.PeriodicStability Set Filter Topology
noncomputable section

variable {T : ℝ} {M A : Lattice → ℝ} {a : Coeffs}

private theorem split_weight (x : ℝ) (k p : Lattice) :
    Real.exp (Real.sqrt x * length k) ≤
      Real.exp (Real.sqrt x * length p) * Real.exp (Real.sqrt x * length (k-p)) := by
  have add : vector k = vector p + vector (k-p) := by
    ext i
    fin_cases i <;> simp [vector]
  rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  unfold length
  rw [add]
  exact norm_add_le ..

/-- A common majorant for the spatially weighted iterates, up to and
including the last real time. Only the launch is used here. -/
theorem weighted_picard (hm : Summable M) (hn : ∀ k, 0 ≤ M k)
    (hs : ∀ k, Real.exp (1/4) * ‖a k‖ +
      Real.sqrt (2 * Real.exp 1 * T) * ∑' p, M p * M (k-p) ≤ M k)
    (n : ℕ) (x : ℝ) (hx : x ∈ Icc 0 T) (k : Lattice) :
    Real.exp (Real.sqrt x * length k) * ‖picard a n x k‖ ≤ M k := by
  induction n generalizing x k with
  | zero => simpa only [picard, norm_zero, mul_zero] using hn k
  | succ n ih =>
    rw [picard, step]
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (Real.exp_pos _).le).trans ?_
    rw [mul_add]
    refine le_trans (add_le_add (weighted_initial_bound hx.1 k _) ?_) (hs k)
    apply weighted_ray_bound hx.1 hx.2 k
      (tsum_nonneg fun p => mul_nonneg (hn p) (hn (k-p)))
    intro s h
    have mem : s*x ∈ Icc 0 T :=
      ⟨mul_nonneg h.1.le hx.1,(mul_le_of_le_one_left hx.1 h.2.le).trans hx.2⟩
    rw [show s • (x:ℂ) = ((s*x:ℝ):ℂ) by simp [Complex.real_smul]]
    exact weighted_quad_bound (fun j => Real.one_le_exp_iff.mpr
      (mul_nonneg (Real.sqrt_nonneg _) (show 0 ≤ length j from norm_nonneg _)))
      (split_weight (s*x)) hm (ih _ mem) k

/-- One summable envelope works at every elapsed time, so each row may
choose a separate time. The comparison to the given solution uses only
the unweighted equation on the closed segment. -/
theorem weighted_envelope (hT : 0 < T) (ha : Summable A) (hna : ∀ k, 0 ≤ A k)
    (small : Real.sqrt (2 * Real.exp 1 * T) * (Real.exp (1/4) * ∑' k, A k) ≤ 1/8)
    (u : ℂ → Coeffs) (hu : ∀ x ∈ Icc (0:ℝ) T, ∀ k, ‖u x k‖ ≤ A k)
    (hc : ∀ k, ContinuousOn (fun x : ℝ => u x k) (Icc 0 T))
    (hf : ∀ x ∈ Ioc (0:ℝ) T, ∀ k, u x k = step (u 0) u x k) :
    ∃ M : Lattice → ℝ, Summable M ∧
      (∑' k, M k) ≤ 2 * Real.exp (1/4) * ∑' k, A k ∧
      ∀ x ∈ Icc (0:ℝ) T, ∀ k, Real.exp (Real.sqrt x * length k) * ‖u x k‖ ≤ M k := by
  let B (k) := Real.exp (1/4) * A k
  have hB : Summable B := ha.mul_left _
  have nn (k) : 0 ≤ B k := mul_nonneg (Real.exp_pos _).le (hna k)
  have larger (k) : A k ≤ B k :=
    le_mul_of_one_le_left (hna k) (Real.one_le_exp_iff.mpr (by norm_num))
  let δ := Real.sqrt (2 * Real.exp 1 * T)
  have hd : 0 < δ := by unfold δ; positivity
  have short : T < δ^2 := by
    rw [show δ^2 = _ from Real.sq_sqrt (show 0 ≤ 2 * Real.exp 1 * T by positivity)]
    exact lt_mul_of_one_lt_left hT (by linarith [Real.add_one_le_exp 1])
  have hs : δ * (∑' k, B k) ≤ 1/8 := by unfold B; rw [tsum_mul_left]; exact small
  obtain ⟨M,hm,mass,le,env⟩ := exists_majorant hB nn hd hs
  have launch (k) : ‖u 0 k‖ ≤ A k := by simpa using hu 0 ⟨le_rfl,hT.le⟩ k
  have weighted := weighted_picard (a := u 0) (T := T) hm (fun k => (nn k).trans (le k))
    (fun k => (add_le_add (mul_le_mul_of_nonneg_left (launch k) (Real.exp_pos _).le)
      le_rfl).trans (env k))
  refine ⟨M,hm,?_,?_⟩
  · unfold B at mass
    rwa [tsum_mul_left,← mul_assoc] at mass
  intro x hx k
  rcases hx.1.eq_or_lt with h|h
  · subst x
    simpa using ((launch k).trans (larger k)).trans (le k)
  have sub : Icc 0 x ⊆ Icc 0 T := Icc_subset_Icc_right hx.2
  have lim := picard_tendsto hd h (hx.2.trans_lt short) hB nn hs u
    (fun q hq j => (hu q (sub hq) j).trans (larger j)) (fun j => (hc j).mono sub)
    (fun q hq => hf q ⟨hq.1,hq.2.trans hx.2⟩) k
  exact le_of_tendsto (lim.norm.const_mul _) (Eventually.of_forall fun n => weighted n x hx k)

end
end APulso.TimeContinuation
