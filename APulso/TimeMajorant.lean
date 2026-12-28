import Toromi.H3Product

namespace APulso.TimeContinuation
open Toromi Toromi.Sobolev Toromi.PeriodicStability
noncomputable section

private def conv (f g : Lattice → ℝ) (k : Lattice) := ∑' p, f p * g (k-p)

private theorem conv_summable {f g : Lattice → ℝ} (hf : Summable f) (hg : Summable g)
    (hnf : ∀ p, 0 ≤ f p) (hng : ∀ p, 0 ≤ g p) (k : Lattice) :
    Summable (fun p => f p * g (k-p)) := by
  have hg' : Summable (fun p => g (k-p)) := (Equiv.subLeft k).summable_iff.mpr hg
  have bound (p) : f p ≤ ∑' p, f p := hf.le_tsum p (fun q _ => hnf q)
  apply Summable.of_nonneg_of_le (fun p => mul_nonneg (hnf p) (hng (k-p)))
    (fun p => mul_le_mul_of_nonneg_right (bound p) (hng (k-p)))
    (hg'.mul_left (∑' p, f p))

private def route : Lattice × Lattice ≃ Lattice × Lattice where
  toFun x := (x.2, x.1-x.2)
  invFun x := (x.1+x.2, x.1)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

private theorem conv_mass {f g : Lattice → ℝ} (hf : Summable f) (hg : Summable g)
    (hnf : ∀ p, 0 ≤ f p) (hng : ∀ p, 0 ≤ g p) :
    Summable (fun k => conv f g k) ∧ (∑' k, conv f g k) = (∑' p, f p) * (∑' q, g q) := by
  have hp := hf.mul_of_nonneg hg hnf hng
  have hr := route.summable_iff.mpr hp
  have hrow : Summable (fun k : Lattice => ∑' p, f p * g (k-p)) := hr.prod
  have hsum : (∑' k, ∑' p, f p * g (k-p)) = (∑' p, f p) * (∑' q, g q) := by
    calc
      (∑' k, ∑' p, f p * g (k-p)) = ∑' x : Lattice × Lattice, f x.2 * g (x.1-x.2) := hr.tsum_prod.symm
      _ = ∑' x : Lattice × Lattice, f x.1 * g x.2 := by
        simpa [route] using route.tsum_eq (fun x => f x.1 * g x.2)
      _ = (∑' p, f p) * (∑' q, g q) := by
        symm
        exact tsum_mul_tsum_of_summable_norm hf.norm hg.norm
  exact ⟨hrow, by simpa [conv] using hsum⟩

private def iterate (A : Lattice → ℝ) (δ : ℝ) : ℕ → Lattice → ℝ
  | 0 => A
  | n+1 => fun k => A k + δ * conv (iterate A δ n) (iterate A δ n) k

open Filter Topology Set

/-- The positive scalar iterations increase mode by mode while their
sum stays at most twice the sum of the data. -/
theorem exists_majorant {A : Lattice → ℝ} (ha : Summable A) (hna : ∀ p, 0 ≤ A p)
    {δ : ℝ} (hd : 0 < δ) (hs : δ * (∑' p, A p) ≤ 1/8) :
    ∃ M : Lattice → ℝ, Summable M ∧ (∑' p, M p) ≤ 2 * (∑' p, A p) ∧
      (∀ p, A p ≤ M p) ∧ ∀ k, A k + δ * ∑' p, M p * M (k-p) ≤ M k := by
  let B := ∑' p, A p
  let U := iterate A δ
  have hb : 0 ≤ B := tsum_nonneg hna
  have recU (n) : U (n+1) = fun k => A k + δ * conv (U n) (U n) k := by
    unfold U
    rw [iterate]
  have bounds (n) : Summable (U n) ∧ (∀ p, 0 ≤ U n p) ∧ (∑' p, U n p) ≤ 2 * B := by
    induction n with
    | zero => exact ⟨ha,hna,show B ≤ 2*B by linarith⟩
    | succ n ih =>
      obtain ⟨summ,tot⟩ := conv_mass ih.1 ih.1 ih.2.1 ih.2.1
      rw [recU]
      refine ⟨ha.add (summ.mul_left δ),fun k => add_nonneg (hna k) (mul_nonneg hd.le
        (tsum_nonneg fun p => mul_nonneg (ih.2.1 p) (ih.2.1 (k-p)))),?_⟩
      rw [ha.tsum_add (summ.mul_left δ),tsum_mul_left,tot,←sq]
      have pos : 0 ≤ ∑' p, U n p := tsum_nonneg ih.2.1
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos ih.2.2 2) hd.le
      change B + δ * (∑' p, U n p)^2 ≤ _
      change δ * B ≤ _ at hs
      nlinarith [mul_le_mul_of_nonneg_right hs hb]
  have mono (k) : Monotone (fun n => U n k) := by
    apply monotone_nat_of_le_succ
    intro n
    induction n generalizing k with
    | zero =>
      rw [recU]
      exact le_add_of_nonneg_right (mul_nonneg hd.le
        (tsum_nonneg fun p => mul_nonneg (hna p) (hna (k-p))))
    | succ n ih =>
      simp only [recU (n+1)]
      conv_lhs => rw [recU n]
      have c (j) := conv_summable (bounds j).1 (bounds j).1 (bounds j).2.1 (bounds j).2.1 k
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((c n).tsum_le_tsum (fun p => mul_le_mul (ih p) (ih (k-p))
          ((bounds n).2.1 _) ((bounds (n+1)).2.1 _)) (c (n+1))) hd.le)
  let M := fun k => ⨆ n, U n k
  have bounded (k) : BddAbove (range fun n => U n k) := by
    refine ⟨2*B,forall_mem_range.mpr fun n => ?_⟩
    exact ((bounds n).1.le_tsum k fun p _ => (bounds n).2.1 p).trans (bounds n).2.2
  have le (n k) : U n k ≤ M k := le_ciSup (bounded k) n
  have lim (k) : Tendsto (fun n => U n k) atTop (𝓝 (M k)) :=
    tendsto_atTop_ciSup (mono k) (bounded k)
  have pos (k) := (hna k).trans (le 0 k)
  have mass (s : Finset Lattice) : ∑ p ∈ s, M p ≤ 2*B :=
    le_of_tendsto (tendsto_finsetSum s (fun p _ => lim p))
      (Eventually.of_forall fun n => ((bounds n).1.sum_le_tsum s
        (fun p _ => (bounds n).2.1 p)).trans (bounds n).2.2)
  have hm : Summable M := summable_of_sum_le pos mass
  refine ⟨M,hm,hm.tsum_le_of_sum_le mass,le 0,fun k => ?_⟩
  have convLim := tendsto_tsum_of_dominated_convergence (conv_summable hm hm pos pos k)
    (fun p => (lim p).mul (lim (k-p))) (Eventually.of_forall fun n p => by
      rw [Real.norm_of_nonneg (mul_nonneg ((bounds n).2.1 p) ((bounds n).2.1 (k-p)))]
      exact mul_le_mul (le n p) (le n (k-p)) ((bounds n).2.1 _) (pos _))
  exact le_of_tendsto ((convLim.const_mul δ).const_add (A k))
    (Eventually.of_forall fun n => by
      have h := le (n+1) k
      rw [recU] at h
      exact h)

end
end APulso.TimeContinuation
