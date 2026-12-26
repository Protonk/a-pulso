import APulso.SineRows
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! At a positive clock the first m derivatives of the measured row,
starting at order zero, determine the first m rows. Each step uses
the derivative of the current row and the nonzero upper coupling. -/

namespace APulso.Slice.Exact
open Set Filter
open scoped ContDiff Topology
noncomputable section

variable {r t : ℝ} {hr : r ≠ 0} {v : Trace} {m : ℕ}

private theorem jets_mul {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ ∞ f t) (hg : ContDiffAt ℝ ∞ g t)
    (jets : ∀ k < m, iteratedDeriv k g t = 0) :
    ∀ k < m, iteratedDeriv k (fun s => f s * g s) t = 0 := by
  intro k hk
  rw [iteratedDeriv_fun_mul (contDiffAt_infty.mp hf k) (contDiffAt_infty.mp hg k)]
  exact Finset.sum_eq_zero fun i _ => by rw [jets (k-i) (by omega),mul_zero]

/-- A smooth factor nonzero at the clock preserves the order of vanishing. -/
theorem jets_mul_iff {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ ∞ f t) (hg : ContDiffAt ℝ ∞ g t) (nz : f t ≠ 0) :
    (∀ k < m, iteratedDeriv k (fun s => f s * g s) t = 0) ↔
      (∀ k < m, iteratedDeriv k g t = 0) := by
  refine ⟨fun jets k hk => ?_,jets_mul hf hg⟩
  have eq : g =ᶠ[𝓝 t] fun s => (f s)⁻¹ * (f s * g s) := by
    filter_upwards [hf.continuousAt.eventually_ne nz] with s hs
    rw [inv_mul_cancel_left₀ hs]
  rw [eq.iteratedDeriv_eq k]
  exact jets_mul (hf.inv nz) (hf.mul hg) jets k hk

private theorem smooth_rates (hr : r ≠ 0) (j : ℕ) (n : ℕ∞ω) :
    ContDiff ℝ n ((rates hr).lower j) ∧ ContDiff ℝ n ((rates hr).diagonal j) ∧
      ContDiff ℝ n ((rates hr).upper j) := by
  by_cases h : j = 0 <;> simp only [rates,h,↓reduceIte] <;>
    exact ⟨by fun_prop,by fun_prop,by fun_prop⟩

theorem Evolves.smoothOn (hv : Evolves (rates hr) v) (j : ℕ) :
    ContDiffOn ℝ ∞ (v j) (Ioi 0) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing j with
  | zero => simpa using (hv.cont j).mono Ioi_subset_Ici_self
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun t ht => (hv.law j t ht).differentiableAt.differentiableWithinAt,by simp,?_⟩
    obtain ⟨a,b,c⟩ := smooth_rates hr j n
    exact (((a.contDiffOn.mul (ih (j-1))).add (b.contDiffOn.mul (ih j))).add
      (c.contDiffOn.mul (ih (j+1)))).congr (fun t ht => (hv.law j t ht).deriv)

theorem Evolves.smooth (hv : Evolves (rates hr) v) (j : ℕ) (ht : 0 < t) :
    ContDiffAt ℝ ∞ (v j) t :=
  (hv.smoothOn j).contDiffAt (isOpen_Ioi.mem_nhds ht)

private theorem Evolves.next_jets (hv : Evolves (rates hr) v) (ht : 0 < t) (j : ℕ)
    (left : ∀ k < m, iteratedDeriv k (v (j-1)) t = 0)
    (mid : ∀ k < m+1, iteratedDeriv k (v j) t = 0) :
    ∀ k < m, iteratedDeriv k (v (j+1)) t = 0 := by
  obtain ⟨a,b,c⟩ := smooth_rates hr j ∞
  apply (jets_mul_iff c.contDiffAt (hv.smooth _ ht) ((rates hr).coupled j t ht)).mp
  have eq : deriv (v j) =ᶠ[𝓝 t] fun s => (rates hr).lower j s * v (j-1) s +
      (rates hr).diagonal j s * v j s + (rates hr).upper j s * v (j+1) s := by
    filter_upwards [lt_mem_nhds ht] with s hs using (hv.law j s hs).deriv
  intro k hk
  have d := mid (k+1) (Nat.succ_lt_succ hk)
  have p := a.contDiffAt.mul (hv.smooth (j-1) ht)
  have q := b.contDiffAt.mul (hv.smooth j ht)
  have w := c.contDiffAt.mul (hv.smooth (j+1) ht)
  rw [iteratedDeriv_succ',eq.iteratedDeriv_eq k,
    iteratedDeriv_fun_add (contDiffAt_infty.mp (p.add q) k) (contDiffAt_infty.mp w k),
    iteratedDeriv_fun_add (contDiffAt_infty.mp p k) (contDiffAt_infty.mp q k),
    jets_mul a.contDiffAt (hv.smooth _ ht) left k hk,
    jets_mul b.contDiffAt (hv.smooth _ ht) mid k (by omega),zero_add,zero_add] at d
  exact d

theorem Evolves.rows_of_jets (hv : Evolves (rates hr) v) (ht : 0 < t)
    (jets : ∀ k < m, iteratedDeriv k (v 0) t = 0) (i : ℕ) (hi : i < m) :
    v i t = 0 := by
  have vanish (j : ℕ) (hj : j < m) : ∀ k < m-j, iteratedDeriv k (v j) t = 0 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => exact jets
      | succ j =>
        apply hv.next_jets ht j
        · exact fun k hk => ih (j-1) (by omega) (by omega) k (by omega)
        exact fun k hk => ih j (by omega) (by omega) k (by omega)
  simpa using vanish i hi 0 (by omega)

end
end APulso.Slice.Exact
