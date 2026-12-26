import APulso.OrderComparison
import APulso.FiniteReadings

/-! On bounded pulses, every even order supplies a new linear
measurement. A last short interval separates the lowest order in
any proposed finite relation from all the others. -/

namespace APulso.Nine.Pulse
open Set Filter Spread
open scoped Topology
noncomputable section

variable {s H A : ℝ}

def measurement (s H A : ℝ) (j : ℕ) (a : Pulse s H A) : ℝ :=
  order a.f s (2*j) 1 H

private theorem late_pulses (st : s < H) (pos : 0 < A) :
    ∃ f : ℝ → Pulse s H A, ∀ᶠ r in 𝓝[<] H, r ∈ Icc s H ∧
      (∀ x, 0 ≤ (f r).f x) ∧ EqOn (f r).f 0 (Icc s r) ∧
      ∀ j, 0 < measurement s H A j (f r) := by
  have ex (r : ℝ) : ∃ a : Pulse s H A, r ∈ Ico s H → (∀ x, 0 ≤ a.f x) ∧ a.Begins r := by
    by_cases h : r ∈ Ico s H
    · obtain ⟨a,ha⟩ := bump pos h.1 h.2
      exact ⟨a,fun _ => ha⟩
    obtain ⟨a,_⟩ := bump pos le_rfl st
    exact ⟨a,fun h' => (h h').elim⟩
  choose f hf using ex
  refine ⟨f,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds st)]
    with r hr hr'
  have h : r ∈ Ico s H := ⟨le_of_lt hr',hr⟩
  obtain ⟨ha,early,d,dh,_,x,hx,hit⟩ := hf r h
  refine ⟨⟨h.1,h.2.le⟩,ha,fun u hu => early u hu.2,fun j => ?_⟩
  have hh := positive (f r).continuous ha st
    ⟨x,⟨hx.1,(hx.2.trans dh).le⟩,hit⟩ (2*j) 1 (by omega)
  rwa [pair,order_parity _ s (2*j+1) 1 (by omega),add_zero] at hh

/-- No finite linear combination of the remaining even orders can
supply a missing one, even on bounded pulses with zero endpoint slopes. -/
theorem independent_orders (st : s < H) (pos : 0 < A) :
    LinearIndependent ℝ (measurement s H A) := by
  obtain ⟨f,hf⟩ := late_pulses st pos
  let L (j : ℕ) (r : ℝ) := measurement s H A j (f r)
  apply linearIndependent_iff'.mpr
  intro S w hw i hi
  by_contra bad
  let U := S.filter (fun j => w j ≠ 0)
  obtain ⟨j,hj,hmin⟩ := U.exists_min_image id ⟨i,Finset.mem_filter.mpr ⟨hi,bad⟩⟩
  obtain ⟨mem,nz⟩ := Finset.mem_filter.mp hj
  obtain ⟨C,_,bound⟩ := short_bounds s H j
  have ratio (k : ℕ) (jk : j < k) :
      Tendsto (fun r => L k r / L j r) (𝓝[<] H) (𝓝 0) := by
    let n := 2*k-2*j
    have ne : n ≠ 0 := by unfold n; omega
    have lim : Tendsto (fun r => (H-r)^n * C) (𝓝[<] H) (𝓝 0) := by
      have c : Continuous (fun r => (H-r)^n * C) := by fun_prop
      simpa [ne] using (c.continuousWithinAt (x := H) (s := Iio H)).tendsto
    apply squeeze_zero' _ _ lim
    · filter_upwards [hf] with r hr
      exact div_nonneg (hr.2.2.2 k).le (hr.2.2.2 j).le
    filter_upwards [hf] with r hr
    obtain ⟨h,ha,early,p⟩ := hr
    rw [div_le_iff₀ (p j)]
    have h' := bound (f r).f (f r).continuous ha r h early n 1 H (right_mem_Icc.mpr st.le)
    rw [show 2*j+n = 2*k by unfold n; omega] at h'
    exact h'
  let W (k : ℕ) := if k = j then w j else 0
  have term (k : ℕ) (hk : k ∈ S) :
      Tendsto (fun r => w k * (L k r / L j r)) (𝓝[<] H) (𝓝 (W k)) := by
    by_cases eq : k = j
    · subst k
      apply tendsto_const_nhds.congr'
      filter_upwards [hf] with r hr
      simp [W,div_self (show L j r ≠ 0 from (hr.2.2.2 j).ne')]
    by_cases z : w k = 0
    · simp [W,eq,z]
    have jk : j ≤ k := hmin k (Finset.mem_filter.mpr ⟨hk,z⟩)
    simpa [W,eq] using (ratio k (lt_of_le_of_ne jk (Ne.symm eq))).const_mul (w k)
  have lim := tendsto_finsetSum S term
  have sum : ∑ k ∈ S, W k = w j := by simp [W,mem]
  rw [sum] at lim
  apply nz
  apply tendsto_nhds_unique lim
  apply tendsto_const_nhds.congr'
  filter_upwards with r
  have zero := congrFun hw (f r)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at zero
  simp only [← mul_div_assoc, ← Finset.sum_div, L, zero, zero_div]

end
end APulso.Nine.Pulse
