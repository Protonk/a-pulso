import APulso.ExactDates

/-! A compact family of positive, strictly ordered schedules admits a
single scale. The coefficients given by Cramer's rule vary continuously
with both dates and targets. Bound the release price before choosing
either of them. -/

namespace APulso.Slice.Late
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure Toromi.GlobalControl
open Set Filter Real Matrix
open scoped Topology
noncomputable section

variable {m n : ℕ} {B r a : ℝ} {P : Type*} [TopologicalSpace P]

private theorem compact_cargo [CompactSpace P] {f : ℤ → ℂ} {g : Fin n → ℤ → ℂ}
    (hf : Band f) (hg : ∀ i, Band (g i))
    (cheap : 3 * minusOne hf.shear.val < allowance B)
    {x : P → Fin n → ℝ} (hx : Continuous x) :
    ∃ c : ℝ, 0 < c ∧ ∀ p, 3 * minusOne (hf.pair (Band.combine hg (c • x p))).val
      < allowance B := by
  let e (l i : Fin n) : ℝ := if i = l then 1 else 0
  have id_fit (z : Fin n → ℝ) : fit e z = z := by
    funext i
    simp [fit,e]
  let w (l : Fin n) := minusOne (Band.combine hg (e l)).cargo.val
  have cont : Continuous (fun p => ∑ l, |x p l| * w l) :=
    continuous_finsetSum _ (fun l _ => ((continuous_apply l).comp hx).abs.mul_const (w l))
  obtain ⟨M,bound⟩ := isCompact_univ.bddAbove_image cont.continuousOn
  have lim : ∀ᶠ c : ℝ in 𝓝 0, 3 * (minusOne hf.shear.val + |c| * M) < allowance B :=
    (show Continuous (fun c => 3 * (minusOne hf.shear.val + |c| * M))
      by fun_prop).continuousAt.eventually (gt_mem_nhds (by simpa using cheap))
  have pos : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c := self_mem_nhdsWithin
  obtain ⟨c,hc,ok⟩ := (pos.and (mem_nhdsWithin_of_mem_nhds lim)).exists
  refine ⟨c,hc,fun p => ?_⟩
  let mix := Band.combine hg (c • x p)
  have size : minusOne mix.cargo.val ≤ |c| * M := by
    have h := cargo_fit hg e (c • x p)
    rw [id_fit] at h
    apply h.trans
    have le : ∑ l, |x p l| * w l ≤ M := bound ⟨p,mem_univ _,rfl⟩
    simpa only [Pi.smul_apply,smul_eq_mul,abs_mul,mul_assoc,Finset.mul_sum,w] using
      mul_le_mul_of_nonneg_left le (abs_nonneg c)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((NegativeBound.state hf.shear).add ((NegativeBound.state mix.cargo).mono size)).total
    (by norm_num : (0:ℝ) ≤ 3)) ok

private theorem continuous_table (live : ∀ i : Fin (m+1), 0 < observable (input r a i))
    {d : P → Fin m → ℝ} (hd : Continuous d) (pos : ∀ p i, 0 < d p i) :
    Continuous (fun p => table r a (d p)) := by
  apply continuous_matrix
  intro i j
  cases i using Fin.cases with
  | zero => exact continuous_const
  | succ i =>
    have c : Continuous (fun p => d p i) := (continuous_apply i).comp hd
    apply continuous_iff_continuousAt.mpr
    intro p
    have hp := pos p i
    have reach := (exactWeight _).global_of_pos (live j) (d p i + 1) (by positivity)
    have signal := (sineMode.signal_cont reach).continuousAt
      (Icc_mem_nhds hp (lt_add_one _))
    exact (Real.continuous_exp.continuousAt.mul signal).comp (x := p) c.continuousAt

/-- The scale is chosen once for all the dates in a compact family
and all targets of magnitude at most one. -/
theorem scale_compact {D : Set (Fin m → ℝ)} (hr : r ≠ 0) (small : |r| < 1/4)
    (cheap : 3 * minusOne (wind r).shear.val < allowance B)
    (compact : IsCompact D) (ord : ∀ d ∈ D, StrictMono d)
    (pos : ∀ d ∈ D, ∀ i, 0 < d i) :
    ∃ c : ℝ, 0 < c ∧ ∀ d ∈ D, ∀ y : Fin m → ℝ, (∀ i, |y i| ≤ 1) →
      ∃ b : Fin (m+1) → ℝ, FixedRecord B c d y (release r b) := by
  obtain ⟨a,ha,live⟩ := live_inputs m cheap
  have price := cheap.trans_le ((min_le_right _ _).trans (sub_le_self _ (exp_pos _).le))
  let K := D ×ˢ Icc (-1 : Fin m → ℝ) 1
  let : CompactSpace K := isCompact_iff_compactSpace.mp (compact.prod isCompact_Icc)
  let A (p : K) := table r a p.1.1
  let v (p : K) : Fin (m+1) → ℝ := Fin.cons 0 p.1.2
  have det (p : K) : (A p).det ≠ 0 :=
    table_det hr small price ha.ne' live (ord _ p.2.1) (pos _ p.2.1)
  have hA : Continuous A := continuous_table live continuous_subtype_val.fst
    (fun p => pos _ p.2.1)
  have hv : Continuous v := by
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_const
    | succ i => exact (continuous_apply i).comp continuous_subtype_val.snd
  let x (p : K) := (A p).det⁻¹ • (A p).cramer (v p)
  have cont : Continuous x := (hA.matrix_det.inv₀ det).smul (hA.matrix_cramer hv)
  obtain ⟨c,hc,bound⟩ := compact_cargo (wind r) (row_band a) cheap cont
  refine ⟨c,hc,fun d hd y hy => ?_⟩
  let p : K := ⟨(d,y),hd,fun i => (abs_le.mp (hy i)).1,fun i => (abs_le.mp (hy i)).2⟩
  let b := c • x p
  have eq : table r a d *ᵥ b = c • v p := by
    change A p *ᵥ (c • ((A p).det⁻¹ • (A p).cramer (v p))) = _
    rw [mulVec_smul,mulVec_smul,mulVec_cramer,inv_smul_smul₀ (det p)]
  let u := (wind r).pair (Band.combine (row_band a) b)
  have cost : 3 * minusOne u.val < allowance B := bound p
  have floor : exp (-B) < observable u := by
    apply lt_of_lt_of_le _ (terminal_floor u)
    linarith only [(lt_min_iff.mp cost).2]
  have full := (exp_pos _).trans floor
  refine ⟨a • b,?_⟩
  rw [release_smul]
  change FixedRecord B c d y ((wind r).pair (Band.combine (row_band a) b))
  refine ⟨(lt_min_iff.mp cost).1,floor,start _ _,?_,fun i => ?_⟩
  · rw [Band.amplitude_combine _ _ _ live full]
    have e := congrFun eq 0
    rw [table_zero] at e
    simpa only [Pi.smul_apply,smul_eq_mul,v,Fin.cons_zero,mul_zero] using! e
  rw [Band.center_combine _ _ _ live full (pos d hd i).le]
  have e := congrFun eq i.succ
  rw [table_date] at e
  exact e

end
end APulso.Slice.Late
