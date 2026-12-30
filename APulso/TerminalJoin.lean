import APulso.Continuation
import APulso.TerminalRows
import APulso.TerminalProbe

/-! Joining a forced path at a finite terminal date. One recurring
bound on the third-order norm suffices. The path need not have a
designated value at the missing date. -/

namespace APulso.TerminalJoin
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Brocot Set Filter
open scoped Topology
noncomputable section

/-- Every prefix ending strictly before T solves the same equation. -/
def Before (u g : ℝ → State) (s T : ℝ) : Prop :=
  ∀ t ∈ Ico s T, Arc u (fun r => (g r).val) s t

/-- The continuation must agree with the given motion on its whole
domain. The arbitrary value assigned to u T plays no role. -/
def Joins (u g : ℝ → State) (s T : ℝ) : Prop :=
  ∃ v, EqOn v u (Ico s T) ∧ Arc v (fun r => (g r).val) s T

/-- There is a single bound, met at dates arbitrarily near T. -/
def Cofinal (u : ℝ → State) (s T : ℝ) : Prop :=
  ∃ K : ℝ, ∀ r < T, ∃ t ∈ Ico s T, r < t ∧ ‖hilbert3 (u t)‖ ≤ K

variable {u g : ℝ → State} {s T : ℝ}

theorem Joins.bound (h : Joins u g s T) :
    ∃ K : ℝ, ∀ t ∈ Ico s T, ‖hilbert3 (u t)‖ ≤ K := by
  obtain ⟨v,eq,arc⟩ := h
  obtain ⟨K,bound⟩ := isCompact_Icc.bddAbove_image arc.regular.norm
  refine ⟨K,fun t ht => ?_⟩
  rw [← eq ht]
  exact bound (mem_image_of_mem _ (Ico_subset_Icc_self ht))

theorem Joins.cofinal (h : Joins u g s T) (st : s < T) : Cofinal u s T := by
  obtain ⟨K,bound⟩ := h.bound
  refine ⟨K,fun r hr => ?_⟩
  obtain ⟨t,lo,hi⟩ := exists_between (max_lt st hr)
  obtain ⟨gt,rt⟩ := max_lt_iff.mp lo
  exact ⟨t,⟨gt.le,hi⟩,rt,bound _ ⟨gt.le,hi⟩⟩

/-- Use the common local lifespan at one sufficiently late bounded
sample. Shift the force so that the initial date s is arbitrary. -/
theorem Cofinal.joins (h : Cofinal u s T) (st : s < T)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc s T)) (past : Before u g s T) :
    Joins u g s T := by
  obtain ⟨K,samples⟩ := h
  let G (t : ℝ) := g (s+t)
  have cG : ContinuousOn (fun t => hilbert5 (G t)) (Icc 0 (T-s)) := by
    apply cg.comp (f := fun t => s+t) (by fun_prop)
    intro t ht
    exact ⟨le_add_of_nonneg_right ht.1,by linarith only [ht.2]⟩
  obtain ⟨δ,hδ,loc⟩ := forced_local (sub_nonneg.mpr st.le) cG K
  obtain ⟨t,ht,near,small⟩ := samples (T-δ) (sub_lt_self _ hδ)
  obtain ⟨V,start,step⟩ := loc (t-s) ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2.le s⟩ _ small
  rw [min_eq_right (by linarith only [near] : T-s ≤ t-s+δ)] at step
  have arc : Arc (fun r => V (r-s)) (fun r => (g r).val) t T := by
    constructor
    · exact step.regular.comp (f := fun r => r-s) (by fun_prop)
        (fun r hr => ⟨sub_le_sub_right hr.1 s,sub_le_sub_right hr.2 s⟩)
    intro r hr k
    have shift : HasDerivWithinAt (fun y => y-s) 1 (Ici r) r :=
      ((hasDerivAt_id r).sub_const s).hasDerivWithinAt
    have eq := (step.equation (r-s) ⟨sub_le_sub_right hr.1 s,sub_lt_sub_right hr.2 s⟩ k).scomp
      r shift (fun y (hy : r ≤ y) => sub_le_sub_right hy s)
    rw [one_smul, show G (r-s) = g r by unfold G; rw [add_sub_cancel]] at eq
    exact eq
  obtain ⟨v,init,full⟩ := (past t ht).glue arc ht.1 ht.2.le start.symm
  refine ⟨v,?_,full⟩
  intro r hr
  exact ((full.restrict le_rfl hr.2.le).unique (past r hr) init) ⟨hr.1,le_rfl⟩

theorem criterion (st : s < T)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc s T)) (past : Before u g s T) :
    Joins u g s T ↔ Cofinal u s T :=
  ⟨fun h => h.cofinal st,fun h => h.joins st cg past⟩

/-- Any family of samples approaching T from below gives the same
criterion. The dates need not be monotone and only a frequent bound
among them is needed. -/
theorem samples {ι : Type*} {l : Filter ι} [l.NeBot] {τ : ι → ℝ}
    (st : s < T) (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc s T))
    (past : Before u g s T) (dates : Tendsto τ l (𝓝[<] T)) :
    Joins u g s T ↔ ∃ K : ℝ, ∃ᶠ i in l, ‖hilbert3 (u (τ i))‖ ≤ K := by
  constructor
  · intro h
    obtain ⟨K,bound⟩ := h.bound
    refine ⟨K,Eventually.frequently ?_⟩
    filter_upwards [dates.eventually (eventually_mem_set.mpr (Ico_mem_nhdsLT st))] with i hi
    exact bound _ hi
  rintro ⟨K,frequent⟩
  apply (criterion st cg past).mpr
  refine ⟨K,fun r hr => ?_⟩
  have late := dates.eventually (eventually_mem_set.mpr (Ioo_mem_nhdsLT (max_lt st hr)))
  obtain ⟨i,small,hi⟩ := (frequent.and_eventually late).exists
  obtain ⟨lo,gt⟩ := max_lt_iff.mp hi.1
  exact ⟨τ i,⟨lo.le,hi.2⟩,gt,small⟩

/-- On failure every fixed third-order threshold is eventually exceeded
at all dates, including dates between samples. -/
theorem escape (st : s < T)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc s T)) (past : Before u g s T)
    (miss : ¬ Joins u g s T) :
    Tendsto (fun t => ‖hilbert3 (u t)‖) (𝓝[<] T) atTop := by
  have h := mt (criterion st cg past).mpr miss
  unfold Cofinal at h
  push Not at h
  refine tendsto_atTop.mpr fun K => ?_
  obtain ⟨r,hr,high⟩ := h K
  filter_upwards [Ico_mem_nhdsLT st, Ioo_mem_nhdsLT hr] with t ht gt
  exact (high t ht gt.1).le

/-- Energy bounds every fixed finite part in the third-order norm,
even when the full norm diverges. -/
theorem head_bound (h : TerminalRows.Run u g s T) (F : Finset Lattice) :
    ∃ B : ℝ, ∀ t ∈ Ico s T, (∑ k ∈ F, ‖hilbert3 (u t) k‖ ^ 2) ≤ B := by
  let M := Real.sqrt (RelayLate.reserve (u s) g s T)
  refine ⟨∑ k ∈ F, (length k ^ 3 * M)^2, fun t ht => Finset.sum_le_sum ?_⟩
  intro k _
  change ‖length k ^ 3 • (u t).val k‖ ^ 2 ≤ _
  have hk : 0 ≤ length k := norm_nonneg _
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hk 3)]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (h.row ht k) (by positivity)) 2

/-- At a failed join the squared third-order norm outside every
fixed finite list eventually exceeds each prescribed threshold. -/
theorem escape_outside (st : s < T)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc s T)) (past : Before u g s T)
    (miss : ¬ Joins u g s T) (F : Finset Lattice) :
    Tendsto (fun t => TerminalMass.tail (hilbert3 (u t)) F) (𝓝[<] T) atTop := by
  obtain ⟨B,head⟩ := head_bound (show TerminalRows.Run u g s T from ⟨st,cg,past⟩) F
  refine tendsto_atTop.mpr fun K => ?_
  have late := (escape st cg past miss).eventually (eventually_ge_atTop (Real.sqrt (K+B)))
  filter_upwards [Ico_mem_nhdsLT st,late] with t ht high
  rw [TerminalMass.tail_eq]
  have large := (Real.sqrt_le_iff.mp high).2
  linarith only [large, head t ht]

/-- The large sum is witnessed at each sufficiently late date on a
finite set disjoint from the prescribed one. The witness may vary. -/
theorem fresh (run : TerminalRows.Run u g s T) (miss : ¬ Joins u g s T)
    (F : Finset Lattice) (K : ℝ) :
    ∀ᶠ t in 𝓝[<] T, ∃ G : Finset Lattice, Disjoint G F ∧
      K < ∑ k ∈ G, length k ^ 6 * ‖(u t).val k‖ ^ 2 := by
  have high := escape_outside run.lt run.force run.arc miss F
  filter_upwards [high.eventually (eventually_gt_atTop K)] with t ht
  have sum := ((TerminalMass.squares (hilbert3 (u t))).summable.subtype
    {k | k ∉ F}).hasSum
  obtain ⟨A,hA⟩ := (sum.eventually (lt_mem_nhds ht)).exists
  let i : {k // k ∉ F} → Lattice := Subtype.val
  refine ⟨A.image i, Finset.disjoint_left.mpr ?_, ?_⟩
  · intro k hk
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hk
    exact j.property
  rw [Finset.sum_image (show Function.Injective i from Subtype.val_injective).injOn]
  refine lt_of_lt_of_eq hA (Finset.sum_congr rfl ?_)
  intro k _
  change ‖length (i k) ^ 3 • (u t).val (i k)‖ ^ 2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← pow_mul]

/-- Even for a supplied candidate state, the identification of its
coefficients and the ability to reach it are separate conditions. -/
theorem join_at (run : TerminalRows.Run u g s T) (a : State) :
    (∃ v, EqOn v u (Ico s T) ∧ Arc v (fun r => (g r).val) s T ∧ v T = a) ↔
      TerminalRows.trace u T = a.val ∧ Cofinal u s T := by
  constructor
  · rintro ⟨v,agree,arc,rfl⟩
    exact ⟨run.trace_eq agree arc, Joins.cofinal ⟨v,agree,arc⟩ run.lt⟩
  rintro ⟨eq,samples⟩
  obtain ⟨v,agree,arc⟩ := samples.joins run.lt run.force run.arc
  exact ⟨v,agree,arc,Subtype.ext ((run.trace_eq agree arc).symm.trans eq)⟩

end
end APulso.TerminalJoin
