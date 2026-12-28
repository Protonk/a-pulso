import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Finset.Sort

/-! Uniform zero counts for a compact family of scalar records. At each
launch and time, some order is nonzero. Keep that order nonzero on a
rectangle, use Rolle's theorem on its time slices, and add the bounds
over a finite cover. The orders can differ between rectangles. -/

namespace APulso
open Set Filter Topology
noncomputable section

namespace UniformZeros

variable {T : ℝ}

/-- Right derivatives suffice at the boundary. In the interior, integrate
the continuous derivative to recover a two-sided one. -/
private theorem interior_rate {v w : ℝ → ℝ} (cv : ContinuousOn v (Icc 0 T))
    (cw : ContinuousOn w (Icc 0 T))
    (law : ∀ s ∈ Ico 0 T, HasDerivWithinAt v (w s) (Ici s) s)
    {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt v (w t) t := by
  have sub {x : ℝ} (hx : x ∈ Ioo 0 T) : Icc 0 x ⊆ Icc 0 T := Icc_subset_Icc_right hx.2.le
  have eq (x : ℝ) (hx : x ∈ Ioo 0 T) : (∫ u in 0..x, w u) = v x - v 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1.le
      (cv.mono (sub hx)) (fun u hu => (law u ⟨hu.1.le,hu.2.trans hx.2⟩).Ioi_of_Ici)
      ((cw.mono (sub hx)).intervalIntegrable_of_Icc hx.1.le)
  have inner := cw.mono Ioo_subset_Icc_self
  have d := intervalIntegral.integral_hasDerivAt_right
    ((cw.mono (sub ht)).intervalIntegrable_of_Icc ht.1.le)
    (inner.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (inner.continuousAt (isOpen_Ioo.mem_nhds ht))
  apply (d.add_const (v 0)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx using by rw [eq x hx,sub_add_cancel]

/-- Each consecutive pair gives a root in the open gap. These roots
are distinct even when the original zeros include both endpoints. -/
private theorem gaps {f : ℕ → ℝ → ℝ} (cont : ∀ m, ContinuousOn (f m) (Icc 0 T))
    (law : ∀ m, ∀ t ∈ Ico 0 T, HasDerivWithinAt (f m) (f (m+1) t) (Ici t) t)
    {D : Set ℝ} (inside : D ⊆ Icc 0 T) (conv : D.OrdConnected)
    (m n : ℕ) (d : Fin (n+1) → ℝ) (ord : StrictMono d)
    (roots : ∀ i, d i ∈ D ∧ f m (d i) = 0) :
    ∃ t ∈ D, f (m+n) t = 0 := by
  induction n generalizing m with
  | zero => exact ⟨d 0,roots 0⟩
  | succ n ih =>
    have gap (i : Fin (n+1)) :
        ∃ t ∈ Ioo (d i.castSucc) (d i.succ), f (m+1) t = 0 := by
      have a := roots i.castSucc
      have b := roots i.succ
      apply exists_hasDerivAt_eq_zero (ord Fin.castSucc_lt_succ)
        ((cont m).mono ((conv.out a.1 b.1).trans inside)) (a.2.trans b.2.symm)
      intro t ht
      exact interior_rate (cont m) (cont _) (law m)
        ⟨(inside a.1).1.trans_lt ht.1,ht.2.trans_le (inside b.1).2⟩
    choose e slot zero using gap
    have strict : StrictMono e := by
      intro i j h
      exact ((slot i).2.trans_le (ord.monotone (Fin.succ_le_castSucc_iff.mpr h))).trans
        (slot j).1
    rw [show m+(n+1) = m+1+n by omega]
    exact ih (m+1) e strict fun i =>
      ⟨conv.out (roots i.castSucc).1 (roots i.succ).1 (Ioo_subset_Icc_self (slot i)),zero i⟩

variable {X : Type*} {K : Set X} {g : ℕ → X → ℝ → ℝ}

private def Count (K : Set X) (f : X → ℝ → ℝ) (U : Set (X × ℝ)) : Prop :=
  ∃ N : ℕ, ∀ k ∈ K, ∀ S : Finset ℝ, (∀ t ∈ S, (k,t) ∈ U ∧ f k t = 0) → S.card ≤ N

private theorem combine {f : X → ℝ → ℝ} {U V : Set (X × ℝ)}
    (u : Count K f U) (v : Count K f V) : Count K f (U ∪ V) := by
  classical
  obtain ⟨n,a⟩ := u
  obtain ⟨m,b⟩ := v
  refine ⟨n+m,fun k hk S roots => ?_⟩
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun t => (k,t) ∈ U)]
  apply Nat.add_le_add (a k hk _ ?_) (b k hk _ ?_)
  · intro t ht
    obtain ⟨h,w⟩ := Finset.mem_filter.mp ht
    exact ⟨w,(roots t h).2⟩
  intro t ht
  obtain ⟨h,w⟩ := Finset.mem_filter.mp ht
  exact ⟨(roots t h).1.resolve_left w,(roots t h).2⟩

private theorem rectangle [TopologicalSpace X]
    (cont : ∀ n, ContinuousOn (fun p : X × ℝ => g n p.1 p.2) (K ×ˢ Icc 0 T))
    (law : ∀ n, ∀ k ∈ K, ∀ t ∈ Ico 0 T, HasDerivWithinAt (g n k) (g (n+1) k t) (Ici t) t)
    {k : X} {t : ℝ} (h : (k,t) ∈ K ×ˢ Icc 0 T) {n : ℕ} (hit : g n k t ≠ 0) :
    ∃ U ∈ 𝓝[K ×ˢ Icc 0 T] (k,t), Count K (g 0) U := by
  have nz : {p : X × ℝ | g n p.1 p.2 ≠ 0} ∈ 𝓝[K ×ˢ Icc 0 T] (k,t) :=
    cont n (k,t) h (isOpen_ne.mem_nhds hit)
  obtain ⟨A,a,B,b,box⟩ := mem_nhdsWithin_prod_iff.mp nz
  obtain ⟨W,op,mem,sub⟩ := mem_nhdsWithin.mp b
  obtain ⟨l,r,intr,narrow⟩ := mem_nhds_iff_exists_Ioo_subset.mp (op.mem_nhds mem)
  let D := Ioo l r ∩ Icc 0 T
  have d : D ∈ 𝓝[Icc 0 T] t :=
    mem_nhdsWithin.mpr ⟨_,isOpen_Ioo,intr,Subset.rfl⟩
  have shrink : D ⊆ B := fun _ u => sub ⟨narrow u.1,u.2⟩
  refine ⟨A ×ˢ D,mem_nhdsWithin_prod_iff.mpr ⟨A,a,D,d,Subset.rfl⟩,n,?_⟩
  intro k' hk S roots
  by_contra! too_many
  let e := S.orderEmbOfCardLe too_many
  have hits (i) := roots (e i) (S.orderEmbOfCardLe_mem too_many i)
  have c (i : ℕ) : ContinuousOn (g i k') (Icc 0 T) :=
    (cont i).comp (show Continuous (fun u : ℝ => (k',u)) by fun_prop).continuousOn
      (fun _ hu => ⟨hk,hu⟩)
  obtain ⟨s,hs,zero⟩ := gaps (f := fun m => g m k') c (fun m => law m k' hk)
    (show D ⊆ Icc 0 T from inter_subset_right) (ordConnected_Ioo.inter ordConnected_Icc)
    0 n e e.strictMono (fun i => ⟨(hits i).1.2,(hits i).2⟩)
  rw [zero_add] at zero
  exact box (show (k',s) ∈ A ×ˢ B from ⟨(hits 0).1.1,shrink hs⟩) zero

end UniformZeros

open UniformZeros in
/-- If each record has some nonvanishing order at every time, compactness
and joint continuity bound the number of distinct zeros uniformly. -/
theorem uniform_zero_count {X : Type*} [TopologicalSpace X] {K : Set X} {T : ℝ}
    (compact : IsCompact K) (g : ℕ → X → ℝ → ℝ)
    (cont : ∀ n, ContinuousOn (fun p : X × ℝ => g n p.1 p.2) (K ×ˢ Icc 0 T))
    (law : ∀ n, ∀ k ∈ K, ∀ t ∈ Ico 0 T, HasDerivWithinAt (g n k) (g (n+1) k t) (Ici t) t)
    (live : ∀ k ∈ K, ∀ t ∈ Icc 0 T, ∃ n, g n k t ≠ 0) :
    ∃ N : ℕ, ∀ k ∈ K, ∀ S : Finset ℝ, (∀ t ∈ S, t ∈ Icc 0 T ∧ g 0 k t = 0) → S.card ≤ N := by
  have h : Count K (g 0) (K ×ˢ Icc 0 T) := by
    refine (compact.prod isCompact_Icc).induction_on ?_ ?_ (fun _ _ => combine) ?_
    · refine ⟨0,fun _ _ S roots => ?_⟩
      have e : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht => (roots t ht).1
      simp [e]
    · rintro U V sub ⟨N,b⟩
      exact ⟨N,fun k hk S roots => b k hk S fun t ht =>
        ⟨sub (roots t ht).1,(roots t ht).2⟩⟩
    rintro ⟨k,t⟩ ht
    obtain ⟨n,hit⟩ := live k ht.1 t ht.2
    exact rectangle cont law ht hit
  obtain ⟨N,b⟩ := h
  exact ⟨N,fun k hk S roots => b k hk S fun t ht =>
    ⟨⟨hk,(roots t ht).1⟩,(roots t ht).2⟩⟩

end
end APulso
