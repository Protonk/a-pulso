import APulso.RowFit
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Order.Fin.Tuple

/-! Count distinct positive zeros by Rolle's theorem. A limit at infinity
supplies one extra gap at the first step. Each even row starts at zero,
so every other step recovers the leftmost gap. -/

namespace APulso.Slice.Exact
open Set Filter
open scoped Topology
noncomputable section

variable {f : Trace} {j m : ℕ}

/-- A zero at a finite time followed by a zero limit gives one more
application of Rolle's theorem, with no condition on the decay rate. -/
private theorem after_last (h : Transfer f) {a : ℝ} (ha : 0 ≤ a) (zero : f 0 a = 0)
    (top : Tendsto (f 0) atTop (𝓝 0)) : ∃ t, a < t ∧ f 1 t = 0 := by
  obtain ⟨b,ab⟩ := exists_gt a
  by_cases hb : f 0 b = 0
  · obtain ⟨t,ht,der⟩ := exists_deriv_eq_zero ab
      ((h.cont 0).mono ((Icc_subset_Ici_iff ab.le).mpr ha)) (zero.trans hb.symm)
    exact ⟨t,ht.1,h.step 0 t (ha.trans_lt ht.1) der⟩
  have pos := mul_self_pos.mpr hb
  have lim : Tendsto (fun t => f 0 b * f 0 t) atTop (𝓝 0) := by
    simpa using top.const_mul (f 0 b)
  obtain ⟨c,bc,hc⟩ := ((eventually_gt_atTop b).and (lim.eventually (gt_mem_nhds pos))).exists
  have edge : ∀ t ∈ Icc a c \ Ioo a c, f 0 b * f 0 t < f 0 b * f 0 b := by
    rw [Icc_sdiff_Ioo_same (ab.trans bc).le]
    simp [zero,pos,hc]
  obtain ⟨t,ht,mx⟩ := isCompact_Icc.exists_isLocalMax_mem_open Ioo_subset_Icc_self
    (((h.cont 0).mono ((Icc_subset_Ici_iff (ab.trans bc).le).mpr ha)).const_mul (f 0 b))
    (show b ∈ Icc a c from ⟨ab.le,bc.le⟩) edge isOpen_Ioo
  have tp := ha.trans_lt ht.1
  have der := mx.hasDerivAt_eq_zero ((h.diff 0 t tp).hasDerivAt.const_mul (f 0 b))
  exact ⟨t,ht.1,h.step 0 t tp ((mul_eq_zero.mp der).resolve_left hb)⟩

private def Roots (g : ℝ → ℝ) (n : ℕ) : Prop :=
  ∃ d : Fin n → ℝ, StrictMono d ∧ ∀ i, 0 < d i ∧ g (d i) = 0

/-- One zero of the next row in each consecutive gap. The upper bound
keeps the last gap available for the limit at infinity. -/
private theorem gaps (h : Transfer f) {d : Fin (m+1) → ℝ}
    (ord : StrictMono d) (zeros : ∀ i, 0 ≤ d i ∧ f j (d i) = 0) :
    ∃ s : Fin m → ℝ, StrictMono s ∧
      ∀ i, 0 < s i ∧ f (j+1) (s i) = 0 ∧ s i < d (Fin.last m) := by
  have next (i : Fin m) : ∃ t ∈ Ioo (d i.castSucc) (d i.succ), f (j+1) t = 0 := by
    have pair := ord (Fin.castSucc_lt_succ (i := i))
    have nn := (zeros i.castSucc).1
    obtain ⟨t,ht,der⟩ := exists_deriv_eq_zero pair
      ((h.cont j).mono ((Icc_subset_Ici_iff pair.le).mpr nn))
      ((zeros i.castSucc).2.trans (zeros i.succ).2.symm)
    exact ⟨t,ht,h.step j t (nn.trans_lt ht.1) der⟩
  choose s mid hit using next
  refine ⟨s,?_,fun i => ⟨(zeros i.castSucc).1.trans_lt (mid i).1,hit i,
    (mid i).2.trans_le (ord.monotone (Fin.le_last _))⟩⟩
  intro i k ik
  exact (mid i).2.trans_le ((ord.monotone (Fin.succ_le_castSucc_iff.mpr ik)).trans (mid k).1.le)

private theorem with_origin {g : ℝ → ℝ} (zero : g 0 = 0) (roots : Roots g m) :
    ∃ d : Fin (m+1) → ℝ, StrictMono d ∧ ∀ i, 0 ≤ d i ∧ g (d i) = 0 := by
  obtain ⟨s,ord,hits⟩ := roots
  refine ⟨Fin.cons 0 s,Fin.strictMono_cons.mpr ⟨fun i => (hits i).1,ord⟩,?_⟩
  rw [Fin.forall_fin_succ]
  simpa only [Fin.cons_zero,Fin.cons_succ] using
    And.intro (And.intro (le_refl (0:ℝ)) zero) (fun i => And.intro (hits i).1.le (hits i).2)

private theorem first_row (h : Transfer f) (zero : f 0 0 = 0)
    (top : Tendsto (f 0) atTop (𝓝 0)) (roots : Roots (f 0) m) : Roots (f 1) (m+1) := by
  obtain ⟨d,ord,hit⟩ := with_origin zero roots
  obtain ⟨s,mono,inside⟩ := gaps h ord hit
  obtain ⟨nn,last⟩ := hit (Fin.last m)
  obtain ⟨t,ht,e⟩ := after_last h nn last top
  refine ⟨Fin.snoc s t,?_,?_⟩
  · have grow := (Fin.strictMono_insertNth_iff (Fin.last m) t s).mpr
      ⟨mono,fun i _ => (inside i).2.2.trans ht,
        fun i hi => ((Fin.castSucc_lt_last i).not_ge hi).elim⟩
    simpa [Fin.insertNth_last] using grow
  rw [Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
  exact ⟨fun i => ⟨(inside i).1,(inside i).2.1⟩,nn.trans_lt ht,e⟩

private theorem pair (h : Transfer f) (zero : f (j+1) 0 = 0)
    (roots : Roots (f j) (m+1)) : Roots (f (j+1+1)) m := by
  obtain ⟨d,ord,hit⟩ := roots
  obtain ⟨s,mono,first⟩ := gaps h ord (j := j) (fun i => ⟨(hit i).1.le,(hit i).2⟩)
  obtain ⟨t,inc,hits⟩ := with_origin zero (m := m)
    ⟨s,mono,fun i => ⟨(first i).1,(first i).2.1⟩⟩
  obtain ⟨u,rise,second⟩ := gaps h inc hits
  exact ⟨u,rise,fun i => ⟨(second i).1,(second i).2.1⟩⟩

/-- Even rows start at zero. If row zero also vanishes at m distinct
positive dates and tends to zero, each of the first m+1 odd rows has
at least one strictly positive zero. -/
theorem Transfer.odd_zero {d : Fin m → ℝ} (h : Transfer f)
    (even : ∀ i : ℕ, f (2*i) 0 = 0) (top : Tendsto (f 0) atTop (𝓝 0))
    (ord : StrictMono d) (pos : ∀ i, 0 < d i) (zeros : ∀ i, f 0 (d i) = 0)
    (k : ℕ) (hk : k ≤ m) : ∃ t : ℝ, 0 < t ∧ f (2*k+1) t = 0 := by
  have count (i : ℕ) (hi : i ≤ m) : Roots (f (2*i+1)) (m-i+1) := by
    induction i with
    | zero =>
      simpa using first_row h (even 0) top (m := m) ⟨d,ord,fun i => ⟨pos i,zeros i⟩⟩
    | succ i ih =>
      have prev := ih (by omega)
      rw [show m-i+1 = (m-(i+1)+1)+1 by omega] at prev
      have origin : f (2*i+1+1) 0 = 0 := by
        rw [show 2*i+1+1 = 2*(i+1) by omega]
        exact even _
      rw [show 2*(i+1)+1 = 2*i+1+1+1 by omega]
      exact pair h origin prev
  obtain ⟨s,_,hit⟩ := count k hk
  exact ⟨s 0,hit 0⟩

end
end APulso.Slice.Exact
