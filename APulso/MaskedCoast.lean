import APulso.TimeInterior
import APulso.SheetReturn

/-! At one fixed output keep any fixed collection of transported
inputs. The signed sum is continuous from release and analytic at
positive dates. No finiteness or symmetry of the collection is needed. -/

namespace APulso.MaskedCoast
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Set Filter Topology Brocot TimeContinuation
open scoped InnerProductSpace
noncomputable section

def mask (S : Set Lattice) (u : State) (k : Lattice) : CVec :=
  ∑' q, S.indicator (incoming u k) q

theorem summable (S : Set Lattice) (u : State) (k : Lattice) :
    Summable (S.indicator (incoming u k)) :=
  (incoming_sum u k).summable.indicator _

theorem univ (u : State) (k : Lattice) :
    mask Set.univ u k = bilinear u.val u.val k := by
  simpa [mask] using (incoming_sum u k).tsum_eq

/-- On a retained output, masking by the omitted inputs gives exactly
the extra term in the equation of the average. -/
theorem residual {H : AddSubgroup Lattice} {k : Lattice} (hk : k ∈ H) (u : State) :
    mask (H : Set Lattice)ᶜ u k = bilinear u.val u.val k -
      bilinear (SheetReturn.kept H u).val (SheetReturn.kept H u).val k := by
  rw [SheetReturn.residual hk, mask, ← (incoming_sum (SheetReturn.omitted H u) k).tsum_eq]
  apply tsum_congr
  intro q
  by_cases h : q ∈ H <;>
    simp [FourierProducts.incoming_eq, SheetReturn.omitted_row, SheetReturn.opposite hk, h]

/-- Place the derivative on k so that even the complex extensions
only need a summable envelope for the velocities. -/
private def term (k : Lattice) (u : Coeffs) (q : Lattice) : CVec :=
  projection k ((-Complex.I * inner ℂ (freq k) (u (k-q))) • u q)

private theorem mask_eq (S : Set Lattice) (u : State) (k : Lattice) :
    mask S u k = ∑' q, S.indicator (term k u.val) q := by
  have eq : incoming u k = term k u.val := by
    funext q
    have h : freq (k-q) = freq k - freq q := by
      ext j
      fin_cases j <;> simp [freq]
    have dot := u.property.1.2.2 (k-q)
    rw [h, inner_sub_left, sub_eq_zero] at dot
    rw [incoming, advectTerm, sub_sub_cancel, term, dot]
  rw [mask, eq]

variable {M : Lattice → ℝ}

private theorem major (hm : Summable M) {u : Coeffs} (hu : ∀ p, ‖u p‖ ≤ M p)
    (S : Set Lattice) (k q : Lattice) :
    ‖S.indicator (term k u) q‖ ≤ length k * (∑' p, M p) * M q := by
  have nn (p) := (norm_nonneg _).trans (hu p)
  have len : 0 ≤ length k := norm_nonneg _
  by_cases h : q ∈ S
  · rw [indicator_of_mem h, term]
    apply (LocalH3.projection_norm k _).trans
    have fq : ‖freq k‖ = length k := by
      simp [freq, length, vector, EuclideanSpace.norm_eq, Fin.sum_univ_three, Complex.norm_intCast]
    rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul]
    refine mul_le_mul ?_ (hu q) (norm_nonneg _) (mul_nonneg len (tsum_nonneg nn))
    apply (norm_inner_le_norm _ _).trans
    rw [fq]
    exact mul_le_mul_of_nonneg_left ((hu _).trans (hm.le_tsum _ (fun p _ => nn p))) len
  rw [indicator_of_notMem h, norm_zero]
  exact mul_nonneg (mul_nonneg len (tsum_nonneg nn)) (nn q)

variable {a : State} {H : ℝ}

theorem continuous (live : H ∈ (flowPrefix a).attained) (S : Set Lattice) (k : Lattice) :
    ContinuousOn (fun t => mask S (PeriodicIVP.flow.value a t) k) (Icc 0 H) := by
  obtain ⟨M, hm, _, bound⟩ := coast_inputs live
  simp only [mask_eq]
  refine continuousOn_tsum (f := fun q t =>
    S.indicator (term k (PeriodicIVP.flow.value a t).val) q) ?_
    (hm.mul_left (length k * ∑' p, M p)) (fun q t ht => major hm (bound t ht) S k q)
  intro q
  by_cases h : q ∈ S
  · simp only [indicator_of_mem h]
    have c := ((continuousOn_const (c := -Complex.I)).mul
      ((continuousOn_const (c := freq k)).inner (𝕜 := ℂ)
        (coefficient_cont live (k-q)))).smul (coefficient_cont live q)
    exact c.sub ((((continuousOn_const (c := freq k)).inner (𝕜 := ℂ) c).div_const
      ((length k : ℂ)^2)).smul (continuousOn_const (c := freq k)))
  simp only [indicator_of_notMem h]
  exact continuousOn_const

private theorem complex_series {D : Set ℂ} {w : ℂ → Coeffs} (hm : Summable M)
    (bound : ∀ z ∈ D, ∀ p, ‖w z p‖ ≤ M p)
    (diff : ∀ p, DifferentiableOn ℂ (fun z => w z p) D) (hd : IsOpen D)
    (S : Set Lattice) (k : Lattice) :
    DifferentiableOn ℂ (fun z => ∑' q, S.indicator (term k (w z)) q) D := by
  refine Complex.differentiableOn_tsum_of_summable_norm
    (F := fun q z => S.indicator (term k (w z)) q)
    (hm.mul_left (length k * ∑' p, M p)) ?_ hd (fun q z h => major hm (bound z h) S k q)
  intro q
  by_cases h : q ∈ S
  · simp only [indicator_of_mem h]
    have d := (innerSL ℂ (freq k)).differentiable
    have c := ((differentiableOn_const (-Complex.I)).mul
      (d.comp_differentiableOn (diff (k-q)))).smul (diff q)
    exact c.sub (((d.comp_differentiableOn c).div_const _).smul (differentiableOn_const _))
  simp only [indicator_of_notMem h]
  exact differentiableOn_const _

theorem analytic (live : Ico 0 H ⊆ (flowPrefix a).attained) (S : Set Lattice) (k : Lattice) :
    AnalyticOnNhd ℝ (fun t => mask S (PeriodicIVP.flow.value a t) k) (Ioo 0 H) := by
  intro t ht
  obtain ⟨T,lo,hi⟩ := exists_between ht.2
  have last := live (show T ∈ Ico 0 H from ⟨ht.1.le.trans lo.le,hi⟩)
  obtain ⟨A,ha,nn,bound⟩ := coast_inputs last
  obtain ⟨δ,hd,small⟩ := exists_pos_mul_lt (by norm_num : (0:ℝ) < 1/8) (∑' p, A p)
  obtain ⟨R,hr,short⟩ := exists_between
    (lt_min ht.1 (lt_min (sub_pos.mpr lo) (half_pos (sq_pos_of_pos hd))))
  obtain ⟨rt,rt',rδ⟩ := lt_min_iff.mp short |>.imp_right (fun h => lt_min_iff.mp h)
  let b := t - R
  have hb : 0 ≤ b := sub_nonneg.mpr rt.le
  have mem (x : ℝ) (hx : x ∈ Ico 0 (2*R)) : b+x ∈ Icc 0 T :=
    ⟨add_nonneg hb hx.1,by unfold b; linarith [hx.2]⟩
  have c (p : Lattice) : ContinuousOn (fun x : ℝ => coast a b x p) (Ico 0 (2*R)) :=
    (coefficient_cont last p).comp (continuous_const.add continuous_id).continuousOn mem
  have realStep (x : ℝ) (hx : x ∈ Ioo 0 (2*R)) :=
    coast_step (a := a) hb hx.1.le (live (show b+x ∈ Ico 0 H from
      ⟨(mem x ⟨hx.1.le,hx.2⟩).1,(mem x ⟨hx.1.le,hx.2⟩).2.trans_lt hi⟩))
  obtain ⟨M,w,hm,cap,diff,same⟩ := disc hr hd (by linarith) ha nn (by rw [mul_comm]; exact small.le)
    (coast a b) (fun x hx => bound _ (mem x hx)) c realStep
  have an : AnalyticOnNhd ℝ (fun x => mask S (PeriodicIVP.flow.value a (b+x)) k)
      (Ioo 0 (2*R)) := by
    apply restrict_analytic (complex_series hm cap diff Metric.isOpen_ball S k)
    intro x hx
    have eq : (PeriodicIVP.flow.value a (b+x)).val = w x := by
      simpa only [TimeContinuation.coast, Complex.ofReal_re] using funext (same x hx)
    rw [mask_eq, eq]
  have date : t-b ∈ Ioo 0 (2*R) := by unfold b; constructor <;> linarith
  have sub : AnalyticAt ℝ (fun x => x-b) t := analyticAt_id.sub analyticAt_const
  apply ((an _ date).comp (f := fun x => x-b) sub).congr
  exact Eventually.of_forall fun x => by simp

private theorem later {t : ℝ} (ht : t ∈ (flowPrefix a).attained) :
    ∃ T, t < T ∧ T ∈ (flowPrefix a).attained := by
  cases life : PeriodicIVP.flow.limit a with
  | none =>
    exact ⟨t+1, lt_add_one _, add_nonneg ht.1 zero_le_one, by simp [before, life]⟩
  | some m =>
    obtain ⟨T,lo,hi⟩ := exists_between (ht.2 m life)
    exact ⟨T, lo, ht.1.trans lo.le, by simp [before, life, hi]⟩

theorem continuous_live (a : State) (S : Set Lattice) (k : Lattice) :
    ContinuousOn (fun t => mask S (PeriodicIVP.flow.value a t) k) (flowPrefix a).attained := by
  intro t ht
  obtain ⟨T,lo,live⟩ := later ht
  apply (continuous live S k t ⟨ht.1, lo.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds lo)] with r hr h
  exact ⟨hr.1, h.le⟩

theorem analytic_live (a : State) (S : Set Lattice) (k : Lattice) :
    AnalyticOnNhd ℝ (fun t => mask S (PeriodicIVP.flow.value a t) k)
      (Ioi 0 ∩ (flowPrefix a).attained) := by
  intro t ht
  obtain ⟨T,lo,live⟩ := later ht.2
  have sub : Ico 0 T ⊆ (flowPrefix a).attained :=
    fun _ hr => (exactWeight a).live_prefix hr.1 hr.2.le live
  exact analytic sub S k t ⟨ht.1,lo⟩

end
end APulso.MaskedCoast
