import APulso.PlanarReading
import APulso.Approximation
import APulso.ForceBudget
import APulso.Heat
import Toromi.LifetimeGlobal

/-! Over a planar coast the vertical equation is linear. A small copy
of the vertical data and force fits the price margin. Restoring its
amplitude proves existence, including the entire unforced future. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.GlobalControl Toromi.Lifetime
open Toromi.PeriodicStability Toromi.SuccessorProcedure Set Filter
open scoped Topology InnerProductSpace
noncomputable section

variable {a b : State} {v u : ℝ → State} {s H : ℝ}

private theorem right_scale (f g : Coeffs) (c : ℝ) :
    bilinear f (c • g) = c • bilinear f g := by
  funext k
  have e (p : Lattice) : advectTerm f (c • g) k p = c • advectTerm f g k p :=
    smul_comm _ c _
  simp only [bilinear,e,tsum_const_smul'',Pi.smul_apply]
  simp only [projection,← Complex.coe_smul,inner_smul_right,smul_sub,smul_smul,mul_div_assoc]

/-- Restore the vertical difference while leaving the reference unchanged. -/
def verticalScale (b a : State) (c : ℝ) := addKick b (rescale (stateDifference a b) c)

theorem verticalScale_diff (b a : State) (c : ℝ) :
    (verticalScale b a c).val - b.val = c • (a.val - b.val) := add_sub_cancel_left _ _

private theorem field_scale (plane : Planar b.val) (vert : Vertical (a.val - b.val))
    (c : ℝ) (k : Lattice) :
    vectorField 1 (verticalScale b a c).val k - vectorField 1 b.val k =
      c • (vectorField 1 a.val k - vectorField 1 b.val k) := by
  have vv : Vertical ((verticalScale b a c).val - b.val) := by
    rw [verticalScale_diff]
    exact vert.smul c
  have nl := vv.nonlinear_eq plane.plane
  rw [verticalScale_diff,right_scale,← vert.nonlinear_eq plane.plane] at nl
  have lin : PeriodicStability.laplacian (verticalScale b a c).val k -
      PeriodicStability.laplacian b.val k =
      c • (PeriodicStability.laplacian a.val k - PeriodicStability.laplacian b.val k) := by
    simp only [PeriodicStability.laplacian,← smul_sub,← Pi.sub_apply,verticalScale_diff,
      Pi.smul_apply]
    exact smul_comm ..
  simp only [vectorField,one_smul,add_sub_add_comm,lin,smul_add]
  rw [show bilinear (verticalScale b a c).val (verticalScale b a c).val k -
      bilinear b.val b.val k = c • (bilinear a.val a.val k - bilinear b.val b.val k) from
        congrFun nl k]

theorem Arc.vertical_scale {f : ℝ → Coeffs}
    (hu : Arc u (fun _ => 0) s H) (hv : Arc v f s H)
    (plane : ∀ x ∈ Icc s H, Planar (u x).val)
    (diff : ∀ x ∈ Icc s H, Vertical ((v x).val - (u x).val)) (c : ℝ) :
    Arc (fun x => verticalScale (u x) (v x) c) (fun x => c • f x) s H := by
  constructor
  · apply (hu.regular.add ((difference_cont hv.regular hu.regular).const_smul c)).congr
    intro x _
    apply lp.ext
    funext k
    change length k ^ 3 • ((u x).val k + c • ((v x).val k - (u x).val k)) =
      length k ^ 3 • (u x).val k + c • (length k ^ 3 • ((v x).val k - (u x).val k))
    rw [smul_add, smul_comm _ c]
  intro x hx k
  have t : x ∈ Icc s H := ⟨hx.1,hx.2.le⟩
  have h := hu.equation x hx k
  apply (h.add (((hv.equation x hx k).sub h).const_smul c)).congr_deriv
  rw [sub_eq_iff_eq_add.mp (field_scale (plane x t) (diff x t) c k)]
  simp only [Pi.zero_apply,add_zero,Pi.smul_apply,add_sub_right_comm,smul_add]
  abel

/-- Unforced arcs of every finite duration establish globality. -/
theorem observable_pos_of_arcs (a : State)
    (supply : ∀ T : ℝ, 0 ≤ T → ∃ v, v 0 = a ∧ Arc v (fun _ => 0) 0 T) :
    0 < observable a := by
  apply (observable_pos_iff_global _).mpr
  cases e : PeriodicIVP.flow.limit a with
  | none => rfl
  | some T =>
    have pos := PeriodicIVP.flow.positive a T e
    obtain ⟨w,init,arc⟩ := supply T pos.le
    have hw : ForcedOn w (fun _ _ => 0) (fun _ => 0) T :=
      ⟨arc.regular,continuousOn_const,fun _ _ => le_rfl,arc.equation,
        fun _ _ _ => by simp [negativeRow]⟩
    have live := (hw.identify pos.le).1
    rw [init] at live
    exact (lt_irrefl _ (live.2 _ e)).elim

theorem Planar.coast (hb : Planar b.val) (live : H ∈ (flowPrefix b).attained) :
    ∀ x ∈ Icc 0 H, Planar (PeriodicIVP.flow.value b x).val :=
  (Arc.of_coast live).planar (by rw [PeriodicIVP.flow.initial]; exact hb)
    (fun _ _ => ⟨fun _ _ => rfl,fun _ => rfl⟩)

/-- Every real multiple of the vertical difference of two global
coasts is allowed over the same planar coast. -/
theorem observable_pos_verticalScale (hb : Planar b.val) (vert : Vertical (a.val - b.val))
    (gb : 0 < observable b) (ga : 0 < observable a) (c : ℝ) :
    0 < observable (verticalScale b a c) := by
  apply observable_pos_of_arcs
  intro T ht
  have live := (exactWeight _).global_of_pos gb T ht
  have hu := Arc.of_coast live
  have hv := Arc.of_coast ((exactWeight _).global_of_pos ga T ht)
  have plane := hb.coast live
  have diff := hv.vertical_difference hu (fun x hx => (plane x hx).plane)
    (fun _ _ => by rw [sub_zero]; exact Vertical.zero)
    (by rw [PeriodicIVP.flow.initial,PeriodicIVP.flow.initial]; exact vert)
  refine ⟨fun x => verticalScale (PeriodicIVP.flow.value b x) (PeriodicIVP.flow.value a x) c,?_,?_⟩
  · simp [PeriodicIVP.flow.initial]
  · simpa only [smul_zero] using hu.vertical_scale hv plane diff c

private theorem price_scale (g : Coeffs) {c : ℝ} (hc : 0 < c) :
    minusOne (c • g) = c * minusOne g := by
  unfold minusOne
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [negativeRow, negativeRow, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc, mul_left_comm]

/-- The reference is an unforced planar coast with a global future.
There is no bound on the vertical initial difference or vertical force. -/
theorem forced_of_vertical (hb : Planar b.val) (gb : 0 < observable b)
    (vert : Vertical (a.val - b.val)) (g : ℝ → State) (hH : 0 ≤ H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (vg : ∀ x ∈ Ico 0 H, Vertical (g x).val) :
    ∃ v : ℝ → State, v 0 = a ∧ Arc v (fun x => (g x).val) 0 H ∧ 0 < observable (v H) := by
  let cost := minusOne (a.val - b.val) + ∫ t in (0:ℝ)..H, minusOne (g t).val
  have affordable : ∀ᶠ c : ℝ in 𝓝[>] 0, 3 * (c * cost) < observable b :=
    (show Continuous (fun c : ℝ => 3 * (c * cost)) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using gb))
  have positive : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c := self_mem_nhdsWithin
  obtain ⟨c,hc,small⟩ := (positive.and affordable).exists
  let y := verticalScale b a c
  let f t := rescale (g t) c
  have price : 3 * (∫ t in (0:ℝ)..H, minusOne (f t).val) < observable y := by
    have gap := (abs_le.mp (observable_lipschitz y b)).1
    rw [show y.val - b.val = _ from verticalScale_diff b a c,price_scale _ hc] at gap
    simp only [f,rescale,price_scale _ hc,intervalIntegral.integral_const_mul]
    unfold cost at small
    linarith only [gap,small]
  have cf : ContinuousOn (fun t => hilbert5 (f t)) (Icc 0 H) := by
    apply (cg.const_smul c).congr
    intro x _
    apply lp.ext
    funext k
    exact smul_comm (length k ^ 5) c ((g x).val k)
  obtain ⟨v,init,hv,margin⟩ := forced_of_budget f hH cf y (sub_pos.mpr price) le_rfl
    (by rw [add_zero,sub_sub_cancel])
  rw [mul_zero,add_zero] at margin
  have endpos := pos_of_mul_pos_right ((sub_pos.mpr price).trans_le margin)
    (arcWeight_pos _ _ _).le
  let u := PeriodicIVP.flow.value b
  have live : H ∈ (flowPrefix b).attained := (exactWeight _).global_of_pos gb H hH
  have hu : Arc u (fun _ => 0) 0 H := Arc.of_coast live
  have plane := hb.coast live
  have start : u 0 = b := PeriodicIVP.flow.initial _
  have diff := hv.vertical_difference hu (fun x hx => (plane x hx).plane)
    (fun t ht => by rw [sub_zero]; exact (vg t ht).smul c)
    (by rw [start,init,verticalScale_diff]; exact vert.smul c)
  have tail : 0 < observable (u H) := pos_of_mul_pos_right
    ((observable_restart b live) ▸ gb : 0 < Real.exp (-flowAction b H) * observable (u H))
    (Real.exp_pos _).le
  have last := right_mem_Icc.mpr hH
  refine ⟨fun t => verticalScale (u t) (v t) c⁻¹,?_,?_,
    observable_pos_verticalScale (plane _ last) (diff _ last) tail endpos _⟩
  · simp only [start,init]
    apply Subtype.ext
    change b.val + c⁻¹ • (y.val - b.val) = a.val
    rw [verticalScale_diff,inv_smul_smul₀ hc.ne',add_sub_cancel]
  · have arc := hu.vertical_scale hv plane diff c⁻¹
    simpa only [f,rescale,inv_smul_smul₀ hc.ne'] using arc

/-- Start the same experiment at an arbitrary physical clock. -/
theorem vertical_on (hb : Planar b.val) (gb : 0 < observable b)
    (vert : Vertical (a.val - b.val)) (g : ℝ → State) (le : s ≤ H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc s H))
    (vg : ∀ x ∈ Ico s H, Vertical (g x).val) :
    ∃ v : ℝ → State, v s = a ∧ Arc v (fun x => (g x).val) s H ∧ 0 < observable (v H) := by
  have shift : MapsTo (fun t => s+t) (Icc 0 (H-s)) (Icc s H) :=
    fun t ht => ⟨le_add_of_nonneg_right ht.1, by linarith only [ht.2]⟩
  obtain ⟨v,start,arc,tail⟩ := forced_of_vertical hb gb vert (fun t => g (s+t)) (sub_nonneg.mpr le)
    (cg.comp (by fun_prop) shift)
    (fun t ht => vg _ ⟨le_add_of_nonneg_right ht.1, by linarith only [ht.2]⟩)
  refine ⟨fun t => v (t-s),by simpa using start,⟨?_,?_⟩,tail⟩
  · exact arc.regular.comp (by fun_prop : ContinuousOn (fun t => t-s) (Icc s H))
      (fun t ht => ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 _⟩)
  intro x hx k
  have dx : HasDerivWithinAt (fun y => y-s) 1 (Ici x) x :=
    ((hasDerivAt_id' x).sub_const s).hasDerivWithinAt
  have row := arc.equation (x-s) ⟨sub_nonneg.mpr hx.1,sub_lt_sub_right hx.2 _⟩ k
  simpa only [Function.comp_def,one_smul,add_sub_cancel] using
    row.scomp x dx (fun y hy => show x-s ≤ y-s from sub_le_sub_right hy _)

/-- A vertical addition preserves positivity of the unforced reading
above any global planar datum. -/
theorem observable_pos_of_planar (hb : Planar b.val) (gb : 0 < observable b)
    (vert : Vertical (a.val - b.val)) : 0 < observable a := by
  obtain ⟨v,init,_,pos⟩ := forced_of_vertical hb gb vert (fun _ => stateDifference b b)
    (H := 0) le_rfl continuousOn_const (fun _ _ => by simpa [stateDifference] using Vertical.zero)
  rwa [init] at pos

end
end APulso
