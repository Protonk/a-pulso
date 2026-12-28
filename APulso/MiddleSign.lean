import APulso.ShearRedistribution
import APulso.CentreTrace

/-! The two neighbours distinguish a reversal one order before the
squared amplitude of the reversed row. -/

namespace APulso.Interference.MiddleSign
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime APulso.Brocot Finset
open Complex (I)
noncomputable section

def wind (m : ℤ) : ℂ := if m = 1 ∨ m = -1 then 10 else 0

def cargo (s : Bool) (n : ℤ) : ℂ :=
  if n = 0 then 10*I else if n = 1 then (if s then 10 else -10) else
  if n = 2 then -10*I else 0

def launch (s : Bool) : Launch where
  A := {-1,1}
  C := {0,1,2}
  a := wind
  c := cargo s
  a0 := by norm_num [wind]
  real m := by
    simp only [wind,neg_eq_iff_eq_neg,neg_neg]
    split_ifs <;> try omega
    all_goals simp
  shear m hm := by simp [wind,show m ≠ 1 by simp at hm; tauto, show m ≠ -1 by simp at hm; tauto]
  vertical n hn := by
    simp only [mem_insert,mem_singleton,not_or] at hn
    simp [cargo,hn.1,hn.2.1,hn.2.2]

abbrev u (s : Bool) := (launch s).state
abbrev coast (s : Bool) := PeriodicIVP.flow.value (u s)

variable (s : Bool)

theorem global : 0 < observable (u s) := (launch s).global

theorem same_size (k : Lattice) : ‖(u true).val k‖ ^ 2 = ‖(u false).val k‖ ^ 2 := by
  change ‖(launch true).raw k‖ ^ 2 = ‖(launch false).raw k‖ ^ 2
  simp only [Launch.raw,launch]
  split_ifs <;> simp [Z_norm,cargo] <;> split_ifs <;> simp

theorem gains : gain (u s) (V 0) = (if s then -1100 else 900) ∧
    gain (u s) (V 1) = -200 ∧ gain (u s) (V 2) = (if s then 500 else -1500) := by
  simp only [u,Launch.gain_V]
  cases s <;> norm_num [Launch.load,launch,Launch.term,cargo,wind,Complex.sq_norm,Complex.normSq_apply]

theorem middle :
    rowWork (u s) (V 1) = 0 ∧
    effect (u s) (V 1) (u s).val (V 0) = (if s then -1000 else 1000) ∧
    effect (u s) (V 1) (u s).val (V 2) = (if s then 1000 else -1000) ∧
    redistribution (u s) (V 1) = (if s then 8000 else -8000) := by
  simp only [u,Launch.work_V,effect_presence,Launch.removal_eq _ (show (1:ℤ) ≠ 0 by decide),
    Launch.removal_eq _ (show (1:ℤ) ≠ 2 by decide),Launch.redistribution_V]
  cases s <;> norm_num [Launch.load,launch,Launch.term,cargo,wind]

theorem totals : slopeSize (u s) = 1800 ∧ loss (u s) = 6200 ∧
    production (u s) = (if s then 8000 else -8000) := by
  simp only [u,Launch.slopeSize_eq,Launch.dissipation_eq,Launch.production_eq,Launch.work_V]
  cases s <;> norm_num [Launch.load,launch,Launch.term,cargo,wind,Complex.sq_norm,Complex.normSq_apply]

theorem slope : HasDerivWithinAt (fun t => slopeSize (coast s t))
    (if s then 3600 else -28400) (Set.Ici 0) 0 := by
  apply (slope_rate (u s) ⟨le_rfl,PeriodicIVP.flow.positive _⟩).congr_deriv
  rw [PeriodicIVP.flow.initial,(totals s).2.1,(totals s).2.2]
  cases s <;> norm_num

private theorem live {t : ℝ} (ht : 0 ≤ t) : t ∈ (flowPrefix (u s)).attained :=
  (exactWeight (u s)).global_of_pos (global s) t ht

private theorem wind_at (t : ℝ) (k : Lattice) :
    (Slice.breeze (N := 1) one_pos 20 t).val k =
      if k = H 1 ∨ k = -H 1 then X (10 * Real.exp (-t)) else 0 := by
  have r : (Slice.horizontal (N := 1) one_pos).k = H 1 := by simp [Slice.horizontal,H]
  simp only [Slice.breeze,Slice.wind,Wave.cosine,Wave.harmonic,Wave.rows,r]
  split_ifs <;> try tauto
  all_goals ext i; fin_cases i <;>
    norm_num [Slice.horizontal,X,Matrix.cons_val_two,← Complex.exp_conj]
  all_goals ring

private theorem gap :
    Vertical ((coast s 0).val - (Slice.wind (N := 1) one_pos 20).val) := by
  have eq : (Slice.wind (N := 1) one_pos 20).val = (launch s).base.state.val := by
    rw [← Slice.breeze_zero]
    funext k
    rw [wind_at]
    change _ = (launch s).base.raw k
    obtain ⟨x,y,z⟩ := k
    simp [Launch.raw,Launch.base,launch,H,wind]
    split_ifs <;> first | rfl | simp_all
  rw [coast,PeriodicIVP.flow.initial,eq]
  change Vertical ((launch s).raw - (launch s).base.raw)
  constructor
  · intro k hk; simp [Launch.raw,hk]
  · intro k; simp only [Pi.sub_apply,Launch.raw,Launch.base]; split_ifs <;> simp [Z]
  · intro k; simp only [Pi.sub_apply,Launch.raw,Launch.base]; split_ifs <;> simp [Z]

abbrev z := Slice.rows 1 1 (coast s)

private theorem chain : Slice.Chain (z s) 1 1 20 1 := by
  simpa only [z,Nat.cast_one] using Slice.chain 1 (N := 1) one_pos
    (Arc.of_coast (live s zero_le_one)) (gap s)

private theorem start_row (j : ℤ) : z s j 0 = cargo s j := by
  change Cosine.trace (u s) j 0 = _
  rw [Cosine.trace_eq,PeriodicIVP.flow.initial,u,Launch.row]
  simp [Z,launch,Matrix.cons_val_two]

private theorem size {t : ℝ} (ht : 0 ≤ t) :
    ‖(coast s t).val (V 1)‖ ^ 2 = ‖z s 1 t‖ ^ 2 := by
  have h := Slice.vertical (N := 1) one_pos (Arc.of_coast (live s ht)) (gap s) t
    (Set.right_mem_Icc.mpr ht)
  have a := h.first (V 1)
  have b := h.second (V 1)
  simp [wind_at,V,H] at a b
  change _ = ‖Cosine.trace (u s) 1 t‖ ^ 2
  rw [Cosine.trace_eq,coast]
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,V,a,b]

open Filter Topology

private abbrev layer (n : ℕ) := Slice.Chain.layer (z s) 1 1 20 n 0 1

private theorem reads {t : ℝ} (ht : t ∈ Set.Ico 0 1) :
    gain (coast s t) (V 1) = (star (layer s 0 t) * layer s 1 t).re := by
  have d := ((chain s).layer_rate 0 0 1 t ht).norm_sq
  have h : HasDerivWithinAt (fun x => ‖(coast s x).val (V 1)‖ ^ 2)
      (2 * (star (layer s 0 t) * layer s 1 t).re) (Set.Ici t) t := by
    have eq (x : ℝ) (hx : t ≤ x) :
        ‖(coast s x).val (V 1)‖ ^ 2 = ‖layer s 0 x‖ ^ 2 := by
      simp [size s (ht.1.trans hx),layer,Slice.Chain.layer]
    apply (d.congr (fun x hx => eq x hx) (eq t le_rfl)).congr_deriv
    rw [real_inner_eq_re_inner, RCLike.inner_apply]
    change 2 * (layer s 1 t * star (layer s 0 t)).re = _
    rw [mul_comm (layer s 1 t)]
  have g := gain_rate (u s) (V 1) ht.1 (live s ht.1).2
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    ((g.derivWithin (uniqueDiffWithinAt_Ici t)).symm.trans
      (h.derivWithin (uniqueDiffWithinAt_Ici t)))

/-- Since the first rate is twice the gain, this distinguishes the
second right derivatives of the squared amplitudes. -/
theorem middle_rate :
    HasDerivWithinAt (fun t => gain (coast s t) (V 1))
      (if s then -15200 else -23200) (Set.Ici 0) 0 := by
  have ht : (0:ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl,one_pos⟩
  have x := Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt 0
    ((chain s).layer_rate 0 0 1 0 ht)
  have y := (chain s).layer_rate 1 0 1 0 ht
  have d := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 0 (x.mul y)
  have eq : (fun t => gain (coast s t) (V 1)) =ᶠ[𝓝[≥] (0:ℝ)]
      (fun t => (star (layer s 0 t) * layer s 1 t).re) := by
    filter_upwards [Ico_mem_nhdsGE (show (0:ℝ) < 1 from one_pos)] with t h
    exact reads s h
  apply (d.congr_of_eventuallyEq eq (reads s ht)).congr_deriv
  change (star (layer s 1 0) * layer s 1 0 + star (layer s 0 0) * layer s 2 0).re = _
  cases s <;> norm_num [layer,Slice.Chain.layer,Slice.factor,start_row,cargo]

end
end APulso.Interference.MiddleSign
