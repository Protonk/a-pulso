import APulso.EraseEnergy
import APulso.CarryScalar

/-! Forward uniqueness for the original feedback among all regular
arcs, without an assumption on transverse geometry or kick size. -/

namespace APulso.Feedback
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Nine Set
noncomputable section

theorem mode_length {k : Lattice} (hk : k ∈ ({xMode.k, -xMode.k} : Finset Lattice)) :
    length k = 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact xLength
  rw [MildState.length_neg,xLength]

theorem amplitude_mode (u : State) {k : Lattice}
    (hk : k ∈ ({xMode.k, -xMode.k} : Finset Lattice)) :
    amplitude u = 2 * (u.val k 2).re := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl
  · rfl
  rw [u.property.1.2.1]
  simp only [conjVec,PiLp.toLp_apply,Complex.star_def,Complex.conj_re]
  rfl

theorem force_mode (u : State) {k : Lattice}
    (hk : k ∈ ({xMode.k, -xMode.k} : Finset Lattice)) :
    (force u).val k = ((controller (amplitude u) : ℂ)/2) • xMode.v := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact Wave.rows_pos xMode ((controller (amplitude u):ℂ)/2)
  simp [force,Wave.cosine,Wave.harmonic,Wave.rows_neg]

theorem force_off (u : State) {k : Lattice}
    (hk : k ∉ ({xMode.k, -xMode.k} : Finset Lattice)) : (force u).val k = 0 :=
  Wave.rows_off _ _ hk

theorem project (w : CVec) (a : ℝ) :
    (inner ℂ w (((a:ℂ)/2) • xMode.v)).re = (w 2).re * a / 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_three,xMode,RCLike.inner_apply]
  ring

local instance : InnerProductSpace ℝ CVec := InnerProductSpace.rclikeToReal ℂ CVec

/-- Gain in the real pairing with the state difference. This also
covers arbitrarily large negative slopes at the origin. -/
theorem force_gain (v u : State) (k : Lattice) :
    inner ℝ (weighted 2 (v.val - u.val) k) (weighted 2 ((force v).val - (force u).val) k)
      ≤ ‖weighted 2 (v.val - u.val) k‖ ^ 2 := by
  by_cases hk : k ∈ ({xMode.k, -xMode.k} : Finset Lattice)
  case neg =>
    simp only [weighted,Pi.sub_apply,force_off v hk,force_off u hk,sub_self,smul_zero,
      inner_zero_right]
    exact sq_nonneg _
  let w := v.val k - u.val k
  have h : amplitude v - amplitude u = 2 * (w 2).re := by
    rw [amplitude_mode v hk,amplitude_mode u hk]
    simp [w,mul_sub]
  have sign : (amplitude v - amplitude u) *
      (drift (amplitude v) - drift (amplitude u)) ≤ 0 := by
    rcases le_total (amplitude v) (amplitude u) with le|le
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) (sub_nonneg.mpr (drift_antitone le))
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr le) (sub_nonpos.mpr (drift_antitone le))
  rw [h] at sign
  have bound : (w 2).re ^ 2 ≤ ‖w‖ ^ 2 :=
    sq_le_sq.mpr (((Complex.abs_re_le_norm _).trans (PiLp.norm_apply_le w 2)).trans
      (le_abs_self _))
  simp only [weighted,mode_length hk,one_pow,one_smul,Pi.sub_apply,force_mode v hk,force_mode u hk,
    ← sub_smul,← sub_div,← Complex.ofReal_sub]
  change (inner ℂ w (((((controller (amplitude v) - controller (amplitude u)) : ℝ) : ℂ) / 2)
    • xMode.v)).re ≤ ‖w‖ ^ 2
  rw [project,controller,controller,add_sub_add_comm,h]
  linarith only [sign,bound]

variable {u v : ℝ → State} {s t : ℝ}

/-- Uniform nonlinear cost and continuity of the weighted difference
along any pair of regular arcs. -/
theorem _root_.APulso.Arc.row_bounds {f g : ℝ → Coeffs} {T : ℝ}
    (h : Arc u f s T) (j : Arc v g s T) :
    (∀ k : Lattice, ContinuousOn (fun x => weighted 2 ((v x).val - (u x).val) k) (Icc s T)) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Ico s T, ∀ S : Finset Lattice,
      (∑ k ∈ S, ‖weighted 2
        (bilinear (v x).val (v x).val - bilinear (u x).val (u x).val) k‖ ^ 2)
        ≤ K * ‖hilbert3 (v x) - hilbert3 (u x)‖ ^ 2 := by
  let z (k : Lattice) (x : ℝ) := weighted 2 ((v x).val - (u x).val) k
  let b (k : Lattice) (x : ℝ) := weighted 2
    (bilinear (v x).val (v x).val - bilinear (u x).val (u x).val) k
  let D (x : ℝ) := ‖hilbert3 (v x) - hilbert3 (u x)‖ ^ 2
  have cz (k : Lattice) : ContinuousOn (z k) (Icc s T) := by
    let read := (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 k).comp PeriodicL2.unweight
    have c := read.continuous.comp_continuousOn (difference_cont j.regular h.regular)
    apply (c.const_smul (length k ^ 2)).congr
    intro x _
    exact congrArg ((length k ^ 2) • ·)
      (PeriodicL2.unweight_modes (stateDifference (v x) (u x)).property.1.1
        (fun _ => rfl) k).symm
  have cm : ContinuousOn
      (fun x => (64 * (‖hilbert3 (v x)‖ + ‖hilbert3 (u x)‖)) ^ 2) (Icc s T) :=
    ((j.regular.norm.add h.regular.norm).const_mul _).pow _
  obtain ⟨M,hm⟩ := isCompact_Icc.bddAbove_image cm
  have hk : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
  have cost (x) (hx : x ∈ Ico s T) (S : Finset Lattice) :
      (∑ k ∈ S, ‖b k x‖ ^ 2) ≤ max 1 M * D x :=
    (Arc.difference_cost (v x) (u x) S).trans (mul_le_mul_of_nonneg_right
      ((hm (mem_image_of_mem _ ⟨hx.1,hx.2.le⟩)).trans (le_max_right _ _)) (sq_nonneg _))
  exact ⟨cz,_,hk,cost⟩

/-- Forward uniqueness from arbitrary data under a one-sided bound on
the real work of the applied force difference at each key. -/
theorem _root_.APulso.Arc.unique_of_gain {f g : ℝ → Coeffs}
    (hu : Arc u f s t) (hv : Arc v g s t) (init : u s = v s)
    (gain : ∀ x ∈ Ico s t, ∀ k : Lattice,
      inner ℝ (weighted 2 ((v x).val - (u x).val) k) (weighted 2 (g x - f x) k)
        ≤ ‖weighted 2 ((v x).val - (u x).val) k‖ ^ 2) : EqOn u v (Icc s t) := by
  intro T hT
  have h := hu.restrict le_rfl hT.2
  have j := hv.restrict le_rfl hT.2
  let z (k : Lattice) (x : ℝ) := weighted 2 ((v x).val - (u x).val) k
  let b (k : Lattice) (x : ℝ) := weighted 2
    (bilinear (v x).val (v x).val - bilinear (u x).val (u x).val) k
  let D (x : ℝ) := ‖hilbert3 (v x) - hilbert3 (u x)‖ ^ 2
  have cd : ContinuousOn D (Icc s T) := (j.regular.sub h.regular).norm.pow 2
  obtain ⟨cz,K,hk,cost⟩ := h.row_bounds j
  have zero (k : Lattice) : z k s = 0 := by simp [z,init,weighted]
  have vanish := Energy.terminal_zero (b := b) (r := fun k => length k ^ 2)
    (h := fun k x => weighted 2 (g x - f x) k) hT.1 hk (fun _ => sq_nonneg _) cz cd
    (fun x _ => Arc.dissipation (v x) (u x)) (fun _ hx => h.difference_law j hx) cost
    (fun x hx => gain x ⟨hx.1,hx.2.trans_le hT.2⟩) zero
  apply Subtype.ext
  funext k
  by_cases he : k = 0
  · rw [he, (u T).property.1.1, (v T).property.1.1]
  have pos := zero_lt_one.trans_le (frequency_gap he)
  have eq := (smul_eq_zero.mp (vanish k)).resolve_left (pow_ne_zero 2 pos.ne')
  exact (sub_eq_zero.mp eq).symm

/-- The original scalar feedback admits at most one regular solution
from each initial velocity. No compensation of advection is needed. -/
theorem Evolves.unique (hu : Evolves u s t) (hv : Evolves v s t) (init : u s = v s) :
    EqOn u v (Icc s t) :=
  Arc.unique_of_gain hu hv init (fun x _ => force_gain (v x) (u x))

end
end APulso.Feedback
