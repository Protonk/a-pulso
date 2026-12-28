import APulso.ContactDecision
import APulso.HelpGap

/-! The decision uses two right derivatives of the recipient. It applies
to an attained coast and puts no cutoff on the other transverse rows. -/

namespace APulso.Interference.Cosine
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability Toromi.Lifetime
open APulso.Brocot APulso.Slice Set Filter Topology
open Complex (I)
noncomputable section

def initial (u : State) (j : ℤ) := u.val (V j) 2

theorem trace_start (u : State) (j : ℤ) : trace u j 0 = initial u j := by
  rw [trace_eq,PeriodicIVP.flow.initial]; rfl

/-- Measurements on just the central velocity. -/
structure Recipient (v : ℝ → ℂ) : Prop where
  start : v 0 = 1
  first : jet 1 v 0 = 4*I
  second : jet 2 v 0 = -5-10*I

variable {u : State} {T : ℝ}

theorem Recipient.centre (r : Recipient (trace u 0)) (h : InWind u 0)
    (pos : 0 < T) (live : T ∈ (flowPrefix u).attained) : Contact.Centre (initial u) := by
  have a := r.start
  have b := r.first
  have c := r.second
  rw [trace_start] at a
  rw [(h.law live).jet_eq 1 0 (show (0:ℝ) ∈ Ico 0 T from ⟨le_rfl,pos⟩)] at b
  rw [(h.law live).jet_eq 2 0 (show (0:ℝ) ∈ Ico 0 T from ⟨le_rfl,pos⟩)] at c
  change Contact.layer (trace u) 1 0 0 0 = _ at b
  change Contact.layer (trace u) 2 0 0 0 = _ at c
  norm_num [Contact.layer_step,Contact.layer_zero,trace_start,a] at b c
  have br := congrArg Complex.re b
  have bi := congrArg Complex.im b
  have cr := congrArg Complex.re c
  have ci := congrArg Complex.im c
  refine ⟨a,?_,?_⟩ <;> apply Complex.ext <;>
    norm_num [Complex.mul_re,Complex.mul_im] at br bi cr ci ⊢ <;> linarith

theorem Contact.launch (u : State) (n : ℕ) : order (trace u) n 0 = reading n (initial u) := by
  rw [at_launch]
  simp only [trace_start]

theorem InWind.decision (h : InWind u 0) (centre : Contact.Centre (initial u))
    (zero : effect u (V (-1)) u.val (V 0) = 0) (loss : rowWork u (V (-1)) ≤ -4)
    (gap : 0 ≤ erasureGap u (V (-1)) (V 0)) (cap : Stock (initial u) (20 * weight 2)) :
    2 * Contact.reading 2 (initial u) + 15 * Contact.reading 1 (initial u) ≤ -(1/4) := by
  let c := initial u
  let a := -(c (-1)).re
  have speed : factor 1 1 2 0 = -I := by norm_num [factor]; ring
  rw [h.left,contact,speed] at zero
  rw [h.gap,speed,Complex.sq_norm,Complex.sq_norm] at gap
  rw [h.work_at,speed] at loss
  change (star (c 0) * (-I * c (-1))).re = 0 at zero
  change 0 ≤ Complex.normSq (-I * (c (-1) + c 1)) - Complex.normSq (-I * c 1) at gap
  change (star (c (-1)) * (-I * (c (-2) + c 0))).re ≤ -4 at loss
  have start : c 0 = 1 := centre.start
  have left : c (-1) = -(a:ℂ) := by
    norm_num [start,Complex.mul_re,Complex.mul_im] at zero
    apply Complex.ext <;> simp [a,zero]
  have right : c 1 = -4 + I - c (-1) := centre.velocities.1
  norm_num [right,start,left,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] at loss gap
  have nn : 0 ≤ a := by nlinarith
  have budget : 2*|(c (-2)).re| + 5*|(c (-3)).im| ≤ 20 := by
    have s : 2*|(c (-2)).re| + 5*‖c (-3)‖ ≤ 20 := centre.budget cap
    linarith [Complex.abs_im_le_norm (c (-3))]
  rw [(centre.orders left).1,(centre.orders left).2]
  exact Contact.price nn (show 4 ≤ a*(c (-2)).im by linarith) budget

/-- The marked donor is already giving up work. Its effect has a
strict sign on some right interval. Which sign can depend on the coast. -/
theorem InWind.departure (h : InWind u 0) (r : Recipient (trace u 0))
    (pos : 0 < T) (live : T ∈ (flowPrefix u).attained)
    (zero : effect u (V (-1)) u.val (V 0) = 0) (loss : rowWork u (V (-1)) ≤ -4)
    (gap : 0 ≤ erasureGap u (V (-1)) (V 0)) (cap : Stock (initial u) (20 * weight 2)) :
    let D := fun t =>
      let v := PeriodicIVP.flow.value u t
      effect v (V (-1)) v.val (V 0)
    (∀ᶠ t in 𝓝[>] (0:ℝ), 0 < D t) ∨ (∀ᶠ t in 𝓝[>] (0:ℝ), D t < 0) := by
  intro D
  have bound := h.decision (r.centre h pos live) zero loss gap cap
  rw [← Contact.launch,← Contact.launch] at bound
  have eq : ∀ᶠ t in 𝓝[>] (0:ℝ), D t = Contact.order (trace u) 0 t := by
    filter_upwards [Ioo_mem_nhdsGT pos] with t ht
    rw [Contact.zero]
    exact (h.later ((exactWeight u).live_prefix ht.1.le ht.2.le live)).left
  have start : Contact.order (trace u) 0 0 = 0 := by
    rw [Contact.zero,PeriodicIVP.flow.initial,← h.left,zero]
  have quiet (l : ℕ) (hl : l < 1) : Contact.order (trace u) l 0 = 0 := by
    rw [show l = 0 by omega,start]
  rcases lt_trichotomy (Contact.order (trace u) 1 0) 0 with neg|flat|pos'
  · right
    filter_upwards [eq,Contact.negative (h.law live) pos quiet neg] with t e d
    exact e.trans_lt d
  · right
    have hit : Contact.order (trace u) 2 0 < 0 := by linarith
    have prior (l : ℕ) (hl : l < 2) : Contact.order (trace u) l 0 = 0 := by
      interval_cases l
      · exact start
      exact flat
    filter_upwards [eq,Contact.negative (h.law live) pos prior hit] with t e d
    exact e.trans_lt d
  left
  filter_upwards [eq,Contact.positive (h.law live) pos quiet pos'] with t e d
  exact d.trans_eq e.symm

end
end APulso.Interference.Cosine
