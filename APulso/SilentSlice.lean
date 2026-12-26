import APulso.SliceStability
import APulso.FiniteLaunch

/-! Exact finite-order silence of the whole transverse mean. This
observation includes both real quadratures. All derivatives exist on
the actual unforced future. -/

namespace APulso.Slice
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.GlobalControl
open Toromi.Lifetime Toromi.SuccessorProcedure Set
noncomputable section

variable {m L : ℕ} {a : Option (Fin m) → ℂ} {b : ℝ}

structure Quiet (m : ℕ) (x : State) : Prop where
  fresh : 0 < observable x
  only : ∀ t, 0 ≤ t → Only 1 (PeriodicIVP.flow.value x t)
  rates : ∀ n t, 0 ≤ t → HasDerivWithinAt (jet n (meanRow 1 x))
    (jet (n+1) (meanRow 1 x) t) (Ici t) t
  cont : ∀ n, ContinuousOn (jet n (meanRow 1 x)) (Ico 0 1)
  quiet : ∀ n ≤ m, jet n (meanRow 1 x) 0 = 0

theorem Cancelled.realized (done : Cancelled L b a) (hL : 2 ≤ L)
    (fresh : 0 < observable (launch hL b a)) : Quiet m (launch hL b a) := by
  let x := launch hL b a
  have arc (H : ℝ) (hH : 0 ≤ H) :=
    Arc.of_coast ((exactWeight x).global_of_pos fresh H hH)
  have init : PeriodicIVP.flow.value x 0 = launch hL b a := PeriodicIVP.flow.initial _
  refine ⟨fresh,fun t ht => launch_only (arc t ht) init (right_mem_Icc.mpr ht),
    ?_,fun n => (launch_system (arc 1 zero_le_one) init).jet_cont n 0,
    done.quiet (arc 1 zero_le_one) init one_pos⟩
  intro n t ht
  exact (launch_system (arc (t+1) (by linarith)) init).jet_rate n 0 t ⟨ht,lt_add_one _⟩

theorem Cancelled.neg (done : Cancelled L b a) : Cancelled L b (-a) := by
  intro i
  simp only [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,done i,neg_zero]

theorem launch_neg (hL : 2 ≤ L) (b : ℝ) (a : Option (Fin m) → ℂ) :
    launch hL b (-a) =
      Vertical.mirror (launch hL b a) (stream (tone_pos (m := m) hL) b 0) := by
  have neg : (packet L (-a)).val = -(packet L a).val := by
    rw [packet,packet,sumState_val,sumState_val,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    let p := oblique (K := 1) one_pos 1 (tone L i)
    change (Wave.harmonic p (-(a i))).val = -(Wave.harmonic p (a i)).val
    simpa using Wave.harmonic_scaled p (a i) (-1)
  apply Subtype.ext
  simp only [launch,addKick,Vertical.mirror,stateDifference,add_sub_cancel_left,neg]
  abel

theorem launch_price (hL : 2 ≤ L) (b : ℝ) (a : Option (Fin m) → ℂ) :
    minusOne (launch hL b (-a)).val = minusOne (launch hL b a).val := by
  rw [launch_neg,mirror_size (launch_gap hL b a) (stream_flat _ _ _)]

theorem launch_reflect (hL : 2 ≤ L) (b : ℝ) (a : Option (Fin m) → ℂ)
    {t : ℝ} (tx : t ∈ (flowPrefix (launch hL b a)).attained)
    (ty : t ∈ (flowPrefix (launch hL b (-a))).attained) :
    let x := launch hL b a
    let y := launch hL b (-a)
    flowAction x t = flowAction y t ∧
      observable (PeriodicIVP.flow.value x t) = observable (PeriodicIVP.flow.value y t) ∧
      meanRow 1 y t = -meanRow 1 x t := by
  obtain ⟨act,obs,anti⟩ := mirror_coast (stream (tone_pos (m := m) hL) b)
    (fun _ _ => stream_coast _ _ _) (fun _ _ => stream_plane _ _ _)
    (fun _ _ => stream_flat _ _ _) (launch_gap hL b a) (launch_neg hL b a) tx ty
  exact ⟨act,obs,anti _⟩

end
end APulso.Slice
