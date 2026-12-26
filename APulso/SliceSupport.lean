import APulso.StripCoast
import APulso.StripSilence
import APulso.StillStart

/-! The y,z average in Fourier coordinates. Reality gives the negative
longitudinal frequencies from the nonnegative ones. -/

namespace APulso.Slice
open Toromi Toromi.Sobolev Toromi.GlobalControl Toromi.PeriodicStability
open Toromi.SuccessorProcedure Toromi.Lifetime Set
noncomputable section

/-- In the whole transverse mean only the vertical coefficient at K
and its conjugate can contribute. -/
def Only (K : ℕ) (x : State) : Prop :=
  ∀ k : ℕ, x.val (k,0,0) 0 = 0 ∧ x.val (k,0,0) 1 = 0 ∧
    (k ≠ K → x.val (k,0,0) 2 = 0)

variable {ι : Type} [Fintype ι] {q : ι → ℕ} {b H t : ℝ} {u : ℝ → State} {K N : ℕ}

/-- Absence in the initial strip suffices for absence in the
averages throughout the coast. -/
theorem only_of_strips (hq : ∀ i, 0 < q i) (hu : Arc u (fun _ => 0) 0 H)
    (gap : Vertical ((u 0).val - (stream hq b 0).val))
    (off : ∀ k : ℕ, k ≠ K → ∀ j, rows k 1 u j 0 = 0) (ht : t ∈ Icc 0 H) :
    Only K (u t) := by
  have v := stream_vertical hq hu gap t ht
  intro k
  have e := stream_off hq b t (k,0,0) (.inr rfl)
  have x := v.first (k,0,0)
  have y := v.second (k,0,0)
  simp only [Pi.sub_apply, e, sub_zero] at x y
  refine ⟨x,y,fun ne => ?_⟩
  simpa [rows,key] using (strip k hq hu gap).silent (off k ne) 0 t ht

theorem start_only (hk : 0 < K) (hn : 0 < N) (m : ℕ) (b c : ℝ)
    (live : t ∈ (flowPrefix (start hk hn m b c)).attained) :
    Only K (PeriodicIVP.flow.value (start hk hn m b c) t) := by
  have e : stream (q := fun _ : Unit => N) (fun _ => hn) (b/2) 0 = wind hn b := by
    apply Subtype.ext
    simp [stream,sumState_val,show 2 * (b/2) = b by ring]
  apply only_of_strips (q := fun _ : Unit => N) (b := b/2) (fun _ => hn)
    (Arc.of_coast live) _ _ (right_mem_Icc.mpr live.1)
  · rw [e,PeriodicIVP.flow.initial]
    exact start_gap hk hn m b c
  · intro k ne j
    rw [rows,PeriodicIVP.flow.initial]
    exact start_other hk hn m b c k ne j

end
end APulso.Slice
