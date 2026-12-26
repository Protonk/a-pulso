import APulso.Observations
import APulso.Pointwise

/-! A finite message for a continuous force. The writer sees the original
run. The reader chooses both a kick and a time after erasure. The same
word serves every replay for which a regular continuation is supplied. -/

namespace APulso
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Set Filter
open Modes (Ball)
open scoped Topology
noncomputable section

/-- The reader and width are independent of the force. The original
action modulus and terminal reserve suffice. The post-jump solution
does not have to obey a common modulus or a common regularity bound. -/
theorem continuous_reader {H m ε : ℝ} (r : ℝ) (hH : 0 ≤ H) (hm : 0 < m) (he : 0 < ε)
    {ω : ℝ → ℝ} (zero : ω 0 = 0) (small : ContinuousWithinAt ω (Ici 0) 0) :
    ∃ n : ℕ, ∀ a : State,
      ∃ read : (Fin n → Bool) → Ball r → ℝ → ℝ → State → ℝ, StableReader read ∧
        ∀ g v : ℝ → State, v 0 = a →
          ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H) →
          Arc v (fun t => (g t).val) 0 H →
          m + 3*r ≤ arcWeight v 0 H * observable (v H) →
          (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ H → arcAction v t - arcAction v s ≤ ω (t-s)) →
          ∃ msg, ∀ τ ∈ Icc 0 H, ∀ (d : Ball r) (u : ℝ → State),
            Arc u (fun t => (g t).val) τ H → u τ = addKick (v τ) d.val →
            |read msg d τ H (v H) - observable (u H)| ≤ ε := by
  obtain ⟨n,scheme⟩ := limit_reader_partial r hH hm he zero small
  refine ⟨n,fun a => ?_⟩
  obtain ⟨read,stable,use⟩ := scheme a
  refine ⟨read,stable,?_⟩
  intro g v init cg hv reserve modulus
  subst a
  obtain ⟨F,data⟩ := Primitive.has_input g hH cg
  obtain ⟨h,fine,p,y,w,eq⟩ := hv.approximations hH data
  obtain ⟨endpoint,spent⟩ := Mesh.observations p fine data hv w eq
  have clocks := fun i => (p i).realized _ (w i) (eq i)
  obtain ⟨msg,ok⟩ := use w (v H) (arcAction v)
    (Eventually.of_forall (fun i => (clocks i).1)) endpoint spent reserve modulus
  refine ⟨msg,?_⟩
  intro τ ht d u hu jump
  apply ok τ ht d
  have pre := hv.restrict (s := 0) le_rfl ht.2
  refine (Mesh.edited_tendsto p fine hH cg ht pre hu jump).congr' ?_
  exact Eventually.of_forall fun i =>
    congrArg (fun cs => fresh cs (v 0)) ((clocks i).2 d.val τ).symm

end
end APulso
