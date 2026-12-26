import APulso.LossFeedback
import APulso.Interaction

/-! The feedback that cancels advection on a transverse replay uses only
three Fourier waves. Its realized command is continuous in H⁵. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
noncomputable section

/-- For a sum of two cosines, the whole advective term consists of
the two sine waves from the mixed interaction. -/
theorem Wave.pair_advection (p q : Wave.Mode) (hp : q.k + p.k ≠ 0) (hm : q.k - p.k ≠ 0)
    (x y : ℝ) :
    let u := addKick (Wave.cosine p x) (Wave.cosine q y)
    bilinear u.val u.val =
      (Wave.sine (Wave.high p q hp) (x*y/2)).val + (Wave.sine (Wave.low p q hm) (x*y/2)).val := by
  have conv (u v : State) : converges u.val v.val :=
    convolution_converges (lower_order u.property.1.1 (by decide : 0 ≤ 5) u.property.2)
      (lower_order v.property.1.1 (by decide : 1 ≤ 5) v.property.2)
  dsimp only
  rw [← Wave.interaction]
  funext k
  let a := Wave.cosine p x
  let b := Wave.cosine q y
  have eq := subtract_vector_fields a.val b.val (conv a a) (conv a b) (conv b a) (conv b b) k
  simpa only [a, b, addKick, Pi.add_apply, Wave.cosine_bilinear, Pi.zero_apply, sub_zero, add_zero] using eq

namespace Feedback
open Nine

/-- On these paths the state-dependent command has an admissible H⁵
realization, for every continuous amplitude and every kick size. -/
theorem live_regular {a : ℝ → ℝ} (ca : Continuous a) (ε s : ℝ) :
    ∃ g : ℝ → State, Continuous (fun x => hilbert5 (g x)) ∧
      ∀ t, (g t).val = (force (addKick (ux a t) (carrier ε s t))).val -
        bilinear (addKick (ux a t) (carrier ε s t)).val (addKick (ux a t) (carrier ε s t)).val := by
  have hp : hMode.k + xMode.k ≠ 0 := by decide
  have hm : hMode.k - xMode.k ≠ 0 := by decide
  let p := Wave.high xMode hMode hp
  let q := Wave.low xMode hMode hm
  let b (t : ℝ) := a t * speed ε s t / 2
  refine ⟨fun t => stateDifference (Wave.cosine xMode (controller (a t)))
      (addKick (Wave.sine p (b t)) (Wave.sine q (b t))), ?_, ?_⟩
  · have cb : Continuous b := by unfold b speed; fun_prop
    apply (((continuous_controller.comp ca).smul
      (continuous_const (y := hilbert5 (Wave.cosine xMode 1)))).sub
      (cb.smul (continuous_const (y := hilbert5 (Wave.sine p 1) + hilbert5 (Wave.sine q 1))))).congr
    intro t
    apply lp.ext
    funext k
    change controller (a t) • length k ^ 5 • (Wave.cosine xMode 1).val k -
      b t • (length k ^ 5 • (Wave.sine p 1).val k + length k ^ 5 • (Wave.sine q 1).val k) =
      length k ^ 5 • ((Wave.cosine xMode (controller (a t))).val k -
        ((Wave.sine p (b t)).val k + (Wave.sine q (b t)).val k))
    rw [Wave.cosine_scaled xMode (controller _), Wave.sine_scaled p (b t),
      Wave.sine_scaled q (b t), Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_sub,
      smul_add, smul_add, smul_comm (controller _), smul_comm (b t), smul_comm (b t)]
  · intro t
    have eq : amplitude (addKick (ux a t) (carrier ε s t)) = a t := by
      simpa only [amplitude, row, addKick, carrier, Pi.add_apply, PiLp.add_apply, kick_flat, add_zero]
        using amplitude_ux a t
    rw [force, eq, ux, carrier, kick, Wave.pair_advection xMode hMode hp hm]
    rfl

end Feedback
end
end APulso
