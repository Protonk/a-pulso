import APulso.Terminal
import APulso.WindowMemory

/-! What a lower bound on memory implies about the original runs.
The questions may use just one cut or a smaller family of kicks. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure
open Modes (Ball)
variable {a : State} {T r m Δ ε : ℝ}

/-- Whenever the width is unbounded at fixed positive tolerance,
some original runs must spend a fixed amount on arbitrarily short
positive intervals. The witness can depend on the scale. -/
theorem History.concentration_of_no_memory {H I : Type*} {endState : H → State}
    (w : ∀ h, History a (endState h)) (ask : I → Ball r × ℕ)
    (hm : 0 < m) (he : 0 < ε) (duration : ∀ h, (w h).elapsed ≤ T)
    (budget : ∀ h, 3 * ((w h).kickMass + r) ≤ observable a - m)
    (hard : ∀ n, ¬ ApproxWithBits (fun h => Modes.publicRecord (w h))
      (fun h q => fresh ((w h).edited (ask q).1.val (ask q).2) a) ε n) (hd : 0 < Δ) :
    ∃ h u v, 0 ≤ u ∧ u < v ∧ v ≤ (w h).elapsed ∧ v-u ≤ Δ ∧
      actionCeiling m ε < (w h).accrued v - (w h).accrued u := by
  by_contra! no
  have win (h : H) : (w h).Window Δ (actionCeiling m ε) := by
    intro u v lo uv hi short
    rcases uv.eq_or_lt with rfl | lt
    · rw [sub_self]
      exact (actionCeiling_pos hm he).le
    exact no h _ _ lo lt hi short
  obtain ⟨n,scheme⟩ := window_memory T r hm he hd
  obtain ⟨send,read,ok⟩ := scheme w duration budget win
  exact hard n ⟨send,fun p msg q => read p msg (ask q),fun h q => ok h (ask q)⟩

namespace Modes

/-- Apply the general necessity result to the nonlinear return family
with the single fixed cut after the second kick. -/
theorem return_concentration (ht : 0 < T) (hr : 0 < r) (small : r ≤ 1/24) (hd : 0 < Δ) :
    ∃ (w : Returns T) (u v : ℝ), 0 ≤ u ∧ u < v ∧ v ≤ w.val.elapsed ∧ v-u ≤ Δ ∧
      actionCeiling (1/8) (r^2/100000) < w.val.accrued v - w.val.accrued u := by
  apply History.concentration_of_no_memory (T := T) (fun w : Returns T => w.val)
    (fun d : Ball r => (d,3)) (by norm_num) (by positivity) (fun w => w.property.1) _
    (fresh_scale ht hr small).2 hd
  intro w
  rw [still_G]
  linarith only [w.property.2.1,small]

end Modes
end APulso
