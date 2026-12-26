import APulso.Replacement
import APulso.FreshClock
import APulso.LateKick
import APulso.Visible

/-! A single bound on the action in short intervals gives a finite
message for all late choices of kick and mark. The reader gets the
two physical times and the original terminal field. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Modes (Ball)
noncomputable section
variable {a b : State} {T r m Δ η ε : ℝ}

/-- The action ceiling depends only on the accuracy and the margin. -/
def actionCeiling (m ε : ℝ) : ℝ := windowLimit (m*ε/68)

theorem actionCeiling_pos (hm : 0 < m) (he : 0 < ε) : 0 < actionCeiling m ε := by
  unfold actionCeiling windowLimit
  positivity

/-- The original discounted reading can itself certify the reserve. -/
structure WindowRun (a : State) (T r m Δ η : ℝ) where
  endpoint : State
  history : History a endpoint
  duration : history.elapsed ≤ T
  reserve : m + 3*r ≤ history.reading
  window : history.Window Δ η

theorem History.reserve_of_budget (w : History a b)
    (budget : 3 * (w.kickMass + r) ≤ observable a - m) : m + 3*r ≤ w.reading := by
  unfold reading
  linarith only [(abs_le.mp w.bound).1, w.cost_le_kickMass, budget]

theorem WindowRun.radius (x : WindowRun a T r m Δ η) (hm : 0 < m) : r ≤ 1/3 := by
  have h : x.history.reading ≤ 1 :=
    (mul_le_of_le_one_right x.history.weight_pos.le (G_le_one _)).trans
      x.history.weight_le_one
  linarith only [x.reserve, hm, h]

theorem WindowRun.room (x : WindowRun a T r m Δ η) (d : Ball r) :
    x.history.room d.val m :=
  (add_le_add le_rfl (mul_le_mul_of_nonneg_left d.property (by norm_num : (0:ℝ) ≤ 3))).trans
    x.reserve

/-- The dependence on the public endpoint will also matter for limits. -/
def StableReader {n : ℕ} (read : (Fin n → Bool) → Ball r → ℝ → ℝ → State → ℝ) : Prop :=
  ∀ msg d t u x y, |read msg d t u x - read msg d t u y| ≤ 3 * minusOne (x.val - y.val)

/-- Choose the width before the opening state. One reader works for
every run with that opening, even when the terminal state varies. -/
theorem window_reader (T r : ℝ) (hm : 0 < m) (he : 0 < ε) (hΔ : 0 < Δ) :
    ∃ n : ℕ, ∀ a : State,
      ∃ (read : (Fin n → Bool) → Ball r → ℝ → ℝ → State → ℝ), StableReader read ∧
        ∀ x : WindowRun a T r m Δ (actionCeiling m ε), ∃ msg, ∀ d i,
          |read msg d (x.history.stamp i).1 x.history.elapsed x.endpoint -
            fresh (x.history.edited d.val i) a| ≤ ε := by
  by_cases hr : r ≤ 1/3
  case neg =>
    refine ⟨0, fun _ => ⟨fun _ _ _ _ _ => 0, ?_, fun x => (hr (x.radius hm)).elim⟩⟩
    intro msg d t u x y
    rw [sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (minusOne_nonneg _)
  let ξ := m*ε/68
  have hx : 0 < ξ := by unfold ξ; positivity
  obtain ⟨K,_,good⟩ := regularizing_time hx hΔ
  have chooseDelay (d : Ball r) :
      ∃ s, Delay d.val Δ ξ s ∧ wiener (PeriodicIVP.flow.value d.val s).val ≤ K := by
    obtain ⟨s,hs,le,live,bk,first,sq⟩ := good d.val (d.property.trans hr)
    exact ⟨s,⟨hs,le,live,first,sq⟩,bk⟩
  choose s pick bounded using chooseDelay
  let smooth := fun d : Ball r => PeriodicIVP.flow.value d.val (s d)
  obtain ⟨n,scheme⟩ := History.fresh_catalogue_uniform smooth T hm (half_pos he) bounded
  refine ⟨n, fun a => ?_⟩
  let H := WindowRun a T r m Δ (actionCeiling m ε)
  have margin (x : H) (d : Ball r) : x.history.room (smooth d) m := by
    have small : minusOne (smooth d).val ≤ r :=
      (small_nonincreasing d.val ((d.property.trans hr).trans_lt (by norm_num))
        (pick d).live).trans d.property
    exact x.room ⟨smooth d, small⟩
  obtain ⟨send,table,ok⟩ := scheme (fun x : H => x.history) (fun x => x.duration) margin
  let read (msg : Fin n → Bool) (d : Ball r) (t u : ℝ) (b : State) :=
    if u-t ≤ s d then observable (addKick b (PeriodicIVP.flow.value d.val (u-t)))
    else table msg (d,t)
  refine ⟨read, ?_, fun x => ⟨send x, ?_⟩⟩
  · intro msg d t u x y
    unfold read
    split
    · simpa only [addKick, add_sub_add_right_eq_sub] using observable_lipschitz
        (addKick x (PeriodicIVP.flow.value d.val (u-t)))
        (addKick y (PeriodicIVP.flow.value d.val (u-t)))
    · rw [sub_self,abs_zero]
      exact mul_nonneg (by norm_num) (minusOne_nonneg _)
  intro d i
  have approx := x.history.replacement i hm hx (d.property.trans hr) (pick d) x.window (x.room d)
  have scale : 34*ξ = m*(ε/2) := by unfold ξ; ring
  rw [scale, mul_le_mul_iff_right₀ hm, History.remaining, abs_sub_comm] at approx
  apply (abs_sub_le _ _ _).trans
  refine (add_le_add ?_ approx).trans_eq (add_halves ε)
  unfold read
  split
  · rw [sub_self, abs_zero]
    exact (half_pos he).le
  · exact ok x (d,i)

/-- Right continuity at zero suffices. Monotonicity of ω is unnecessary. -/
theorem below_scale {ω : ℝ → ℝ} (zero : ω 0 = 0)
    (small : ContinuousWithinAt ω (Set.Ici 0) 0) (pos : 0 < η) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ t, 0 ≤ t → t ≤ Δ → ω t < η := by
  obtain ⟨δ, hd, close⟩ := Metric.continuousWithinAt_iff.mp small η pos
  refine ⟨δ/2,half_pos hd,?_⟩
  intro t nn short
  have h := close (show t ∈ Set.Ici (0:ℝ) from nn) (by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg nn]
    linarith)
  rw [Real.dist_eq,zero,sub_zero] at h
  exact (le_abs_self _).trans_lt h

theorem modulus_scale {ω : ℝ → ℝ} (zero : ω 0 = 0)
    (small : ContinuousWithinAt ω (Set.Ici 0) 0) (pos : 0 < η) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ {a b : State} (w : History a b), w.Controlled ω → w.Window Δ η := by
  obtain ⟨Δ,hd,close⟩ := below_scale zero small pos
  refine ⟨Δ,hd,?_⟩
  intro a b w control u v hu huv hv short
  exact (control u v hu huv hv).trans (close _ (sub_nonneg.mpr huv) short).le

namespace History

/-- With the full public record, the question need only specify the kick
and the number of instructions preceding the insertion. -/
theorem window_memory (T r : ℝ) (hm : 0 < m) (he : 0 < ε) (hΔ : 0 < Δ) :
    ∃ n : ℕ, ∀ {H : Type*} {a : State} {endState : H → State}
      (w : ∀ h, History a (endState h)), (∀ h, (w h).elapsed ≤ T) →
      (∀ h, 3 * ((w h).kickMass + r) ≤ observable a - m) →
      (∀ h, (w h).Window Δ (actionCeiling m ε)) →
      ApproxWithBits (fun h => Modes.publicRecord (w h))
        (fun h (q : Ball r × ℕ) => fresh ((w h).edited q.1.val q.2) a) ε n := by
  obtain ⟨n,scheme⟩ := window_reader T r hm he hΔ
  refine ⟨n,?_⟩
  intro H a endState w duration budget window
  obtain ⟨read,_,good⟩ := scheme a
  choose send ok using fun h => good
    ⟨_, w h, duration h, (w h).reserve_of_budget (budget h), window h⟩
  have keyed : ReadAt
      (fun h (q : Ball r × ℕ) => (q.1, ((w h).stamp q.2).1, (w h).elapsed, endState h))
      (fun h q => fresh ((w h).edited q.1.val q.2) a) ε n :=
    ⟨send, fun msg p => read msg p.1 p.2.1 p.2.2.1 p.2.2.2, fun h q => ok h q.1 q.2⟩
  apply keyed.of_visible
  intro h g same
  obtain ⟨last,time,stamp⟩ := Modes.visible same
  funext q
  exact Prod.ext rfl (Prod.ext (stamp _) (Prod.ext time last))

/-- One message per run works simultaneously for every late kick and
every mark across the class with the prescribed common modulus. -/
theorem controlled_memory (T r : ℝ) (hm : 0 < m) (he : 0 < ε) {ω : ℝ → ℝ}
    (zero : ω 0 = 0) (small : ContinuousWithinAt ω (Set.Ici 0) 0) :
    ∃ n : ℕ, ∀ {H : Type*} {a : State} {endState : H → State}
      (w : ∀ h, History a (endState h)), (∀ h, (w h).elapsed ≤ T) →
      (∀ h, 3 * ((w h).kickMass + r) ≤ observable a - m) →
      (∀ h, (w h).Controlled ω) →
      ApproxWithBits (fun h => Modes.publicRecord (w h))
        (fun h (q : Ball r × ℕ) => fresh ((w h).edited q.1.val q.2) a) ε n := by
  obtain ⟨Δ,hΔ,win⟩ := modulus_scale zero small (actionCeiling_pos hm he)
  obtain ⟨n,scheme⟩ := window_memory T r hm he hΔ
  refine ⟨n,?_⟩
  intro H a endState w duration budget control
  exact scheme w duration budget (fun h => win _ (control h))

end History
end
end APulso
