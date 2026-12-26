import APulso.Clock
import APulso.Unweight
import APulso.WienerNet

/-! Estimate the undiscounted terminal value from the selected kick
and the clock at its insertion. The estimates apply after any common
continuation, so the same time bins control the fresh comparison after
halving the tolerance. -/

namespace APulso.History
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
noncomputable section
variable {a b d e : State} {w : History a b} {K T m ε l : ℝ}

/-- The original prefix discount is at most one. A common tail can
therefore be included in the suffix to which payoff stability applies. -/
theorem move_kick_tail (w : History a b) (d e : State) (i : ℕ) (tail : List Instruction) :
    |payoff (w.edited d i ++ tail) a - payoff (w.edited e i ++ tail) a| ≤
      3 * minusOne (d.val - e.val) := by
  let p := w.prefixAt i
  have split : p.2.events = w.events.take i := prefixAt_events w i
  simp only [edited, ← split, List.append_assoc, List.cons_append, payoff_events,
    ← mul_sub, abs_mul, abs_of_pos (weight_pos _), payoff_kick]
  apply (mul_le_of_le_one_left (abs_nonneg _) p.2.weight_le_one).trans
  simpa only [addKick, add_sub_add_left_eq_sub] using
    payoff_lipschitz (w.events.drop i ++ tail) (addKick p.1 d) (addKick p.1 e)

theorem room.fresh_move (r : w.room d m) (s : w.room e m) (hm : 0 < m) (i : ℕ) :
    m * |fresh (w.edited d i) a - fresh (w.edited e i) a| ≤
      6 * minusOne (d.val - e.val) := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_assoc]
  apply fresh_gap hm (r.inserted_floor i) (hm.trans_le (s.inserted_floor i)) zero_le_one
  intro tail
  rw [one_mul]
  exact w.move_kick_tail d e i tail

theorem room.fresh_meter (r : w.room d m) (hm : 0 < m) (hl : 0 < l) (i j : ℕ) :
    m * |fresh (w.edited d i) a - fresh (w.edited d j) a| ≤
      2 * |w.meter d l i - w.meter d l j| := by
  apply fresh_gap hm (r.inserted_floor i) (hm.trans_le (r.inserted_floor j)) zero_le_one
  intro tail
  rw [one_mul]
  exact w.insertedQ_meter_tail d hl tail i j

/-- A time bin and the entire action each consume half the available
meter variation. The reader only needs the time bin. -/
theorem room.fresh_clock_oscillation (r : w.room d m) (hm : 0 < m) (he : 0 < ε)
    (ht : w.elapsed ≤ T) {i j : ℕ}
    (same : clockBin d T m (ε/2) (w.stamp i).1 = clockBin d T m (ε/2) (w.stamp j).1) :
    |fresh (w.edited d i) a - fresh (w.edited d j) a| ≤ ε := by
  let c := timeRate d (trade m (ε/2))
  let k := 5 * trade m (ε/2) / 2
  have hp := trade_pos hm (half_pos he)
  have nn : 0 ≤ c := timeRate_nonneg d hp
  have hk : 0 ≤ k := by unfold k; positivity
  have time (n : ℕ) : 0 ≤ c * (w.stamp n).1 ∧ c * (w.stamp n).1 ≤ c*T :=
    ⟨mul_nonneg nn (w.stamp_bounds n).1.1,
     mul_le_mul_of_nonneg_left ((w.stamp_bounds n).1.2.trans ht) nn⟩
  have t := abs_sub_le_of_floorBin_eq (by positivity : 0 < m*(ε/2)/2) (time i) (time j) same
  have act (n : ℕ) : 0 ≤ k * (w.stamp n).2 ∧ k * (w.stamp n).2 ≤ m * (ε/2) / 2 :=
    ⟨mul_nonneg hk (w.stamp_bounds n).2.1,
     (mul_le_mul_of_nonneg_left ((w.stamp_bounds n).2.2.trans (r.action_le hm)) hk).trans
       (trade_bound hm (half_pos he))⟩
  apply (mul_le_mul_iff_right₀ hm).mp
  apply (r.fresh_meter hm hp i j).trans
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 2), ← abs_mul, abs_le]
  unfold meter
  dsimp [c, k] at t act
  constructor <;> linarith only [(abs_le.mp t).1, (abs_le.mp t).2,
    (act i).1, (act i).2, (act j).1, (act j).2]

/-- Each bin stores a scalar of absolute value at most one. -/
def freshClockBits (d : State) (T m ε : ℝ) : ℕ :=
  binBits (⌊timeRate d (trade m (ε/2)) * T / (m*(ε/2)/2)⌋₊ + 1) 1 ε

variable {H D : Type*} {endState : H → State}

theorem fresh_clock_memory (w : ∀ h, History a (endState h)) (d : State)
    (hm : 0 < m) (he : 0 < ε) (duration : ∀ h, (w h).elapsed ≤ T)
    (margin : ∀ h, (w h).room d m) :
    ReadAt (fun h i => clockBin d T m (ε/2) ((w h).stamp i).1)
      (fun h i => fresh ((w h).edited d i) a) ε (freshClockBits d T m ε) := by
  have scheme := readAt_of_bins (answer := fun h i => fresh ((w h).edited d i) a)
    (fun h i => clockBin d T m (ε/2) ((w h).stamp i).1) he
    (fun _ _ => abs_fresh_le_one _ _)
    (fun h _ _ => (margin h).fresh_clock_oscillation hm he (duration h))
  simpa only [Fintype.card_fin, freshClockBits] using scheme

/-- Choose a width before specifying any histories or even their initial
state. The representatives belong to the allowed kick family, so they
have the same payoff floor. Only finitely many time rates are used. -/
theorem fresh_catalogue_uniform (kick : D → State) (T : ℝ) (hm : 0 < m) (he : 0 < ε)
    (bound : ∀ z, wiener (kick z).val ≤ K) :
    ∃ b : ℕ, ∀ {H : Type*} {a : State} {endState : H → State}
      (w : ∀ h, History a (endState h)), (∀ h, (w h).elapsed ≤ T) →
      (∀ h z, (w h).room (kick z) m) →
      ReadAt (fun h (q : D × ℕ) => (q.1, ((w h).stamp q.2).1))
        (fun h q => fresh ((w h).edited (kick q.1) q.2) a) ε b := by
  obtain ⟨n, rep, pick, cover⟩ := wiener_catalogue kick bound (by positivity : 0 < m*ε/12)
  let size := fun j => freshClockBits (kick (rep j)) T m (ε/2)
  refine ⟨∑ j, size j, ?_⟩
  intro H a endState w duration margin
  have schemes := fun j => fresh_clock_memory w (kick (rep j)) hm (half_pos he) duration
    (fun h => margin h (rep j))
  unfold ReadAt at schemes
  choose send read ok using schemes
  let M := ∀ j, Fin (size j) → Bool
  let useTable (msg : M) (key : D × ℝ) :=
    let j := pick key.1
    read j (msg j) (clockBin (kick (rep j)) T m (ε/2/2) key.2)
  apply readAt_of_finite (M := M) (fun h j => send j h) useTable
  · rintro h ⟨z, i⟩
    have close : |fresh ((w h).edited (kick (rep (pick z))) i) a -
        fresh ((w h).edited (kick z) i) a| ≤ ε/2 := by
      rw [abs_sub_comm]
      apply (mul_le_mul_iff_right₀ hm).mp
      apply ((margin h z).fresh_move (margin h (rep (pick z))) hm i).trans
      linarith only [cover z]
    exact (abs_sub_le _ _ _).trans ((add_le_add (ok (pick z) h i) close).trans_eq (add_halves ε))
  · unfold M
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum, le_refl]

/-- A single message works for every kick in a Wiener-bounded family
and every cut. The reader learns only that kick and its time. -/
theorem fresh_catalogue (w : ∀ h, History a (endState h)) (kick : D → State)
    (hm : 0 < m) (he : 0 < ε) (duration : ∀ h, (w h).elapsed ≤ T)
    (margin : ∀ h z, (w h).room (kick z) m)
    (bound : ∀ z, wiener (kick z).val ≤ K) :
    ∃ b : ℕ, ReadAt (fun h (q : D × ℕ) => (q.1, ((w h).stamp q.2).1))
      (fun h q => fresh ((w h).edited (kick q.1) q.2) a) ε b := by
  obtain ⟨b, scheme⟩ := fresh_catalogue_uniform kick T hm he bound
  exact ⟨b, scheme w duration margin⟩

end
end APulso.History
