import APulso.Endpoint
import APulso.Target
import APulso.Resonance
import APulso.Resolution
import APulso.Coarse

/-! Estimating only the fresh unforced value after the edit. All
questions share a fixed cut immediately after the second kick. -/

namespace APulso.Modes
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Filter Real HeatRay
open scoped Topology
noncomputable section

/-- Error from the coast and from stopping with a nonzero heat factor. -/
def allowance (N M D : ℕ) (h : ℝ) : ℝ :=
  48 * h * (7*N + (N:ℝ)^2 * ((2+D)/M)) + 9 * decay N h

/-- First choose the desired attenuation, then dilate the shell while
holding that attenuation fixed. -/
theorem short_allowance {T η : ℝ} (ht : 0 < T) (he : 0 < η) {D : ℕ} (hd : 0 < D) :
    ∃ M : ℕ, 0 < M ∧ ∃ h : ℝ, 0 < h ∧ 2*h ≤ T ∧ allowance (M*D) M D h < η := by
  have vanish : Tendsto (fun x : ℝ => 9 * exp (-x)) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul 9
  obtain ⟨c,hc,small⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (vanish.eventually (gt_mem_nhds he))).exists
  let r (m : ℕ) : ℝ := ((m * D : ℕ) : ℝ)
  have inf : Tendsto r atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m hd) tendsto_id
  have clock : Tendsto (fun m => 2*(c / r m^2)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := c)).div_atTop
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp inf)).const_mul 2

  have err : Tendsto (fun m : ℕ => 48*c*(7/r m + (2+(D:ℝ))/m) + 9*exp (-c))
      atTop (𝓝 (9*exp (-c))) := by
    have e₁ := (tendsto_const_nhds (x := (7:ℝ))).div_atTop inf
    have e₂ := (tendsto_const_nhds (x := 2+(D:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using (((e₁.add e₂).const_mul (48*c)).add_const (9*exp (-c)))
  obtain ⟨M,hM,time,price⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((clock.eventually (gt_mem_nhds ht)).and (err.eventually (gt_mem_nhds small)))).exists
  have hr : 0 < r M := Nat.cast_pos.mpr (Nat.mul_pos hM hd)
  refine ⟨M,hM,c/r M^2, by positivity,time.le, ?_⟩
  apply lt_of_eq_of_lt _ price
  change 48 * (c/r M^2) * (7 * r M + r M^2 * ((2+(D:ℝ))/M)) +
    9 * exp (-(r M)^2 * (c/r M^2)) = _
  rw [neg_mul, mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne')]
  congr 1
  field_simp

/-- Fresh value after a further unforced wait at the matching low wave. -/
def matched (r s : ℝ) := exp (-((exp (-2*s) * (r/128))^2)/2)

theorem matched_lt {r : ℝ} (hr : 0 < r) (s : ℝ) : matched r s < 1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (neg_neg_of_pos (sq_pos_of_pos (by positivity))) (by norm_num))

theorem target_wait (r : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    APulso.fresh [.coast s] (target (r/2)) = matched r s := by
  have co := (Wave.sine_line lowMode (r/2/64)).coast hs
  rw [target, fresh_coast_of_live _ _ co.1, fresh_nil, co.2.1, HeatLine.decay, low_length_sq]
  rw [show exp (-2*s) * (r/2/64) = (exp (-2*s) * r/2)/64 by ring]
  exact (target_G (exp (-2*s) * r/2)).trans (by unfold matched; congr 3; ring)

theorem still_wait {s : ℝ} (hs : 0 ≤ s) :
    APulso.fresh [.coast s] still = 1 := by
  rw [show still = target 0 by
    apply Subtype.ext
    rw [still_val, target, Wave.sine_scaled, zero_div, zero_smul]]
  simpa [matched] using target_wait 0 hs

variable {T r η s ε : ℝ}

/-- The question is always at cut 3. The original instruction list
ends with the scheduled kick, after which we can wait as long as desired. -/
def terminal (s : ℝ) (w : Returns T) (d : Ball r) :=
  APulso.fresh (w.val.edited d.val 3 ++ [.coast s]) still

/-- Every edit here and every subsequent unforced wait is attained.
The augmented program has the same discounted reply as the edit alone. -/
theorem terminal_attained (small : r ≤ 1/24) (hs : 0 ≤ s) (w : Returns T) (d : Ball r) :
    (History.start (a := still)).future (w.val.edited d.val 3 ++ [.coast s]) =
      some (w.val.insertedQ d.val 3) := by
  have pos : 0 < w.val.insertedQ d.val 3 := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/8)
    ((w.val.room_of_budget _ (budget small w d)).inserted_floor 3)
  rw [History.start_future_of_pos, payoff_wait hs]
  · rfl
  · rw [payoff_wait hs]
    exact pos

/-- A single family of histories and probes works simultaneously for
every unforced waiting time, with a uniform absolute error. -/
theorem terminal_table (ht : 0 < T) (hr : 0 < r) (small : r ≤ 1/24)
    (he : 0 < η) (n : ℕ) :
    ∃ (w : Fin n → Returns T) (d : Fin n → Ball r),
      (∀ i j, publicRecord (w i).val = publicRecord (w j).val) ∧
      ∀ i j s, 0 ≤ s →
        |terminal s (w i) (d j) - (if i = j then matched r s else 1)| < η := by
  obtain ⟨D,hD,family⟩ := exists_oblique n
  obtain ⟨M,hM,h,hh,dur,err⟩ := short_allowance ht he hD
  obtain ⟨p,sep⟩ := family M hM
  have size : |r/2| ≤ 1/48 := by rw [abs_of_pos (by positivity)]; linarith
  have one : |r/2| ≤ 1 := by linarith
  let w (i : Fin n) := longReturn (p i).toDirection hh dur
  let d (j : Fin n) : Ball r := ⟨probe (p j) (r/2), by
    refine (probe_size (p j) _).trans ?_
    rw [abs_of_pos (by positivity)]
    linarith⟩
  refine ⟨w,d,fun _ _ => longTurn_record _ _ _ _, ?_⟩
  intro i j s hs
  split
  next eq =>
    subst j
    have x := endpoint (p i) (p i) size hh (target (r/2))
      (target_mass _ one) (target_plus _ one)
      (by rw [target_size, abs_div]; norm_num; linarith)
      (by rw [target_G]; exact exp_pos _) hs (resonance_same _ _ one rfl)
    rw [target_wait r hs] at x
    exact x.trans_lt err
  next ne =>
    have x := endpoint (p i) (p j) size hh still
      (by simp [still_val, wiener])
      (by simp [still_val, plusOne, Sobolev.profile])
      (by simp [still_val, minusOne, negativeRow])
      (by rw [still_G]; norm_num) hs (resonance_other _ _ (sep i j ne) _ one rfl)
    rw [still_wait hs] at x
    exact x.trans_lt err

/-- The width cannot be bounded even if the reader names only the
kick. Fix the delay s before writing the message. -/
theorem no_terminal_memory (ht : 0 < T) (hr : 0 < r) (small : r ≤ 1/24)
    (hs : 0 ≤ s) (gap : 2*ε < 1 - matched r s) (b : ℕ) :
    ¬ ApproxWithBits (fun w : Returns T => publicRecord w.val)
      (fun w (d : Ball r) => terminal s w d) ε b := by
  intro scheme
  let η := (1 - matched r s - 2*ε)/2
  have pos : 0 < η := by unfold η; linarith
  obtain ⟨w,d,equal,table⟩ := terminal_table ht hr small pos (2^b+1)
  have width := scheme.diagonal_le w equal d (by
    intro i j ne
    have hit := table i i s hs
    have miss := table j i s hs
    rw [if_pos rfl, abs_lt] at hit
    rw [if_neg ne.symm, abs_lt] at miss
    refine lt_of_lt_of_le ?_ (neg_le_abs _)
    unfold η at hit miss
    linarith only [hit.2, miss.1])
  exact (Nat.lt_succ_self _).not_ge width

/-- In particular the undiscounted value at the final kick, with no
extra wait, already requires unbounded memory at a fixed tolerance. -/
theorem no_fresh_memory (ht : 0 < T) (hr : 0 < r) (small : r ≤ 1/24)
    (gap : 2*ε < 1 - exp (-((r/128)^2)/2)) (b : ℕ) :
    ¬ ApproxWithBits (fun w : Returns T => publicRecord w.val)
      (fun w (d : Ball r) => APulso.fresh (w.val.edited d.val 3) still) ε b := by
  have zero : 2*ε < 1 - matched r 0 := by simpa [matched] using gap
  simpa only [terminal, fresh_zero] using no_terminal_memory ht hr small le_rfl zero b

/-- For the same public record, domain and fixed cut, the coarse
and fine tolerances are both quadratic in the allowed radius. -/
theorem fresh_scale (ht : 0 < T) (hr : 0 < r) (small : r ≤ 1/24) :
    let remember := ApproxWithBits (fun w : Returns T => publicRecord w.val)
      (fun w (d : Ball r) => APulso.fresh (w.val.edited d.val 3) still)
    remember (16*r^2) 0 ∧ ∀ b, ¬ remember (r^2/100000) b :=
  ⟨coarse_fixed T hr small le_rfl, no_fresh_memory ht hr small (resolution hr small)⟩

theorem example_fresh (ht : 0 < T) (b : ℕ) :
    ¬ ApproxWithBits (fun w : Returns T => publicRecord w.val)
      (fun w (d : Ball (1/24)) => APulso.fresh (w.val.edited d.val 3) still) (1/10^8) b :=
  no_fresh_memory ht (by norm_num) le_rfl example_resolution b

/-- No fixed number of bits suffices for the same accuracy anywhere
in the first full time unit after the edit, even for a preselected delay. -/
theorem example_wait (ht : 0 < T) (hs : 0 ≤ s) (stop : s ≤ 1) (b : ℕ) :
    ¬ ApproxWithBits (fun w : Returns T => publicRecord w.val)
      (fun w (d : Ball (1/24)) => terminal s w d) (1/10^10) b :=
  no_terminal_memory ht (by norm_num) le_rfl hs (example_wait_resolution hs stop) b

/-- Ask only whether the edited endpoint falls below a fixed level. -/
def below (s level : ℝ) (w : Returns T) (d : Ball r) : Bool :=
  decide (terminal s w d < level)

theorem no_terminal_decision (ht : 0 < T) (hr : 0 < r) (small : r ≤ 1/24)
    (hs : 0 ≤ s) {level : ℝ} (low : matched r s < level) (high : level < 1) (b : ℕ) :
    ¬ WithBits (fun w : Returns T => publicRecord w.val)
      (fun w (d : Ball r) => below s level w d) b := by
  rintro ⟨send, read, ok⟩
  obtain ⟨w,d,same,table⟩ := terminal_table ht hr small
    (lt_min (sub_pos.mpr low) (sub_pos.mpr high)) (2^b+1)
  have inj : Function.Injective (send ∘ w) := by
    intro i j eq
    by_contra ne
    change i ≠ j at ne
    have hit := table i i s hs
    have miss := table j i s hs
    rw [if_pos rfl, abs_lt] at hit
    rw [if_neg ne.symm, abs_lt] at miss
    have yes : terminal s (w i) (d i) < level := by linarith only [(lt_min_iff.mp hit.2).1]
    have no : level < terminal s (w j) (d i) := by
      linarith only [miss.1, min_le_right (level - matched r s) (1-level)]
    have sameAnswers : below s level (w i) (r := r) = below s level (w j) := by
      change send (w i) = send (w j) at eq
      exact (ok _).symm.trans ((congr (congrArg read (same i j)) eq).trans (ok _))
    simpa [below, yes, no.not_gt] using congrFun sameAnswers (d i)
  have width : 2^b+1 ≤ 2^b := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ inj
  exact (Nat.lt_succ_self _).not_ge width

end
end APulso.Modes
