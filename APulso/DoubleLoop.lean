import APulso.Replay

/-! Two return loops on the same shear. Reversing the second loop preserves
the recorded magnitudes, action and price at every kick. It reverses the
effect on terminal loss of omitting the second kick of the first loop. -/

namespace APulso.DoubleLoop
open APulso.Replay
noncomputable section

/-- Start at rest, kick immediately, then wait one heat half-life between
kicks. The first loop is fixed except for slot two. The second runs with
positive orientation for `true` and negative orientation for `false`. -/
def script (second : ℝ) (σ : Bool) : List Move :=
  let s : ℝ := if σ then 1 else -1
  [⟨1, 2/48⟩, ⟨1/2, second⟩, ⟨1/2, 1/48⟩,
   ⟨1/2, 2*s/48⟩, ⟨1/2, -3*s/48⟩, ⟨1/2, s/48⟩]

def actual (σ : Bool) : List Move := script (-3/48) σ

/-- Keep the clock and all five other interventions. -/
def omitSecond (σ : Bool) : List Move := script 0 σ

theorem script_clocks (second : ℝ) (σ : Bool) :
    (script second σ).map Move.q = [1, 1/2, 1/2, 1/2, 1/2, 1/2] := rfl

theorem script_valid (second : ℝ) (σ : Bool) : Valid (script second σ) := by
  unfold Valid
  norm_num [script]

theorem actual_valid (σ : Bool) : Valid (actual σ) := script_valid _ _

theorem omit_valid (σ : Bool) : Valid (omitSecond σ) := script_valid _ _

theorem actual_net (σ : Bool) : ((actual σ).map Move.d).sum = 0 := by
  cases σ <;> norm_num [actual, script]

theorem omit_net (σ : Bool) : ((omitSecond σ).map Move.d).sum = 1/16 := by
  cases σ <;> norm_num [omitSecond, script]

theorem actual_price (σ : Bool) :
    3 * ((actual σ).map fun c => |c.d|).sum = 3/4 := by
  cases σ <;> norm_num [actual, script]

theorem omit_price (σ : Bool) :
    3 * ((omitSecond σ).map fun c => |c.d|).sum = 9/16 := by
  cases σ <;> norm_num [omitSecond, script]

/-- In amplitude units of 1/48, the post-kick values are 2, −2, 0,
then the same triple up to sign. The trace includes the cumulative
discounted price as well as the action and both absolute amplitudes. -/
theorem trace_eq : trace rest (actual true) = trace rest (actual false) := by
  norm_num [actual, script, trace, step, rest]

theorem actual_cost_eq :
    (run rest (actual true)).cost = (run rest (actual false)).cost := by
  norm_num [actual, script, run, step, rest]

theorem actual_x (σ : Bool) : (run rest (actual σ)).x = 0 := by
  cases σ <;> norm_num [actual, script, run, step, rest]

theorem actual_action (σ : Bool) : (run rest (actual σ)).action = 1/384 := by
  cases σ <;> norm_num [actual, script, run, step, rest]

theorem actual_loss (σ : Bool) : loss (run rest (actual σ)) = 1/384 := by
  rw [loss, actual_x, actual_action]
  norm_num

/-- The two replays also agree on their final field. Their loss difference
comes entirely from the accumulated action. -/
theorem omit_x (σ : Bool) : (run rest (omitSecond σ)).x = 1/256 := by
  cases σ <;> norm_num [omitSecond, script, run, step, rest]

/-- The marked kick immediately raises loss in both histories. -/
theorem second_increment (σ : Bool) :
    loss (run rest ((actual σ).take 2)) - loss (run rest ((actual σ).take 1)) =
      1/1536 := by
  norm_num [actual, script, loss, run, step, rest]

/-- At the first return the two losses agree, even though withholding
the kick left a nonzero amplitude. The second loop can still reveal it. -/
theorem first_return (σ : Bool) :
    (run rest ((actual σ).take 3)).x = 0 ∧
    (run rest ((omitSecond σ).take 3)).x = 1/32 ∧
    loss (run rest ((omitSecond σ).take 2)) - loss (run rest ((actual σ).take 2)) =
      -1/1536 ∧
    loss (run rest ((omitSecond σ).take 3)) = loss (run rest ((actual σ).take 3)) := by
  norm_num [actual, omitSecond, script, loss, run, step, rest]

/-- Only the contribution from the final three kicks changes sign. -/
theorem after_second (σ : Bool) :
    future ((actual σ).drop 2) = (8 + 3 * (if σ then 1 else -1 : ℝ)) / 768 := by
  cases σ <;> norm_num [actual, script, future]

/-- Apply the general deletion law at the second clock. The first term of
the future response cancels the entire immediate effect. -/
theorem omission_contrast (σ : Bool) :
    loss (run rest (actual σ)) - loss (run rest (omitSecond σ)) =
      -(if σ then 1 else -1 : ℝ) / 4096 := by
  calc
    _ = 1/1536 + (-3/48) * future ((actual σ).drop 2) := by
      rw [← second_increment σ]
      simpa only [actual, omitSecond, script, List.take, List.drop, run_cons, run_nil] using
        omission (step rest ⟨1, 2/48⟩) ⟨1/2, -3/48⟩ ((actual σ).drop 2)
    _ = _ := by rw [after_second]; ring

theorem omit_loss_true : loss (run rest (omitSecond true)) = 1/384 + 1/4096 := by
  rw [← sub_sub_cancel (loss (run rest (actual true))) (loss (run rest (omitSecond true))),
    omission_contrast, actual_loss]
  norm_num

theorem omit_loss_false : loss (run rest (omitSecond false)) = 1/384 - 1/4096 := by
  rw [← sub_sub_cancel (loss (run rest (actual false))) (loss (run rest (omitSecond false))),
    omission_contrast, actual_loss]
  norm_num

end
end APulso.DoubleLoop
