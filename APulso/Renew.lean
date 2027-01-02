import APulso.WatchEnvelope

/-! One fresh report per candidate at a fixed watch setting.
The same maximum pays for the present decision and for the next seal.
The spatial estimates enter as hypotheses, including the action cost
to the first crossing. No rule here asks to refine an earlier answer. -/

namespace APulso.WatchEnvelope.Renew
open Real
noncomputable section

/-- Radius of the fixed mesh in the minus-one Wiener norm. -/
def radius : ℝ := 1 / 262144

/-- The public threshold determines the precision of this entire round. -/
def error (l : ℝ) : ℝ := threshold l * radius ^ 2

def Accept (l m : ℝ) : Prop := threshold l + error l < m

/-- Lower endpoint of the winning report. Seal its threshold. -/
def lower (l m : ℝ) : ℝ := m - error l

/-- The candidate's normalized low mass is known before measuring. -/
def Labelled (v : ℝ) : Prop := v ≤ 45 / 128

/-- At this cut the discount is p. The reader receives `threshold l`.
The proof keeps track of remaining action to the first crossing.
On a finite chain without a crossing one can place the budget beyond
the last cut by more than the required crossing cost. -/
structure Seal (p l room : ℝ) : Prop where
  opening : Opening p l
  reserve : 1 / 16 < room

/-- A step from the preceding cut. The winner maximizes the reports.
Its true reply may be smaller than the true maximum. All three masses
are in units of αN. -/
structure Reading where
  cost : ℝ
  best : ℝ
  report : ℝ
  winner : ℝ
  candidate : ℝ
  low : ℝ
  tail : ℝ

def Reading.discount (x : Reading) (p : ℝ) := p * exp (-x.cost)

/-- Numerical inputs. The cap is unconditional. Only after excluding a
crossing may the reader use coverage. The inverse heat estimate uses
the action I of the winning kick's unforced coast. -/
structure Test (p l room : ℝ) (x : Reading) : Prop where
  cost_nonneg : 0 ≤ x.cost
  cap : x.best ≤ x.discount p
  max_error : |x.report - x.best| ≤ error l
  winner_error : |x.report - x.winner| ≤ error l
  cover : x.cost < room → (1 - 2 * radius ^ 2) * x.discount p ≤ x.best
  heat : 0 < x.winner → ∃ I : ℝ, 0 ≤ I ∧ x.winner ≤ x.discount p * exp (-I) ∧
    |x.low - x.candidate| ≤ 3 * 64 * (√I + I)
  tail_nonneg : 0 ≤ x.tail

variable {p l room : ℝ} {x : Reading}

private theorem threshold_gt (old : Seal p l room) : (16/17)*p < threshold l := by
  unfold threshold
  linarith only [old.opening.pos, old.opening.lower]

private theorem clears (t : Test p l room x) (yes : Accept l x.report) :
    threshold l < x.discount p := by
  unfold Accept at yes
  linarith only [yes, (abs_le.mp t.max_error).2, t.cap]

/-- Acceptance excludes the first crossing, even without coverage at
the new cut. -/
theorem safe (old : Seal p l room) (t : Test p l room x) (yes : Accept l x.report) :
    x.cost < 1/16 := by
  by_contra! h
  have cost : 17/16 ≤ exp x.cost := by
    linarith only [h, add_one_le_exp x.cost]
  have cheap : exp (-x.cost) ≤ 16/17 := by
    rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos x.cost)]
    linarith only [cost]
  have paid := clears t yes
  unfold Reading.discount at paid
  linarith only [paid, threshold_gt old, mul_le_mul_of_nonneg_left cheap old.opening.pos.le]

/-- In the guaranteed part of the interval all permitted reports pass. -/
theorem accepts (old : Seal p l room) (t : Test p l room x) (small : x.cost ≤ 1/32) :
    Accept l x.report := by
  have before : x.cost < room := by linarith only [old.reserve, small]
  have cheap : 31/32 ≤ exp (-x.cost) := by
    linarith only [small, add_one_le_exp (-x.cost)]
  have lo := mul_le_mul_of_nonneg_left cheap old.opening.pos.le
  have near := t.cover before
  have err := (abs_le.mp t.max_error).1
  unfold Accept error threshold at *
  unfold Reading.discount at near
  unfold radius at *
  linarith only [old.opening.pos, old.opening.upper, lo, near, err]

/-- The estimate uses the error once at the maximum and once at the
selected report. It holds for every way of breaking a tie. -/
theorem lower_bound (old : Seal p l room) (t : Test p l room x) (yes : Accept l x.report) :
    (1 - 4 * radius ^ 2) * x.discount p ≤ lower l x.report ∧
      lower l x.report ≤ x.winner ∧ lower l x.report ≤ x.discount p := by
  have near := t.cover ((safe old t yes).trans old.reserve)
  have q := clears t yes
  obtain ⟨lo, hi⟩ := abs_le.mp t.max_error
  have win := (abs_le.mp t.winner_error).2
  unfold lower
  refine ⟨?_, by linarith only [win], by linarith only [hi, t.cap]⟩
  unfold error radius at *
  linarith only [q, lo, near]

/-- No further access to the old or new table is needed for this bound. -/
theorem successor (old : Seal p l room) (t : Test p l room x) (yes : Accept l x.report) :
    Opening (x.discount p) (lower l x.report) := by
  obtain ⟨lo, _, hi⟩ := lower_bound old t yes
  have pos : 0 < x.discount p := mul_pos old.opening.pos (exp_pos _)
  refine ⟨pos, ?_, hi⟩
  unfold radius at lo
  linarith only [pos, lo]

/-- For two maxima on the same nonempty menu, one error bound suffices
even if different candidates attain them. Use the menu subtype as ι. -/
theorem max_error {ι : Type*} {v y : ι → ℝ} {j k : ι} {ε : ℝ}
    (best : ∀ i, v i ≤ v j) (winner : ∀ i, y i ≤ y k) (err : ∀ i, |y i - v i| ≤ ε) :
    |y k - v j| ≤ ε := by
  rw [abs_le]
  exact ⟨by linarith only [winner j, (abs_le.mp (err j)).1],
    by linarith only [best k, (abs_le.mp (err k)).2]⟩

/-- The price of the winner bounds the action of its short coast. -/
theorem coast_bound {I : ℝ} (good : 1 - 4 * radius ^ 2 ≤ exp (-I)) :
    I < 8 * radius ^ 2 := by
  rw [exp_neg, inv_eq_one_div, le_div_iff₀ (exp_pos _)] at good
  have pos : 0 ≤ 1 - 4 * radius ^ 2 := by norm_num [radius]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp I) pos
  unfold radius at good h ⊢
  linarith only [good, h]

/-- Inverse heat applied to the selected kick controls the low mass
of the new state, independently of the preceding preparation. -/
theorem low_error (old : Seal p l room) (t : Test p l room x) (yes : Accept l x.report) :
    |x.low - x.candidate| < 1/256 := by
  have pos : 0 < x.discount p := mul_pos old.opening.pos (exp_pos _)
  obtain ⟨lo, win, _⟩ := lower_bound old t yes
  have w := lo.trans win
  have wp : 0 < x.winner :=
    lt_of_lt_of_le (mul_pos (by norm_num [radius]) pos) w
  obtain ⟨I, _, hi, diff⟩ := t.heat wp
  rw [mul_comm (1 - 4 * radius ^ 2)] at w
  have small := coast_bound (le_of_mul_le_mul_left (w.trans hi) pos)
  have sq : √I ≤ 3 * radius := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num [radius], ?_⟩
    exact small.le.trans (by norm_num [radius])
  unfold radius at small sq
  linarith only [small, sq, diff]

/-- A small enough current state guarantees the label for every winner. -/
theorem labelled (old : Seal p l room) (t : Test p l room x) (yes : Accept l x.report)
    (small : x.low + x.tail ≤ 11/32) : Labelled x.candidate := by
  unfold Labelled
  linarith only [t.tail_nonneg, small, (abs_lt.mp (low_error old t yes)).1]

/-- Sharper crossing price from the launch-based tail bound. -/
theorem crossing : (1:ℝ)/8 < (32/9) * log (384/370) := by
  have h := log_le_sub_one_of_pos (show 0 < ((384:ℝ)/370)⁻¹ by norm_num)
  rw [log_inv] at h
  norm_num at h
  linarith

/-- These two inputs are supplied by the spatial estimates at fixed N.
Both require the earlier guarantee to reach the current cut. -/
structure Spatial (room : ℝ) (x : Reading) : Prop where
  tail_bound : x.cost < room → x.tail < 5/1024
  crossing_cost : x.cost < room → x.low + x.tail < 370/1024 →
    (32/9) * log (384/370) ≤ room - x.cost

/-- The low error and the tail are separate costs. -/
theorem guarded_mass (old : Seal p l room) (t : Test p l room x) (yes : Accept l x.report)
    (s : Spatial room x) (guard : Labelled x.candidate) : x.low + x.tail < 369/1024 := by
  have before := (safe old t yes).trans old.reserve
  unfold Labelled at guard
  linarith only [guard, (abs_lt.mp (low_error old t yes)).2, s.tail_bound before]

/-- A passing label restores the larger reserve. -/
theorem renew (old : Seal p l room) (t : Test p l room x) (yes : Accept l x.report)
    (s : Spatial room x) (guard : Labelled x.candidate) :
    Seal (x.discount p) (lower l x.report) (room - x.cost) ∧ 1/8 < room - x.cost := by
  have before := (safe old t yes).trans old.reserve
  have mass := (guarded_mass old t yes s guard).trans (show (369:ℝ)/1024 < 370/1024 by norm_num)
  have price := crossing.trans_le (s.crossing_cost before mass)
  exact ⟨⟨successor old t yes, lt_trans (by norm_num) price⟩, price⟩

/-- The additional reserve pays for one accepted step without a label. -/
theorem blind (old : Seal p l room) (extra : 1/8 ≤ room) (t : Test p l room x)
    (yes : Accept l x.report) :
    Seal (x.discount p) (lower l x.report) (room - x.cost) := by
  exact ⟨successor old t yes, by linarith only [extra, safe old t yes]⟩

/-- Finite histories of successful handoffs on one setting. The bit
records whether the next handoff may omit its label check. Each step
subtracts actual action from the same first-crossing budget. -/
inductive Chain : ℕ → Bool → ℝ → ℝ → ℝ → Prop where
  | start {p l room : ℝ} (opening : Opening p l)
      (price : (32/9) * log (384/370) ≤ room) : Chain 0 true p l room
  | guarded {n : ℕ} {spare : Bool} {p l room : ℝ} {x : Reading}
      (prior : Chain n spare p l room) (t : Test p l room x) (yes : Accept l x.report)
      (s : Spatial room x) (guard : Labelled x.candidate) :
      Chain (n+1) true (x.discount p) (lower l x.report) (room - x.cost)
  | unguarded {n : ℕ} {p l room : ℝ} {x : Reading}
      (prior : Chain n true p l room) (t : Test p l room x) (yes : Accept l x.report) :
      Chain (n+1) false (x.discount p) (lower l x.report) (room - x.cost)

variable {n : ℕ} {spare : Bool}

/-- The same margins hold at every finite depth, including just after
a handoff that consumed the additional reserve. -/
theorem Chain.sealed (chain : Chain n spare p l room) :
    Seal p l room ∧ (spare = true → 1/8 < room) := by
  induction chain with
  | start opening price =>
    have rich := crossing.trans_le price
    exact ⟨⟨opening, lt_trans (by norm_num) rich⟩, fun _ => rich⟩
  | guarded _ t yes s guard ih =>
    obtain ⟨next, rich⟩ := renew ih.1 t yes s guard
    exact ⟨next, fun _ => rich⟩
  | unguarded _ t yes ih =>
    exact ⟨blind ih.1 (ih.2 rfl).le t yes, fun h => by cases h⟩

/-- Even if the next reader cannot renew, acceptance certifies that
this cut precedes the first crossing. -/
theorem Chain.before (chain : Chain n spare p l room) (t : Test p l room x)
    (yes : Accept l x.report) : x.cost < room :=
  (safe chain.sealed.1 t yes).trans chain.sealed.1.reserve

end
end APulso.WatchEnvelope.Renew
