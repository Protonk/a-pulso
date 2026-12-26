import APulso.Accuracy
import APulso.Archive

/-! A public coordinate for one late intervention on a shear.
Run the heat recursion in both directions with the magnitudes of the
kicks. The total decay in those two recursions controls every change
of the signed sensitivity, with no charge for the number of marks. -/

namespace APulso.Shear
open APulso.Replay
noncomputable section

/-- Undiscounted mass of the scheduled kicks. -/
def rawMass (cs : List Move) : ℝ := (cs.map (fun c => |c.d|)).sum

/-- The two entries needed from each public trace row. -/
def unsigned (c : Move) : Move := ⟨c.q, |c.d|⟩

theorem unsigned_trace (s : Frame) (cs : List Move) :
    (trace s cs).map (fun r => Move.mk r.1 r.2.1) = cs.map unsigned := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => simp only [trace, List.map_cons, ih, unsigned]

private theorem forward_bound (s t : Frame) (hx : |s.x| ≤ t.x) {cs : List Move}
    (v : Valid cs) :
    |(run s cs).x| ≤ (run t (cs.map unsigned)).x ∧
      (run t (cs.map unsigned)).x ≤ t.x + rawMass cs := by
  induction cs generalizing s t with
  | nil => simpa [rawMass] using hx
  | cons c cs ih =>
    obtain ⟨⟨pos,le⟩,tail⟩ := (valid_cons c cs).mp v
    have b : |(step s c).x| ≤ (step t (unsigned c)).x := by
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_pos pos]
      exact add_le_add (mul_le_mul_of_nonneg_left hx pos.le) le_rfl
    obtain ⟨lo,hi⟩ := ih _ _ b tail
    refine ⟨lo, hi.trans ?_⟩
    have fade := mul_le_of_le_one_left ((abs_nonneg _).trans hx) le
    simp only [step, unsigned, rawMass, List.map_cons, List.sum_cons]
    linarith only [fade]

private theorem backward_bound {cs : List Move} (v : Valid cs) :
    |future cs| ≤ future (cs.map unsigned) ∧ future (cs.map unsigned) ≤ rawMass cs := by
  induction cs with
  | nil => simp [rawMass, future]
  | cons c cs ih =>
    obtain ⟨⟨pos,le⟩,tail⟩ := (valid_cons c cs).mp v
    obtain ⟨lo,hi⟩ := ih tail
    simp only [future, List.map_cons, unsigned, rawMass, List.sum_cons, abs_mul,
      abs_of_pos pos]
    constructor
    · exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl lo)) pos.le
    · have nn := add_nonneg (abs_nonneg c.d) ((abs_nonneg _).trans lo)
      exact (mul_le_of_le_one_left nn le).trans (add_le_add le_rfl hi)

/-- A cut after `i` moves. The empty prefix and full schedule are allowed. -/
def atCut (s : Frame) (cs : List Move) (i : ℕ) : ℝ :=
  sensitivity (run s (cs.take i)) (cs.drop i)

/-- Let `p` be the forward amplitude from the absolute opening amplitude
and absolute kicks, and `g` the backward sum of absolute kicks. The
coordinate is the forward mass lost to decay plus the prefix mass and
`g`. Moving the cut right accumulates the decay on both sides. -/
def coordinate (s : Frame) (cs : List Move) (i : ℕ) : ℝ :=
  |s.x| + 2 * rawMass (cs.take i) -
    (run ⟨|s.x|, 0, 0⟩ ((cs.take i).map unsigned)).x + future ((cs.drop i).map unsigned)

theorem coordinate_visible (s : Frame) {cs ds : List Move}
    (same : cs.map unsigned = ds.map unsigned) : coordinate s cs = coordinate s ds := by
  have mass (p : List Move) : rawMass p = ((p.map unsigned).map Move.d).sum := by
    rw [List.map_map]
    rfl
  funext i
  simp only [coordinate, mass, List.map_take, List.map_drop, same]

private theorem valid_parts {cs : List Move} (v : Valid cs) (i : ℕ) :
    Valid (cs.take i) ∧ Valid (cs.drop i) := by
  rw [← valid_append, List.take_append_drop]
  exact v

theorem cut_bounds (s : Frame) {cs : List Move} (v : Valid cs) (i : ℕ) :
    |atCut s cs i| ≤ |s.x| + rawMass cs ∧
    0 ≤ coordinate s cs i ∧ coordinate s cs i ≤ |s.x| + 2 * rawMass cs := by
  obtain ⟨vp,vt⟩ := valid_parts v i
  obtain ⟨px,pm⟩ := forward_bound s ⟨|s.x|, 0, 0⟩ le_rfl vp
  obtain ⟨gx,gm⟩ := backward_bound vt
  have mass : rawMass (cs.take i) + rawMass (cs.drop i) = rawMass cs := by
    unfold rawMass
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have pn := (abs_nonneg _).trans px
  have gn := (abs_nonneg _).trans gx
  have prior : 0 ≤ rawMass (cs.take i) := by
    apply List.sum_nonneg
    intro x h
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
    exact abs_nonneg _
  dsimp only [atCut, sensitivity, coordinate] at pm ⊢
  refine ⟨(abs_add_le _ _).trans ?_, ?_, ?_⟩
  · linarith only [px, pm, gx, gm, mass]
  · linarith only [pm, gn, prior]
  · linarith only [pn, gn, gm, mass]

-- At the next move (q,d) the sensitivity changes by (1-q)(d+B-x).
-- The coordinate rises by (1-q)(|d|+g+p), where p and g bound |x| and |B|.
private theorem one_step (s t : Frame) (hx : |s.x| ≤ t.x) (c : Move)
    (hq : c.q ≤ 1) {cs : List Move} (v : Valid cs) (x : ℝ) :
    |sensitivity (step s c) cs - sensitivity s (c :: cs)| ≤
      (x + 2 * |c.d| - (step t (unsigned c)).x + future (cs.map unsigned)) -
      (x - t.x + future ((c :: cs).map unsigned)) := by
  have pos := sub_nonneg.mpr hq
  calc
    _ = (1 - c.q) * |c.d + future cs - s.x| := by
      rw [← abs_of_nonneg pos, ← abs_mul]
      congr 1
      dsimp only [sensitivity, step, future]
      ring
    _ ≤ (1 - c.q) * (|c.d| + future (cs.map unsigned) + t.x) := by
      apply mul_le_mul_of_nonneg_left _ pos
      exact (abs_sub _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl (backward_bound v).1)) hx)
    _ = _ := by
      simp only [List.map_cons, future, unsigned, step]
      ring

theorem coordinate_step (s : Frame) {cs : List Move} (v : Valid cs) (i : ℕ) :
    |atCut s cs (i+1) - atCut s cs i| ≤ coordinate s cs (i+1) - coordinate s cs i := by
  by_cases hi : i < cs.length
  · have hx := (forward_bound s ⟨|s.x|, 0, 0⟩ le_rfl (valid_parts v i).1).1
    have b := one_step _ _ hx cs[i] (v _ (List.getElem_mem hi)).2
      (valid_parts v (i+1)).2 (|s.x| + 2 * rawMass (cs.take i))
    simp only [atCut, coordinate, List.take_succ_eq_append_getElem hi,
      List.drop_eq_getElem_cons hi, rawMass, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      run_append, run_cons, run_nil] at b ⊢
    linarith only [b]
  · have le := not_lt.mp hi
    have next := le.trans (Nat.le_succ i)
    simp only [atCut, coordinate, List.take_of_length_le le, List.take_of_length_le next,
      List.drop_eq_nil_of_le le, List.drop_eq_nil_of_le next, sub_self, abs_zero, le_refl]

/-- No limit on elapsed heat time or on the number of intervening kicks. -/
theorem coordinate_bound (s : Frame) {cs : List Move} (v : Valid cs) (i j : ℕ) :
    |atCut s cs i - atCut s cs j| ≤ |coordinate s cs i - coordinate s cs j| := by
  suffices ordered : ∀ k l : ℕ, k ≤ l →
      |atCut s cs l - atCut s cs k| ≤ coordinate s cs l - coordinate s cs k by
    rcases le_total j i with h | h
    · exact (ordered j i h).trans (le_abs_self _)
    · rw [abs_sub_comm, abs_sub_comm (coordinate s cs i)]
      exact (ordered i j h).trans (le_abs_self _)
  intro k l h
  induction l, h using Nat.le_induction with
  | base => simp
  | succ l _ ih =>
    apply (abs_sub_le _ (atCut s cs l) _).trans
    linarith only [coordinate_step s v l, ih]

private theorem opening (s t : Frame) (cs : List Move) :
    (run s cs).x - (run t cs).x = (cs.map Move.q).prod * (s.x - t.x) := by
  induction cs generalizing s t with
  | nil => simp
  | cons c cs ih =>
    rw [run_cons, run_cons, ih, List.map_cons, List.prod_cons]
    dsimp only [step]
    ring

/-- Mark `i` is the cut after `i+1` moves. For an out-of-range index
`insertAfter` puts the additional kick at the end. -/
def change (s : Frame) (cs : List Move) (z : ℝ) (i : ℕ) : ℝ :=
  loss (run s (insertAfter cs i z)) - loss (run s cs)

/-- The opening amplitude contributes a known term at every cut.
Only the first summand below needs to be encoded. -/
theorem change_eq (s : Frame) (cs : List Move) (z : ℝ) (i : ℕ) :
    change s cs z i = z * atCut rest cs (i+1) +
      (z * ((cs.take (i+1)).map Move.q).prod * s.x + z^2/2) := by
  have unchanged : run s cs = run (run s (cs.take (i+1))) (cs.drop (i+1)) := by
    rw [← run_append, List.take_append_drop]
  rw [change, unchanged, insertAfter, run_append, run_cons]
  change loss (run (insert (run s (cs.take (i+1))) z) (cs.drop (i+1))) - _ = _
  rw [Replay.replay]
  have hx := opening s rest (cs.take (i+1))
  rw [show rest.x = 0 from rfl, sub_zero, sub_eq_iff_eq_add] at hx
  rw [atCut, sensitivity, sensitivity, hx]
  ring

/-- Binary width at raw mass ceiling `D`. The same width works at every
frequency and for every opening amplitude, heat timetable and list length. -/
def width (D z ε : ℝ) : ℕ := coordinateBits (2 * D) |z| (|z| * D) ε

/-- The number of public bins and the number of possible scalar codes
per bin coincide. -/
theorem width_eq (D z ε : ℝ) :
    width D z ε = let n := ⌊2 * |z| * D / ε⌋₊ + 1
                  Nat.clog 2 n * n := by
  simp only [width, coordinateBits, binBits, abs_abs, mul_left_comm |z| 2 D, mul_assoc]

variable {H R : Type*} {D ε : ℝ}

/-- A single message covers all late choices of the mark. The public
record need only determine the ordered gap factors and kick sizes. -/
theorem change_accuracy (s : Frame) (cs : H → List Move) (r : H → R)
    (valid : ∀ h, Valid (cs h)) (budget : ∀ h, rawMass (cs h) ≤ D)
    (visible : ∀ h g, r h = r g → (cs h).map unsigned = (cs g).map unsigned)
    (z : ℝ) (he : 0 < ε) :
    ApproxWithBits r (fun h => change s (cs h) z) ε (width D z ε) := by
  let profile (h : H) (i : ℕ) := z * atCut rest (cs h) (i+1)
  have scheme : ApproxWithBits r profile ε (width D z ε) := by
    apply approxWithBits_of_coordinate (fun h i => coordinate rest (cs h) (i+1)) _ he
    · intro h i
      unfold profile
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa [rest] using (cut_bounds rest (valid h) (i+1)).1.trans
        (add_le_add le_rfl (budget h))
    · intro h i
      obtain ⟨lo, hi⟩ := (cut_bounds rest (valid h) (i+1)).2
      refine ⟨lo, hi.trans ?_⟩
      rw [show rest.x = 0 from rfl, abs_zero, zero_add]
      exact mul_le_mul_of_nonneg_left (budget h) (by norm_num)
    · intro h i j
      unfold profile
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (coordinate_bound rest (valid h) _ _) (abs_nonneg _)
    · intro h g same
      rw [coordinate_visible rest (visible h g same)]
  obtain ⟨recover, ok⟩ := (decoder_iff r (fun h => (cs h).map unsigned)).mpr
    (fun ⦃h g⦄ => visible h g)
  have shifted := scheme.add_public (fun a i =>
    z * (((recover a).take (i+1)).map Move.q).prod * s.x + z^2/2)
  change ApproxWithBits r (fun h i => change s (cs h) z i) ε _
  simpa only [change_eq, profile, ok, ← List.map_take, List.map_map,
    Function.comp_def, unsigned] using shifted

open Toromi.Lifetime Toromi.GlobalControl
variable {N : ℕ} (h : 0 < N)

/-- The standard archive from rest already contains all necessary data. -/
theorem terminalLoss_accuracy (cs : H → List Move) (v : ∀ k, Valid (cs k))
    (budget : ∀ k, (execute h (cs k) (v k)).kickMass ≤ D) (z : ℝ) (he : 0 < ε) :
    ApproxWithBits (fun k => record h (cs k) (v k))
      (fun k i => terminalLoss h _ (insertAfter_valid (v k) i z) - terminalLoss h _ (v k))
      ε (width D z ε) := by
  simp only [terminalLoss_eq]
  apply change_accuracy rest cs _ v _ _ z he
  · simpa only [execute_kickMass, rawMass] using budget
  · intro k l same
    have ht : trace rest (cs k) = trace rest (cs l) := congrArg Prod.fst same
    rw [← unsigned_trace rest, ← unsigned_trace rest (cs l), ht]

/-- Starting at any given shear, retain only the physical gap and the
inverse-frequency size of each kick. -/
def gapSizes (cs : List Move) : List (ℝ × ℝ) :=
  cs.map (fun c => (duration N c, minusOne (wave h c.d).val))

theorem read_gapSizes {cs : List Move} (v : Valid cs) :
    (gapSizes h cs).map (fun r => Move.mk (Real.exp (-(N : ℝ)^2 * r.1)) r.2) =
      cs.map unsigned := by
  rw [gapSizes, List.map_map]
  apply List.map_congr_left
  intro c hc
  simp only [Function.comp_apply, wave_size, duration_factor h c (v c hc).1, unsigned]

/-- The same construction as `execute` with a prescribed initial amplitude. -/
def executeFrom (x : ℝ) (cs : List Move) (v : Valid cs) :
    History (wave h x) (wave h (run ⟨x,0,0⟩ cs).x) :=
  (realize h ⟨x,0,0⟩ History.start rfl (mul_zero 3) cs v).history

theorem executeFrom_events (x : ℝ) (cs : List Move) (v : Valid cs) :
    (executeFrom h x cs v).events = cs.flatMap (eventsOf h) :=
  (realize h ⟨x,0,0⟩ History.start rfl (mul_zero 3) cs v).order.trans (List.nil_append _)

def lossFrom (x : ℝ) (cs : List Move) (v : Valid cs) : ℝ :=
  -Real.log ((executeFrom h x cs v).weight * observable (wave h (run ⟨x,0,0⟩ cs).x))

theorem lossFrom_zero (cs : List Move) (v : Valid cs) :
    lossFrom h 0 cs v = terminalLoss h cs v := rfl

theorem lossFrom_eq (x : ℝ) (cs : List Move) (v : Valid cs) :
    lossFrom h x cs v = loss (run ⟨x,0,0⟩ cs) := by
  have a : (executeFrom h x cs v).action = (run ⟨x,0,0⟩ cs).action :=
    (realize h ⟨x,0,0⟩ History.start rfl (mul_zero 3) cs v).action
  rw [lossFrom, History.weight, a, wave_observable, ← Real.exp_add, Real.log_exp, loss]
  ring

theorem executeFrom_mass (x : ℝ) (cs : List Move) (v : Valid cs) :
    (executeFrom h x cs v).kickMass = rawMass cs :=
  (realize h ⟨x,0,0⟩ History.start rfl (mul_zero 3) cs v).kickMass.trans (zero_add _)

/-- One fixed initial shear and one fixed extra kick. In particular this
applies to the strict budget with margin `m > 0`. The width depends on
the kick only through its inverse-frequency size. The receiver needs
only physical gaps and kick sizes, even with simultaneous kicks. -/
theorem lossFrom_accuracy (x z : ℝ) (cs : H → List Move) (v : ∀ k, Valid (cs k))
    {m : ℝ} (budget : ∀ k,
      3 * ((executeFrom h x (cs k) (v k)).kickMass + minusOne (wave h z).val) ≤
        observable (wave h x) - m)
    (he : 0 < ε) :
    ApproxWithBits (fun k => gapSizes h (cs k))
      (fun k i => lossFrom h x _ (insertAfter_valid (v k) i z) - lossFrom h x _ (v k))
      ε (width ((Real.exp (-x^2/2) - m)/3 - |z|) z ε) := by
  simp only [lossFrom_eq]
  apply change_accuracy ⟨x,0,0⟩ cs _ v _ _ z he
  · intro k
    have paid := budget k
    rw [executeFrom_mass, wave_size, wave_observable] at paid
    linarith only [paid]
  · intro k l same
    rw [← read_gapSizes h (v k), ← read_gapSizes h (v l), same]

end
end APulso.Shear
