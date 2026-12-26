import APulso.EraseJet

/-! The infinite descent as a series of corrections. Every correction
has the support of the original seed and the derivative bounds shrink
geometrically. No row at a finite cutoff is prescribed as a boundary. -/

namespace APulso.Erase
open Set Real Finset
noncomputable section

def total (f : ℕ → Jet) : Jet := fun n t => ∑' i, f i n t

structure Series (s : ℝ) (f : ℕ → Jet) (b : ℕ → ℕ → ℝ) : Prop where
  pulse : ∀ i, Pulse (f i) s
  sum : ∀ n, Summable (b n)
  cap : ∀ i n t, |f i n t| ≤ b n i

variable {s B : ℝ} {f : ℕ → Jet} {b : ℕ → ℕ → ℝ}

theorem Series.at_time (h : Series s f b) (n : ℕ) (t : ℝ) :
    Summable fun i => f i n t :=
  .of_norm_bounded (h.sum n) (fun i => h.cap i n t)

theorem Series.bound (h : Series s f b) (n : ℕ) (t : ℝ) :
    |total f n t| ≤ ∑' i, b n i := by
  have sm : Summable (fun i => ‖f i n t‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => h.cap i n t) (h.sum _)
  exact (norm_tsum_le_tsum_norm sm).trans (sm.tsum_le_tsum (fun i => h.cap i n t) (h.sum _))

theorem Series.valid (h : Series s f b) : Pulse (total f) s := by
  constructor
  · intro n t
    exact hasDerivAt_tsum (h.sum (n+1)) (g := fun i => f i n) (g' := fun i => f i (n+1))
      (fun i y => (h.pulse i).der _ y) (fun i y => h.cap i _ y) (h.at_time n t) t
  · intro n t ht
    unfold total
    simp only [(h.pulse _).off _ _ ht,tsum_zero]

structure Controlled (s B : ℝ) (u : Stack) : Prop where
  pulse : ∀ m, Pulse (u m) s
  cap : ∀ m n t, |u m n t| ≤ B * W m n

def delta (m n k : ℕ) := W (m+k) n - W (m+k+1) n
def step (u : Stack) : Stack := fun m => total (fun k => link u (m+k))

private theorem telescope (m n N : ℕ) : ∑ i ∈ range N, delta m n i ≤ W m n := by
  have eq := sum_range_sub' (fun i => W (m+i) n) N
  simp only [← Nat.add_assoc, Nat.add_zero] at eq
  exact eq.le.trans (sub_le_self _ (W_pos _ _).le)

variable {u : Stack}

theorem Controlled.links (h : Controlled s B u) (hs : 0 ≤ s) (pB : 0 ≤ B) (m : ℕ) :
    Series s (fun k => link u (m+k)) (fun n k => B/2 * delta m n k) := by
  refine ⟨fun k => link_pulse h.pulse _,fun n => ?_,fun i => link_bound h.pulse hs pB h.cap _⟩
  exact (summable_of_sum_range_le (fun i => sub_nonneg.mpr (W_mono (m+i) n))
    (telescope m n)).mul_left _

theorem Controlled.step (h : Controlled s B u) (hs : 0 ≤ s) (pB : 0 ≤ B) :
    Controlled s (B/2) (Erase.step u) := by
  refine ⟨fun m => (h.links hs pB m).valid,fun m n t => ?_⟩
  apply ((h.links hs pB m).bound n t).trans
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left
    (Real.tsum_le_of_sum_range_le (fun i => sub_nonneg.mpr (W_mono (m+i) n))
      (telescope m n)) (by positivity)

theorem Controlled.split (h : Controlled s B u) (hs : 0 ≤ s) (pB : 0 ≤ B) (m n : ℕ) (t : ℝ) :
    Erase.step u m n t = link u m n t + Erase.step u (m+1) n t := by
  have eq := ((h.links hs pB m).at_time n t).tsum_eq_zero_add
  refine eq.trans (congrArg (link u m n t + ·) (tsum_congr (fun k => ?_)))
  rw [show m+(k+1) = m+1+k by omega]

/-- The input to the descent is one fixed smooth function. -/
structure Seed (x : Jet) (s : ℝ) extends Pulse x s where
  start : 0 ≤ s
  cap : ∀ n t, |x n t| ≤ scale n

def iterate (x : Jet) : ℕ → Stack
  | 0 => fun _ => x
  | k+1 => step (iterate x k)

def solution (x : Jet) : Stack := fun m => total (fun k => iterate x k m)

variable {x : Jet}

theorem Seed.control (h : Seed x s) (k : ℕ) :
    Controlled s ((1/2)^k) (iterate x k) := by
  induction k with
  | zero =>
    refine ⟨fun _ => h.toPulse,fun m n t => ?_⟩
    rw [pow_zero,one_mul]
    exact (h.cap n t).trans (scale_le _ _)
  | succ k ih =>
    rw [pow_succ,← div_eq_mul_one_div,iterate]
    exact ih.step h.start (by positivity)

theorem Seed.series (h : Seed x s) (m : ℕ) :
    Series s (fun i => iterate x i m) (fun n i => (1/2)^i * W m n) :=
  ⟨fun i => (h.control i).pulse m,fun _ => summable_geometric_two.mul_right _,
    fun i => (h.control i).cap m⟩

theorem Seed.solved (h : Seed x s) : Controlled s 2 (solution x) := by
  refine ⟨fun m => (h.series m).valid,fun m n t => ?_⟩
  apply ((h.series m).bound n t).trans
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- The row relation is local, even though the solution uses the full tail. -/
theorem Seed.recursion (h : Seed x s) (m : ℕ) (t : ℝ) :
    solution x m 0 t = solution x (m+1) 0 t +
      alpha m * solution x (m+1) 1 t +
      kappa m * (exp (-2*t) * solution x (m+2) 0 t) := by
  have split (i : ℕ) : iterate x (i+1) m 0 t = iterate x (i+1) (m+1) 0 t +
      alpha m * iterate x i (m+1) 1 t +
      kappa m * (exp (-2*t) * iterate x i (m+2) 0 t) := by
    rw [iterate, (h.control i).split h.start (by positivity)]
    simp only [link,damp]
    ring
  have sm := (h.series (m+1)).at_time 0 t
  have sm' := (summable_nat_add_iff 1).mpr sm
  have a := ((h.series (m+1)).at_time 1 t).mul_left (alpha m)
  have c := (((h.series (m+2)).at_time 0 t).mul_left (exp (-2*t))).mul_left (kappa m)
  unfold solution total
  rw [((h.series m).at_time 0 t).tsum_eq_zero_add,sm.tsum_eq_zero_add,tsum_congr split,
    (sm'.add a).tsum_add c,sm'.tsum_add a,tsum_mul_left,tsum_mul_left,tsum_mul_left]
  simp only [iterate]
  ring

end
end APulso.Erase
