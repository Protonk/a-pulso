import APulso.TerminalDigit

/-! Iterate the affine rule for digit two with a vector at each
place. The next head forces a signed lower bound which survives
every continuation inside the common ball. -/

namespace APulso.TerminalHead
open TerminalDigit Filter
open scoped Topology InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def weight (n : ℕ) : ℝ := (1/4 : ℝ)^n
def coeff (n : ℕ) : ℝ := (-1 : ℝ)^n * (weight n / 2)
def head (z : ℕ → E) (n : ℕ) := ∑ i ∈ Finset.range n, coeff i • z i
def value (z : ℕ → E) := ∑' i, coeff i • z i

theorem head_succ (z : ℕ → E) (n : ℕ) :
    head z (n+1) = head z n + coeff n • z n :=
  Finset.sum_range_succ _ _

theorem pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

theorem term {z : ℕ → E} (bound : ∀ n, ‖z n‖ ≤ 1) (i : ℕ) :
    ‖coeff i • z i‖ ≤ weight i / 2 := by
  rw [norm_smul,Real.norm_eq_abs,coeff,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
    one_mul,abs_of_pos (half_pos (pos _))]
  exact mul_le_of_le_one_right (half_pos (pos _)).le (bound i)

theorem finite {X : ℝ → E} {T : ℝ} {z : ℕ → E} (zero : ∀ i, Vanishes X T (z i))
    (n : ℕ) : Vanishes X T (head z n) := by
  induction n with
  | zero => simp [head,Vanishes]
  | succ n ih =>
    unfold Vanishes at *
    simp_rw [head_succ,inner_add_right,real_inner_smul_right]
    simpa only [mul_zero,add_zero] using ih.add ((zero n).const_mul (coeff n))

/-- The same signed slope acts on every tail at this depth. -/
def action (z : ℕ → E) (n : ℕ) (y : E) := head z n + ((-1/4 : ℝ)^n) • y

theorem append (z : ℕ → E) (n : ℕ) (y : E) :
    action z (n+1) y = action z n ((1/2 : ℝ) • z n - (1/4 : ℝ) • y) := by
  have eq : coeff n = (-1/4 : ℝ)^n * (1/2) := by
    rw [show (-1/4 : ℝ) = -1 * (1/4) by norm_num, mul_pow,coeff,weight]; ring
  rw [action,action,head_succ,eq,pow_succ,smul_sub,smul_smul,smul_smul,
    show (-1/4 : ℝ)^n * (-1/4) = -((-1/4 : ℝ)^n * (1/4)) by ring,neg_smul]
  abel

theorem past {x : E} {z : ℕ → E} {K : ℝ} {n : ℕ} (nn : 0 ≤ K)
    (old : ∀ i < n, |inner ℝ x (z i)| ≤ K) :
    |inner ℝ x (head z n)| ≤ K := by
  rw [head,inner_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.range n, (1/4 : ℝ)^i * (K/2) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [real_inner_smul_right,abs_mul,coeff,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
        one_mul,abs_of_pos (half_pos (pos _))]
      apply (mul_le_mul_of_nonneg_left (old i (Finset.mem_range.mp hi)) (half_pos (pos i)).le).trans_eq
      unfold weight
      ring
    _ ≤ ∑' i : ℕ, (1/4 : ℝ)^i * (K/2) :=
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
        (by norm_num)).mul_right _).sum_le_tsum _ fun _ _ => by positivity
    _ ≤ K := by
      rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      linarith

variable [CompleteSpace E] {z : ℕ → E}

theorem converges (bound : ∀ n, ‖z n‖ ≤ 1) :
    Summable (fun n => coeff n • z n) :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).div_const 2)
    (term bound)

theorem tends (bound : ∀ n, ‖z n‖ ≤ 1) :
    Tendsto (head z) atTop (𝓝 (value z)) :=
  (converges bound).hasSum.tendsto_sum_nat

theorem tail (bound : ∀ n, ‖z n‖ ≤ 1) (n : ℕ) :
    ‖value z - head z n‖ ≤ (2/3 : ℝ) * weight n := by
  rw [value,head,← (converges bound).sum_add_tsum_nat_add n,add_sub_cancel_left]
  let g (i : ℕ) := (1/4 : ℝ)^i
  have geo : Summable g := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h (i : ℕ) : ‖coeff (i+n) • z (i+n)‖ ≤ g i * (weight n / 2) := by
    apply (term bound _).trans_eq
    unfold g weight
    rw [pow_add,mul_div_assoc]
  have sm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h (geo.mul_right _)
  apply (norm_tsum_le_tsum_norm sm).trans
  apply (sm.tsum_le_tsum h (geo.mul_right _)).trans_eq
  unfold g
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

omit [CompleteSpace E] in
/-- No choice of the remaining tail in its ball can undo this
comparison. The error from all later places costs at most 1/6
against a contribution of at least 3/16, in units of weight n. -/
theorem robust {n : ℕ} {x y : E} {K : ℝ}
    (old : |inner ℝ x (head z n)| ≤ K)
    (now : (3/8 : ℝ) * ‖x‖ ≤ inner ℝ x (z n))
    (big : (n:ℝ)+K < weight n * ‖x‖ / 48)
    (later : ‖y - head z (n+1)‖ ≤ (2/3 : ℝ) * weight (n+1)) :
    (n:ℝ) < (-1 : ℝ)^n * inner ℝ x y := by
  let d := (-1 : ℝ)^n
  have sign (a : ℝ) : -(d * a) ≤ |a| := by
    apply (neg_le_abs _).trans
    simp [d,abs_mul]
  have h₀ := (sign _).trans old
  have h₂ := ((sign _).trans (abs_real_inner_le_norm x _)).trans
    (mul_le_mul_of_nonneg_left later (norm_nonneg _))
  rw [inner_sub_right,head_succ,inner_add_right,real_inner_smul_right,coeff,
      show weight (n+1) = weight n * (1/4) by rw [weight,weight,pow_succ]] at h₂
  have eq : d * (-1 : ℝ)^n = 1 := by unfold d; rw [← mul_pow]; norm_num
  change _ < d * _
  have paid := mul_le_mul_of_nonneg_left now (pos n).le
  have e := congrArg (fun t => t * weight n * inner ℝ x (z n)) eq
  linarith only [paid,h₀,h₂,e,big]

end
end APulso.TerminalHead
