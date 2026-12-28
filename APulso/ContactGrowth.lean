import APulso.ContactSeries

/-! Fix the final order n first. Assign row j a radius R + |j| with
R proportional to n. Passing to a neighbour increases the bound by
a fixed factor. For sufficiently large n the diagonal allowance absorbs
this cost, however small the chosen proportion. -/

namespace APulso.Interference.Cosine.Contact
open APulso.Slice Real Set Filter
noncomputable section

private def scale (R : ℝ) (j : ℤ) := 3 * (R + |(j:ℝ)|)^2

private theorem step_cost {R b : ℝ} {m : ℕ} {j k : ℤ}
    (hr : 0 < R) (hb : 0 < b) (cost : exp (2/b) ≤ R^2)
    (room : b * m ≤ R) (near : |(k:ℝ)| ≤ |(j:ℝ)| + 1) :
    scale R k ^ m ≤ scale R j ^ m * (R + |(j:ℝ)|)^2 := by
  let A := R + |(j:ℝ)|
  have a : 0 < A := by unfold A; positivity
  have step : R + |(k:ℝ)| ≤ A * exp (1/R) := by
    have u := mul_le_mul_of_nonneg_left (add_one_le_exp (1/R)) a.le
    have v : 1 ≤ A * (1/R) := by
      rw [← mul_div_assoc,mul_one,le_div_iff₀ hr,one_mul]
      exact le_add_of_nonneg_right (abs_nonneg _)
    unfold A at *
    linarith
  have lim : (exp (1/R)^2)^m ≤ A^2 := by
    rw [← exp_nat_mul,← exp_nat_mul]
    apply (exp_le_exp.mpr (show (m:ℝ) * ((2:ℕ) * (1/R)) ≤ 2/b from ?_)).trans
    · exact cost.trans (pow_le_pow_left₀ hr.le (le_add_of_nonneg_right (abs_nonneg _)) _)
    push_cast
    field_simp
    linarith
  have l : scale R k ≤ scale R j * exp (1/R)^2 := by
    unfold scale
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) step 2)
      (by norm_num : (0:ℝ) ≤ 3)).trans_eq
    rw [mul_pow,← mul_assoc]
  exact (pow_le_pow_left₀ (by unfold scale; positivity) l m).trans (by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left lim (by unfold scale; positivity))

variable {z : ℤ → ℝ → ℂ} {t R b M : ℝ} {n : ℕ}

private theorem layer_bound (ht : 0 ≤ t) (cap : ∀ j, ‖z j t‖ ≤ M)
    (hr : 0 < R) (hb : 0 < b) (cost : exp (2/b) ≤ R^2)
    (space : (n:ℝ) + 2 ≤ R^2) (room : b * n ≤ R)
    (m : ℕ) (μ : ℝ) (j : ℤ) (neg : μ ≤ 0) (hm : m ≤ n) (left : (m:ℝ)-μ ≤ n+1) :
    ‖layer z m μ j t‖ ≤ M * scale R j ^ m := by
  have nn := (norm_nonneg _).trans (cap 0)
  induction m generalizing μ j with
  | zero =>
    rw [layer,Chain.layer,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,
      pow_zero,mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg neg ht))).trans (cap j)
  | succ m ih =>
    push_cast at left
    have inn : m ≤ n := by omega
    have mono := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr inn) hb.le).trans room
    let A := (R + |(j:ℝ)|)^2
    let P := M * scale R j ^ m
    have dia : |μ - (1+(j:ℝ)^2)| ≤ A := by
      rw [abs_of_nonpos (by nlinarith)]
      unfold A
      nlinarith [sq_abs (j:ℝ),mul_nonneg hr.le (abs_nonneg (j:ℝ)),Nat.cast_nonneg (α := ℝ) m]
    have shift (k : ℤ) (near : |(k:ℝ)| ≤ |(j:ℝ)| + 1) :
        ‖layer z m (μ-1) k t‖ ≤ P*A := by
      apply (ih (μ-1) k (by linarith) inn (by linarith)).trans
      rw [show P*A = M * (scale R j ^ m * A) by unfold P; ring]
      exact mul_le_mul_of_nonneg_left (step_cost hr hb cost mono near) nn
    have l := shift (j-1) (by simpa using abs_sub (j:ℝ) 1)
    have r := shift (j+1) (by simpa using abs_add_le (j:ℝ) 1)
    have stay := ih μ j neg inn (by linarith)
    have f : ‖factor 1 1 2 0‖ = 1 := by norm_num [factor,norm_div,norm_mul]
    simp only [layer,Chain.layer,one_pow,mul_one]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_mul,f,one_mul]
    apply (add_le_add (mul_le_mul dia stay (norm_nonneg _) (sq_nonneg _))
      ((norm_add_le _ _).trans (add_le_add l r))).trans_eq
    unfold P A scale
    ring

private theorem product_bound (ht : 0 ≤ t) (cap : ∀ j, ‖z j t‖ ≤ M)
    (hr : 0 < R) (hb : 0 < b) (cost : exp (2/b) ≤ R^2)
    (space : (n:ℝ) + 2 ≤ R^2) (room : b * n ≤ R) :
    |order z n t| ≤ M^2 * (6 * (R+1)^2)^n := by
  let B := 3 * (R+1)^2
  have nn := (norm_nonneg _).trans (cap 0)
  have l := layer_bound ht cap hr hb cost space room
  have bound (m i j : ℕ) (e : i+j+m = n) : |terms z m i j t| ≤ 2^m * (M^2 * B^n) := by
    induction m generalizing i j with
    | zero =>
      have a : ‖layer z i (-1) 0 t‖ ≤ M * B^i := by
        have h : (i:ℝ) ≤ n := by exact_mod_cast (show i ≤ n by omega)
        apply (l i (-1) 0 (by norm_num) (by omega) (by linarith)).trans
        apply mul_le_mul_of_nonneg_left _ nn
        apply pow_le_pow_left₀ (by unfold scale; positivity)
        unfold scale B
        norm_num
        nlinarith
      have b : ‖layer z j 0 (-1) t‖ ≤ M * B^j := by
        have h : (j:ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
        simpa [B,scale] using l j 0 (-1) le_rfl (by omega) (by linarith)
      rw [terms]
      apply (Complex.abs_re_le_norm _).trans
      rw [norm_mul,norm_star,norm_mul,norm_neg,Complex.norm_I,one_mul]
      apply (mul_le_mul a b (norm_nonneg _) (by positivity)).trans_eq
      rw [← e,add_zero,pow_add]
      ring
    | succ m ih =>
      rw [terms,pow_succ]
      exact (abs_add_le _ _).trans ((add_le_add (ih (i+1) j (by omega))
        (ih i (j+1) (by omega))).trans_eq (by ring))
  apply (bound n 0 0 (by simp)).trans_eq
  rw [show 6 * (R+1)^2 = 2*B by unfold B; ring,mul_pow (2:ℝ) B]
  ring

/-- The factor multiplying n² can be arbitrarily small at the
cost of starting at a sufficiently large order. -/
theorem growth (M : ℝ) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, ∀ (z : ℤ → ℝ → ℂ) (t : ℝ), 0 ≤ t → (∀ j, ‖z j t‖ ≤ M) →
      |order z n t| ≤ M^2 * (q * (n:ℝ)^2)^n := by
  let b := Real.sqrt (q/24)
  have hb : 0 < b := by unfold b; positivity
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (show 0 < b^2 by positivity)
  filter_upwards [big.eventually (eventually_ge_atTop (max 3 (exp (2/b)))),
    eventually_ge_atTop 1] with n h hn z t ht cap
  have en : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨lo,hi⟩ := max_le_iff.mp h
  have space : (n:ℝ) + 2 ≤ (b*n)^2 := by nlinarith
  have hr : 0 < b*n := by positivity
  have cost : exp (2/b) ≤ (b*n)^2 := hi.trans (by nlinarith)
  apply (product_bound ht cap hr hb cost space le_rfl).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  have id : b^2 = q/24 := Real.sq_sqrt (by positivity)
  have low : 1 ≤ b*n := by nlinarith
  calc
    _ ≤ 6 * (2*(b*n))^2 := by gcongr; linarith
    _ = _ := by rw [mul_pow,mul_pow b,id]; ring

end
end APulso.Interference.Cosine.Contact
