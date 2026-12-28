import APulso.ContactGrowth
import APulso.LateSign

/-! Propagate an exponential bound down through the derivatives with
zero initial values. At inverse time the resulting estimate beats
every fixed exponential. -/

namespace APulso.Interference.Cosine.Contact
open APulso.Slice Real Set Filter Asymptotics Topology
noncomputable section

variable {z : ℤ → ℝ → ℂ} {a : ℝ}

/-- One comparison for each vanishing initial value. -/
theorem down {t C L : ℝ} {n : ℕ} (ha : 0 ≤ a) (c : Chain z 1 1 2 (a+2))
    (low : 0 ≤ t) (high : t ≤ 1) (hc : 0 ≤ C) (hl : 0 < L)
    (flat : ∀ i < n, order z i a = 0)
    (last : ∀ x ∈ Icc a (a+t), |order z n x| ≤ C * L^n) :
    |order z 0 (a+t)| ≤ C * exp (L*t) := by
  have sub : Icc a (a+t) ⊆ Ico 0 (a+2) := fun x h => ⟨ha.trans h.1,h.2.trans_lt (by linarith)⟩
  have go (k i : ℕ) (e : i+k = n) :
      ∀ x ∈ Icc a (a+t), |order z i x| ≤ C * L^i * exp (L*(x-a)) := by
    induction k generalizing i with
    | zero =>
      rw [add_zero] at e
      subst i
      intro x hx
      exact (last x hx).trans (le_mul_of_one_le_right (by positivity)
        (one_le_exp_iff.mpr (mul_nonneg hl.le (sub_nonneg.mpr hx.1))))
    | succ k ih =>
      have r := ih (i+1) (by omega)
      have up := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
        ((order_cont c i).mono sub)
        (f' := order z (i+1))
        (fun x h => order_rate c i x (sub ⟨h.1,h.2.le⟩))
        (B := fun x => C * L^i * exp (L*(x-a))) (B' := fun x => C * L^(i+1) * exp (L*(x-a)))
        (by rw [flat i (by omega),norm_zero]; positivity) (by fun_prop)
        (fun x _ => by
          apply (((((hasDerivAt_id' x).sub_const a).const_mul L).exp.const_mul (C * L^i)).hasDerivWithinAt).congr_deriv
          ring)
        (fun x hx => by rw [Real.norm_eq_abs]; exact r x ⟨hx.1,hx.2.le⟩)
      intro x hx
      simpa using up hx
  simpa using go n 0 (by simp) (a+t) (right_mem_Icc.mpr (by linarith))

theorem inverse_decay {M : ℝ} (ha : 0 ≤ a) (c : Chain z 1 1 2 (a+2))
    (cap : ∀ j, ∀ t ∈ Icc a (a+1), ‖z j t‖ ≤ M)
    (flat : ∀ n, order z n a = 0) :
    SuperpolynomialDecay atTop exp (fun s => order z 0 (a+1/(s+1))) := by
  intro k
  let q := exp (-((k:ℝ)+2))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (growth M (show 0 < q from exp_pos _))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have lim : Tendsto (fun s : ℝ => M^2 * exp (-s)) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul (M^2)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ lim
  filter_upwards [eventually_ge_atTop (max (N:ℝ) 1)] with s hs
  obtain ⟨ns,one⟩ := max_le_iff.mp hs
  let n := ⌈s⌉₊
  have lo : s ≤ (n:ℝ) := Nat.le_ceil s
  have nn : N ≤ n := by exact_mod_cast ns.trans lo
  have hi : (n:ℝ) < s+1 := Nat.ceil_lt_add_one (by linarith)
  have pn : 0 < (n:ℝ) := by linarith
  have hl : 0 < s+1 := by linarith
  let t := 1/(s+1)
  have ht : t ≤ 1 := (div_le_iff₀ hl).mpr (by linarith)
  have endpt : ∀ x ∈ Icc a (a+t), |order z n x| ≤ (M^2*q^n) * ((n:ℝ)^2)^n := by
    intro x hx
    rw [mul_assoc,← mul_pow]
    exact hN n nn z x (ha.trans hx.1) (fun j => cap j x ⟨hx.1,hx.2.trans (by linarith)⟩)
  have bd := down ha c (by unfold t; positivity : 0 ≤ t) ht
    (by unfold q; positivity : 0 ≤ M^2*q^n) (sq_pos_of_pos pn) (fun i _ => flat i) endpt
  have mult : (n:ℝ)^2*t ≤ n := by
    rw [show t = 1/(s+1) from rfl,← mul_div_assoc,mul_one,div_le_iff₀ hl]
    nlinarith
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < exp s ^ k)]
  apply (mul_le_mul_of_nonneg_left bd (by positivity : 0 ≤ exp s ^ k)).trans
  unfold q
  rw [← exp_nat_mul,← exp_nat_mul]
  rw [show ∀ a b c d : ℝ, a * (b * c * d) = b * (a * c * d) from by intros; ring]
  simp only [← exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg k)]

end
end APulso.Interference.Cosine.Contact
