import APulso.ArcTime

/-! Spatial orders on an attained interval in §1.28.3. A convolution
costs one power of the output frequency. The heat equation pays for
two. Only the ordinary Wiener mass needs a bound before the induction. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Set
noncomputable section

theorem split_power (n : ℕ) (k p : Lattice) :
    length k ^ n ≤ 2 ^ n * (length p ^ n + length (k-p) ^ n) := by
  have add : vector k = vector p + vector (k-p) := by
    ext i
    fin_cases i <;> simp [vector]
  have tri : length k ≤ length p + length (k-p) := by
    unfold length
    rw [add]
    exact norm_add_le ..
  have bound : length k ≤ 2 * max (length p) (length (k-p)) := by
    rw [two_mul]
    exact tri.trans (add_le_add (le_max_left ..) (le_max_right ..))
  refine (pow_le_pow_left₀ (norm_nonneg _) bound n).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total (length p) (length (k-p)) with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _)

variable {a b : Coeffs} {n : ℕ} {A B : ℝ}

/-- Pay for the output weight on one input at a time. The other input
is summed with no weight. No divergence condition is needed here. -/
theorem envelope_order (ha : Summable (fun p => ‖a p‖)) (hb : Summable (fun p => ‖b p‖))
    (ca : ∀ p, length p ^ n * ‖a p‖ ≤ A) (cb : ∀ p, length p ^ n * ‖b p‖ ≤ B)
    (k : Lattice) :
    length k ^ n * LocalH3.envelope a b k ≤ 2 ^ n * (A * wiener b + B * wiener a) := by
  have each (p : Lattice) :
      length k ^ n * (‖a p‖ * ‖b (k-p)‖) ≤ 2 ^ n * (A * ‖b (k-p)‖ + B * ‖a p‖) := by
    refine (mul_le_mul_of_nonneg_right (split_power n k p) (by positivity)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_trans (le_of_eq (by ring)) (add_le_add
      (mul_le_mul_of_nonneg_right (ca p) (norm_nonneg (b (k-p))))
      (mul_le_mul_of_nonneg_right (cb (k-p)) (norm_nonneg (a p))))
  have flip : HasSum (fun p => ‖b (k-p)‖) (wiener b) :=
    (Equiv.subLeft k).hasSum_iff.mpr hb.hasSum
  have rhs := ((flip.mul_left A).add (ha.hasSum.mul_left B)).mul_left ((2:ℝ) ^ n)
  have lhs := (ha.mul_of_nonneg hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).comp_injective
    (i := fun p => (p,k-p)) (fun _ _ h => congrArg Prod.fst h)
  rw [LocalH3.envelope, ← tsum_mul_left]
  exact ((lhs.mul_left _).tsum_le_tsum each rhs.summable).trans_eq rhs.tsum_eq

private theorem regular_zero_of_mass (ha : Summable (fun p => ‖a p‖)) : regular 0 a := by
  have h := (ha.mul_of_nonneg ha (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).comp_injective
    (i := fun p => (p,p)) (fun _ _ e => congrArg Prod.fst e)
  simpa [regular, profile, sq, Function.comp_def] using h

theorem bilinear_order (ha : Summable (fun p => ‖a p‖)) (hb : Summable (fun p => ‖b p‖))
    (ca : ∀ p, length p ^ n * ‖a p‖ ≤ A) (cb : ∀ p, length p ^ n * ‖b p‖ ≤ B)
    (sol : ∀ p, inner ℂ (freq p) (a p) = 0) (k : Lattice) :
    length k ^ n * ‖bilinear a b k‖ ≤ length k * (2 ^ n * (A * wiener b + B * wiener a)) := by
  have row := LocalH3.pointwise (regular_zero_of_mass ha) (regular_zero_of_mass hb) sol k
  refine (mul_le_mul_of_nonneg_left row (pow_nonneg (norm_nonneg _) n)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (envelope_order ha hb ca cb k) (norm_nonneg _)

variable {s H : ℝ}

/-- The comparison uses only a bound on the input. No continuity of
that input at the right endpoint is required. -/
private theorem damped_row {z F : ℝ → CVec} {w r C : ℝ} (hw : 0 ≤ w)
    (cont : ContinuousOn z (Icc s H))
    (law : ∀ x ∈ Ico s H, HasDerivWithinAt z (-r • z x + F x) (Ici x) x)
    (initial : w * ‖z s‖ ≤ C) (feed : ∀ x ∈ Ico s H, w * ‖F x‖ ≤ r * C)
    {t : ℝ} (ht : t ∈ Icc s H) : w * ‖z t‖ ≤ C := by
  let p (x : ℝ) := Real.exp (r * x)
  have dp (x) : HasDerivAt p (p x * r) x := by
    simpa [p] using ((hasDerivAt_id' x).const_mul r).exp
  have cp : Continuous p := by unfold p; fun_prop
  have c : ContinuousOn (fun x => p x • (w • z x)) (Icc s H) :=
    cp.continuousOn.fun_smul (continuousOn_const.fun_smul cont)
  have d (x) (hx : x ∈ Ico s H) :
      HasDerivWithinAt (fun y => p y • (w • z y)) (p x • (w • F x)) (Ici x) x := by
    apply ((dp x).hasDerivWithinAt.smul ((law x hx).const_smul w)).congr_deriv
    simp only [Pi.smul_apply]
    module
  have scale (x) (v : CVec) : ‖p x • (w • v)‖ = p x * (w * ‖v‖) := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hw,
      Real.norm_of_nonneg (show 0 ≤ p x from (Real.exp_pos _).le)]
  have cmp := image_norm_le_of_norm_deriv_right_le_deriv_boundary c d
    (B := fun x => p x * C) (B' := fun x => p x * r * C)
    (by rw [scale]; exact mul_le_mul_of_nonneg_left initial (Real.exp_pos _).le)
    (fun x => (dp x).mul_const C)
    (fun x hx => by
      rw [scale, mul_assoc]
      exact mul_le_mul_of_nonneg_left (feed x hx) (Real.exp_pos _).le) ht
  rw [scale] at cmp
  exact (mul_le_mul_iff_right₀ (show 0 < p t from Real.exp_pos _)).mp cmp

variable {u : ℝ → State} {f : ℝ → Coeffs}

private theorem mass_sum (v : State) : Summable (fun k => ‖v.val k‖) :=
  (summable_masses v.property.1.1
    (lower_order v.property.1.1 (by decide : 3 ≤ 5) v.property.2)).2.1

/-- On the entire attained interval, rapid spatial decay of the datum
and uniform rapid decay of the force imply uniform rapid decay of the
velocity. The order zero bound comes from the arc itself. -/
theorem Arc.rapid_rows (arc : Arc u f s H)
    (initial : ∀ n : ℕ, ∃ C : ℝ, ∀ k, length k ^ n * ‖(u s).val k‖ ≤ C)
    (force : ∀ n : ℕ, ∃ C : ℝ, ∀ t ∈ Icc s H, ∀ k, length k ^ n * ‖f t k‖ ≤ C) :
    ∀ n : ℕ, ∃ C : ℝ, ∀ t ∈ Icc s H, ∀ k, length k ^ n * ‖(u t).val k‖ ≤ C := by
  obtain ⟨M, hm, mass⟩ := arc.mass_bound
  intro n
  induction n with
  | zero =>
    refine ⟨M, fun t ht k => ?_⟩
    rw [pow_zero, one_mul]
    exact ((mass_sum (u t)).le_tsum k (fun _ _ => norm_nonneg _)).trans (mass t ht)
  | succ n ih =>
    obtain ⟨A, rows⟩ := ih
    obtain ⟨D, data⟩ := initial (n+1)
    obtain ⟨F, source⟩ := force n
    let C := |D| + (2 ^ n * (|A| * M + |A| * M) + |F|)
    have nn : 0 ≤ C := by unfold C; positivity
    refine ⟨C, fun t ht k => ?_⟩
    by_cases hk : k = 0
    · simpa [hk, (u t).property.1.1] using nn
    have lk := frequency_gap hk
    have pos : 0 ≤ length k := norm_nonneg _
    let input x := bilinear (u x).val (u x).val k + f x k
    apply damped_row (F := input) (r := length k ^ 2) (pow_nonneg pos _)
      (arc.row_continuous k) _ _ _ ht
    · intro x hx
      simpa only [vectorField, PeriodicStability.laplacian, one_smul, add_assoc, input]
        using arc.equation x hx k
    · exact (data k).trans ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity)))
    intro x hx
    have hx' := Ico_subset_Icc_self hx
    have cap p := (rows x hx' p).trans (le_abs_self _)
    have sm := mass_sum (u x)
    have conv := bilinear_order sm sm cap cap (u x).property.1.2.2 k
    have cost := mul_le_mul_of_nonneg_left (mass x hx') (abs_nonneg A)
    have ext : length k ^ n * ‖f x k‖ ≤ length k * |F| :=
      (source x hx' k).trans ((le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) lk))
    rw [pow_succ', mul_assoc, sq, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ pos
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (pow_nonneg pos n)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg D)) pos)
    rw [mul_add, mul_add (length k)]
    exact add_le_add (conv.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add cost cost) (by positivity)) pos)) ext

end
end APulso
