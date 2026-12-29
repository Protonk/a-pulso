import APulso.BrocotLattice
import APulso.MovingExcess
import APulso.RelayOpen
import APulso.SupplyEnergy

/-! The full-field continuation argument of §1.32.9. Below the cutoff,
the sum of |k|⁻³ on cubes grows logarithmically. Above it, the |k|⁻⁴
tail estimate suffices. The H³ estimate on each attained prefix then
lets the integral of Z control the full action by Grönwall. -/

namespace APulso.RelayArrival
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Brocot RelayRoots
open Finset Set MeasureTheory Real
noncomputable section

/-- The weight left by the critical square norm is harmonic on shells. -/
theorem low (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ cube n, 1 / length k ^ 3) ≤ 26 * (1 + log n) := by
  have step (m : ℕ) :
      (∑ k ∈ cube (m + 1), 1 / length k ^ 3) ≤
        (∑ k ∈ cube m, 1 / length k ^ 3) + 26 / ((m : ℝ) + 1) := by
    have h := shell_bound m (fun k => 1 / length k ^ 3) (1 / ((m : ℝ) + 1) ^ 3)
      (by positivity) (by
        intro k hk
        have hl : (m : ℝ) + 1 ≤ length k := by simpa [hk] using radius_le k
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hl 3))
    exact h.trans_eq (by field_simp)
  induction n, hn using Nat.le_induction with
  | base =>
    have zero : cube 0 = {0} := by simp [cube]
    simpa [zero, show length 0 = 0 by simp [length, vector]] using step 0
  | succ n hn ih =>
    have h : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlog := log_le_sub_one_of_pos (show 0 < (n : ℝ) / (n + 1) by positivity)
    rw [log_div h.ne' (by positivity),
      show (n : ℝ) / (n + 1) - 1 = -(1 / (n + 1)) by field_simp; ring] at hlog
    refine (step n).trans ?_
    push_cast
    simp only [div_eq_mul_inv] at hlog ih ⊢
    linarith only [ih, hlog]

private theorem inside (u : State) (S : Finset Lattice) (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ S ∩ cube n, ‖u.val k‖) ^ 2 ≤ 26 * (1 + log n) * Z u := by
  have nn (k : Lattice) : 0 ≤ 1 / length k ^ 3 :=
    div_nonneg zero_le_one (pow_nonneg (norm_nonneg _) _)
  have h := (sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right (s₁ := S))
    (fun k _ _ => nn k)).trans (low n hn)
  have zn (k : Lattice) : 0 ≤ length k ^ 3 * ‖u.val k‖ ^ 2 :=
    mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  have mass := ((Z_sum u).summable.sum_le_tsum (S ∩ cube n)
    (fun k _ => zn k)).trans_eq (Z_sum u).tsum_eq
  refine le_trans ?_ (mul_le_mul h mass (sum_nonneg fun k _ => zn k)
    ((sum_nonneg fun k _ => nn k).trans h))
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun k _ => nn k
  · exact fun k _ => zn k
  intro k _
  by_cases hk : k = 0
  · simp [hk, u.property.1.1]
  have pos := zero_lt_one.trans_le (frequency_gap hk)
  exact le_of_eq (by field_simp)

private theorem outside (u : State) (S : Finset Lattice) (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ S \ cube n, ‖u.val k‖) ^ 2 ≤ 26 / (n : ℝ) * ‖hilbert3 u‖ ^ 2 := by
  have h := high_sum n hn (S \ cube n) (fun k hk => (mem_sdiff.mp hk).2)
  have norm : HasSum (fun k => ‖hilbert3 u k‖ ^ 2) (‖hilbert3 u‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) (hilbert3 u)
  have mass := (norm.summable.sum_le_tsum (S \ cube n) (fun k _ => sq_nonneg _)).trans_eq
    norm.tsum_eq
  refine le_trans ?_ (mul_le_mul h mass (sum_nonneg fun k _ => sq_nonneg _) (by positivity))
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun _ _ => div_nonneg zero_le_one (by positivity)
  · exact fun _ _ => sq_nonneg _
  intro k _
  by_cases hk : k = 0
  · simp [hk, u.property.1.1, show length 0 = 0 by simp [length, vector]]
  have pos := frequency_gap hk
  change _ ≤ _ * ‖length k ^ 3 • u.val k‖ ^ 2
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← pow_mul]
  have p := zero_lt_one.trans_le pos
  field_simp
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pos (by decide)) (sq_nonneg _)

/-- At a single state, the H³ norm enters only inside the logarithm. -/
theorem cutoff (u : State) :
    wiener u.val ^ 2 ≤ 52 + 52 * Z u * (1 + log (2 + ‖hilbert3 u‖ ^ 2)) := by
  let N := ⌈1 + ‖hilbert3 u‖ ^ 2⌉₊
  have left : 1 + ‖hilbert3 u‖ ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
  have right : (N : ℝ) < (1 + ‖hilbert3 u‖ ^ 2) + 1 := Nat.ceil_lt_add_one (by positivity)
  have np : 0 < (N : ℝ) := lt_of_lt_of_le (by positivity) left
  have hn := Nat.cast_pos.mp np
  have zn := Z_nn u
  have ln := log_nonneg (show 1 ≤ 2 + ‖hilbert3 u‖ ^ 2 by linarith [sq_nonneg ‖hilbert3 u‖])
  have w : 0 ≤ wiener u.val := tsum_nonneg fun _ => norm_nonneg _
  apply (Real.le_sqrt w (by positivity)).mp
  apply Real.tsum_le_of_sum_le (fun _ => norm_nonneg _)
  intro S
  have lo := (inside u S N hn).trans (show _ ≤ 26 * (1 + log (2 + ‖hilbert3 u‖ ^ 2)) * Z u by
    gcongr
    linarith only [right])
  have hi := (outside u S N hn).trans (show _ ≤ 26 by
    rw [div_mul_eq_mul_div, div_le_iff₀ np]
    linarith only [left])
  rw [← sum_inter_add_sum_sdiff S (cube N)]
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  linarith only [lo, hi, sq_nonneg ((∑ k ∈ S ∩ cube N, ‖u.val k‖) -
    (∑ k ∈ S \ cube N, ‖u.val k‖))]

private theorem log_bound {x I A : ℝ} (nn : 0 ≤ I) (hx : 0 ≤ x)
    (paid : exp (-I) ^ 32 * x ≤ A) :
    log (2 + x ^ 2) ≤ log (2 + A ^ 2) + 64 * I := by
  have h := pow_le_pow_left₀ (by positivity) paid 2
  rw [mul_pow, ← pow_mul, ← exp_nat_mul, show (↑(32 * 2 : ℕ) : ℝ) * -I = -(64 * I) by
    push_cast
    ring, exp_neg, inv_mul_le_iff₀ (exp_pos _)] at h
  have one : 1 ≤ exp (64 * I) := Real.one_le_exp (by positivity)
  have big := log_le_log (show 0 < 2 + x ^ 2 by positivity)
    (show _ ≤ (2 + A ^ 2) * exp (64 * I) by linarith only [one, h])
  rwa [log_mul (by positivity) (by positivity), log_exp] at big

variable {u g : ℝ → State} {a : State} {s b H A : ℝ}

/-- A bound on the discounted H³ norm on a single attained prefix pays
for the logarithm in the cutoff. No derivative of the cutoff is needed. -/
theorem action_bound {f : ℝ → Coeffs} (arc : Arc u f s b) (sb : s ≤ b)
    (pay : ∀ t ∈ Icc s b, arcWeight u s t ^ 32 * ‖hilbert3 (u t)‖ ≤ A) :
    (∫ t in s..b, wiener (u t).val ^ 2) ≤
      (1 + log (2 + A ^ 2) + 3328 * (b - s)) * exp (3328 * ∫ t in s..b, Z (u t)) := by
  -- The factor 64 comes from squaring the H³ bound with discount power 32.
  -- Combining this with the cutoff costs 64 × 52 = 3328.
  let W (t : ℝ) := wiener (u t).val ^ 2
  let I (t : ℝ) := ∫ r in s..t, W r
  let L := 1 + log (2 + A ^ 2)
  let Y (t : ℝ) := L + 64 * I t
  let F (t : ℝ) := 3328 * Z (u t)
  let C := L + 3328 * (b - s)
  have cw : ContinuousOn W (Icc s b) :=
    (path_masses arc.regular (fun t _ => (u t).property.1.1) (fun _ _ _ => rfl)).2.1.pow 2
  have ci : ContinuousOn I (Icc s b) := by
    rw [← uIcc_of_le sb]
    apply intervalIntegral.continuousOn_primitive_interval
    rw [uIcc_of_le sb]
    exact cw.integrableOn_Icc
  have cy : ContinuousOn Y (Icc s b) := continuousOn_const.add (continuousOn_const.mul ci)
  have cf : ContinuousOn F (Icc s b) := continuousOn_const.mul (RelayOpen.Z_cont arc)
  have nn (t : ℝ) (ht : t ∈ Icc s b) : 0 ≤ I t :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _
  have point (t : ℝ) (ht : t ∈ Icc s b) : 64 * W t ≤ 3328 + F t * Y t := by
    have h := log_bound (nn t ht) (norm_nonneg _) (pay t ht)
    unfold W F Y L
    linarith only [cutoff (u t), mul_le_mul_of_nonneg_left h (Z_nn (u t))]
  have bound (t : ℝ) (ht : t ∈ Icc s b) : Y t ≤ C + ∫ r in s..t, F r * Y r := by
    have sub : Set.Icc s t ⊆ Set.Icc s b := Icc_subset_Icc_right ht.2
    have iw := (cw.mono sub).intervalIntegrable_of_Icc ht.1 (μ := volume)
    have ify := ((cf.mul cy).mono sub).intervalIntegrable_of_Icc ht.1 (μ := volume)
    have h := intervalIntegral.integral_mono_on ht.1 (iw.const_mul 64)
      ((intervalIntegrable_const (c := (3328 : ℝ))).add ify) (fun r hr => point r (sub hr))
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const ify,
      intervalIntegral.integral_const, smul_eq_mul] at h
    simp only [Pi.mul_apply] at h
    change L + 64 * (∫ r in s..t, W r) ≤ L + 3328 * (b - s) + _
    linarith only [h, ht.2]
  have upper := SupplyEnergy.gronwall sb (cf.intervalIntegrable_of_Icc sb)
    ((cf.mul cy).intervalIntegrable_of_Icc sb) (fun t _ => mul_nonneg (by norm_num) (Z_nn (u t))) bound
  have hb := (bound b (right_mem_Icc.mpr sb)).trans upper
  unfold F at hb
  rw [intervalIntegral.integral_const_mul] at hb
  refine le_trans ?_ hb
  change I b ≤ 1 + log (2 + A ^ 2) + 64 * I b
  linarith only [nn b (right_mem_Icc.mpr sb), log_nonneg (show 1 ≤ 2 + A ^ 2 by
    linarith [sq_nonneg A])]

/-- On failure to attain H the integral of Z is unbounded on prefixes.
The force only needs its stated continuity on the prescribed interval. -/
theorem large_Z (hs : s ∈ Icc 0 H)
    (hg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (miss : ¬ ∃ u, u s = a ∧ Arc u (fun t => (g t).val) s H) (B : ℝ) :
    ∃ b ∈ Ico s H, ∃ u : ℝ → State, u s = a ∧ Arc u (fun t => (g t).val) s b ∧
      B < ∫ t in s..b, Z (u t) := by
  obtain ⟨K, bd⟩ := isCompact_Icc.bddAbove_image (Primitive.continuous3 hg).norm
  have bound (t : ℝ) (ht : t ∈ Icc 0 H) : ‖hilbert3 (g t)‖ ≤ K :=
    bd (Set.mem_image_of_mem _ ht)
  have hK := (norm_nonneg _).trans (bound _ hs)
  let A := ‖hilbert3 a‖ + K * (H - s)
  let C := 1 + log (2 + A ^ 2) + 3328 * (H - s)
  have nn : 0 ≤ C := add_nonneg (add_nonneg zero_le_one (log_nonneg (by
    linarith [sq_nonneg A]))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hs.2))
  obtain ⟨b, hb, u, init, arc, large⟩ := HeatCredit.large_action hs hg miss (C * exp (3328 * B))
  refine ⟨b, hb, u, init, arc, ?_⟩
  have pay (t : ℝ) (ht : t ∈ Icc s b) : arcWeight u s t ^ 32 * ‖hilbert3 (u t)‖ ≤ A := by
    have th := ht.2.trans hb.2.le
    have sub := Icc_subset_Icc hs.1 th
    have paid := (arc.restrict le_rfl ht.2).h3_paid ht.1 (hg.mono sub)
      (fun r hr => bound r (sub hr))
    rw [init] at paid
    exact paid.trans (by unfold A; gcongr)
  by_contra! cap
  apply large.not_ge
  refine (action_bound arc hb.1 pay).trans (mul_le_mul ?_ (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left cap (by norm_num))) (exp_pos _).le nn)
  unfold C
  linarith only [hb.2]

/-- The equivalent continuation criterion uses only attained prefixes. -/
theorem attained_of_Z (hs : s ∈ Icc 0 H)
    (hg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H)) (B : ℝ)
    (cap : ∀ b ∈ Ico s H, ∀ u : ℝ → State, u s = a → Arc u (fun t => (g t).val) s b →
      (∫ t in s..b, Z (u t)) ≤ B) :
    ∃ u, u s = a ∧ Arc u (fun t => (g t).val) s H := by
  by_contra miss
  obtain ⟨b, hb, u, init, arc, large⟩ := large_Z hs hg miss B
  exact large.not_ge (cap b hb u init arc)

end
end APulso.RelayArrival
