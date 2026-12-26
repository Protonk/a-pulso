import APulso.Warning
import APulso.StillJet
import APulso.SliceCoast
import Mathlib.Topology.Algebra.Order.Floor

/-! With a single horizontal cosine, finitely many derivatives of
the transverse mean suffice to exclude a large later signal at a
prescribed action budget. The test uses only the measured row. -/

namespace APulso.Slice
open Toromi Toromi.Sobolev Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set Filter
noncomputable section

variable {K N : ℕ} {b H : ℝ} {u : ℝ → State}

private theorem mass_cont (hu : Arc u (fun _ => 0) 0 H) :
    ContinuousOn (fun x => wiener (u x).val) (Icc 0 H) :=
  (path_masses hu.regular (fun x _ => (u x).property.1.1) (fun _ _ _ => rfl)).2.1

/-- The complete velocity supplies the action. There is no bound on
the size or number of initial vertical Fourier coefficients. -/
theorem warning (hn : 0 < N) (hu : Arc u (fun _ => 0) 0 H)
    (gap : Vertical ((u 0).val - (wind hn b).val)) (live : 0 < H)
    (ne : factor K N b 0 ≠ 0) (m : ℕ)
    (quiet : ∀ l ≤ m, jet l (rows K N u 0) 0 = 0) :
    let A := ∫ t in 0..H, wiener (u t).val ^ 2
    ‖rows K N u 0 H‖ ^ 2 ≤ 2 * (K:ℝ)^2 * A^2 * (A/2)^m / (m+2).factorial := by
  have c := chain K hn hu gap
  refine c.warning live.le (mass_cont hu) ?_ ?_ m ?_
  · intro t ht
    have h := wiener_le_of_vertical (wind_flat hn _) (vertical hn hu gap t ht)
    simpa only [breeze, wind, Wave.cosine_wiener, horizontal_norm, mul_one] using h
  · intro j t _
    have h := (summable_masses (u t).property.1.1
      (lower_order (u t).property.1.1 (by decide : 3 ≤ 5) (u t).property.2)).2.1
    exact (PiLp.norm_apply_le ((u t).val (key K N j)) 2).trans
      (h.le_tsum _ (fun _ _ => norm_nonneg _))
  · intro j hj
    rw [abs_le] at hj
    exact (c.quiet_iff live ne (m+1)).mp (fun l hl => quiet l (by omega)) j (by omega)

private theorem small_signal {B ε : ℝ} (m : ℕ) (tol : 0 < ε)
    (small : 8 * ((B/2)^(m+2) / (m+2).factorial) < ε^2)
    (hn : 0 < N) (hu : Arc u (fun _ => 0) 0 H)
    (gap : Vertical ((u 0).val - (wind hn b).val)) (live : 0 < H)
    (ne : factor K N b 0 ≠ 0) (cap : (∫ x in 0..H, wiener (u x).val ^ 2) ≤ B)
    (quiet : ∀ l ≤ m, jet l (rows K N u 0) 0 = 0) :
    ‖rows K N u 0 H‖ < K * ε := by
  let A := ∫ x in 0..H, wiener (u x).val ^ 2
  have nn : 0 ≤ A := intervalIntegral.integral_nonneg live.le (fun _ _ => sq_nonneg _)
  have hk : (0:ℝ) < K := by
    apply Nat.cast_pos.mpr
    by_contra! bad
    simp [factor, Nat.eq_zero_of_le_zero bad] at ne
  rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity : 0 ≤ (K:ℝ) * ε), mul_pow]
  apply (warning hn hu gap live ne m quiet).trans_lt
  calc
    _ = K^2 * (8 * ((A/2)^(m+2) / (m+2).factorial)) := by
      rw [pow_add]
      unfold A
      ring
    _ ≤ K^2 * (8 * ((B/2)^(m+2) / (m+2).factorial)) := by gcongr
    _ < _ := mul_lt_mul_of_pos_left small (sq_pos_of_pos hk)

/-- A single derivative count works at every spatial frequency and for
the entire observation interval. The allowed error is measured per unit
of longitudinal frequency. -/
theorem uniform_warning (B : ℝ) {ε : ℝ} (tol : 0 < ε) :
    ∃ m : ℕ, ∀ (K N : ℕ) (hn : 0 < N) (b H : ℝ) (u : ℝ → State),
      Arc u (fun _ => 0) 0 H → Vertical ((u 0).val - (wind hn b).val) →
      factor K N b 0 ≠ 0 → (∫ x in 0..H, wiener (u x).val ^ 2) ≤ B →
      (∀ l ≤ m, jet l (rows K N u 0) 0 = 0) →
      ∀ t ∈ Ioc 0 H, ‖rows K N u 0 t‖ < K * ε := by
  have decay := ((FloorSemiring.tendsto_pow_div_factorial_atTop (B/2)).comp
    (tendsto_add_atTop_nat 2)).const_mul 8
  obtain ⟨m,small⟩ := (decay.eventually_lt_const
    (show 8 * 0 < ε^2 by simpa using sq_pos_of_pos tol)).exists
  refine ⟨m, ?_⟩
  intro K N hn b H u hu gap ne cap quiet t ht
  apply small_signal m tol small hn (hu.restrict le_rfl ht.2) gap ht.1 ne _ quiet
  apply le_trans _ cap
  apply intervalIntegral.integral_mono_interval le_rfl ht.1.le ht.2 _
    (((mass_cont hu).pow 2).intervalIntegrable_of_Icc (ht.1.le.trans ht.2))
  exact Filter.Eventually.of_forall (fun _ => sq_nonneg _)

end
end APulso.Slice
