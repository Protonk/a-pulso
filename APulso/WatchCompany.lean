import APulso.WatchPhases

/-! Put one tick of each member of a finite company in a common
wait. Keep the tick dates fixed across all choices of who doubles.
The observers at the ends can ask arbitrary continuation tests. -/

namespace APulso.WatchWater
open Toromi Toromi.Sobolev Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Real Set
noncomputable section

variable {d H : ℝ} {Q m : ℕ}

theorem has_report (hd : 0 < d) (u : State) : ∃ q, Legal d u q := by
  refine ⟨fun p => ⌊‖u.val (signed p)‖ / d⌋₊, fun p => ?_⟩
  have low := (le_div_iff₀ hd).mp
    (Nat.floor_le (show 0 ≤ ‖u.val (signed p)‖ / d by positivity))
  have hi := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (‖u.val (signed p)‖ / d))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- At 2N the unit is d/4 and the threshold is eight times the
original threshold. There is no second doubling. -/
theorem stable_double (hd : 0 < d) (hq : 8 ≤ Q) (e : Excursion) (t : ℝ) {q : Reports}
    (fit : Legal (d/4) (film d Q e t) q) : ¬Rings (8*Q) q := by
  have realq : (8:ℝ) ≤ Q := by exact_mod_cast hq
  have each (p : Fin 4 × Bool) :
      (d/4)*((q p - 1 : ℕ) : ℝ) ≤ d * levels Q (e.x t) p.1 := by
    have v := (abs_le.mp (fit p)).2
    rw [film, amplitude hd realq (e.range t)] at v
    by_cases h : 1 ≤ q p
    · rw [Nat.cast_sub h, Nat.cast_one]; linarith
    · rw [Nat.sub_eq_zero_of_le (by omega : q p ≤ 1), Nat.cast_zero, mul_zero]
      exact mul_nonneg hd.le (level_nn realq (e.range t) _)
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Fintype.sum_prod_type (f := fun p =>
    levels Q (e.x t) p.1)] at bound
  simp only [Fintype.sum_bool, Finset.sum_add_distrib, sum_levels] at bound
  intro fires
  unfold Rings at fires
  have v := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr fires : (_:ℝ) ≤ _) (show 0 ≤ d/4 by positivity)
  push_cast at v
  nlinarith [mul_le_mul_of_nonneg_left realq hd.le]

/-- The assignment is made before any of the reports is rounded. -/
theorem roster (hd : 0 < d) (hq : 8 ≤ Q) (hH : 0 < H)
    (mask : Fin m → Bool) (i : Fin m) {q : Reports}
    (fit : Legal d (film d Q (phasePlan hH mask) (early H i)) q) :
    Rings Q q ↔ mask i = true := by
  rw [film, phasePlan_early] at fit
  cases h : mask i <;> simp [h] at fit
  · exact iff_of_false (quiet hd hq fit) (by decide)
  · exact iff_of_true (ring hd hq fit) rfl

/-- Two possibly different rosters. Compare the action rate, G and
the energy even *inside* the wait. At either end or beyond, compare
every numerical continuation answer with the actual prior weight. -/
theorem records (hd : 0 < d) (hq : 8 ≤ Q) (hH : 0 < H) (a b : Fin m → Bool) (s t : ℝ) :
    let u := film d Q (phasePlan hH a)
    let v := film d Q (phasePlan hH b)
    wiener (u t).val = wiener (v t).val ∧
    observable (u t) = observable (v t) ∧ energy (u t) = energy (v t) ∧
    (t ∉ Ioo 0 H → u t = v t ∧ ∀ cs, arcWeight u s t * payoff cs (u t) =
      arcWeight v s t * payoff cs (v t)) := by
  obtain ⟨hm,hg,he⟩ := same_readings hd hq (phasePlan hH a) (phasePlan hH b) t
  refine ⟨hm,hg,he,fun outside => ?_⟩
  have agree := (phasePlan_outside hH a outside).trans (phasePlan_outside hH b outside).symm
  exact ⟨congrArg (scene d Q) agree, same_tests hd hq _ _ s t agree⟩

end
end APulso.WatchWater
