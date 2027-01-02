import APulso.EqualPower

/-! The two ends of the arc give opposite decisions for all allowed
rounded reports. The watch counts both signs of each of four keys. -/

namespace APulso.WatchWater
open Toromi Toromi.Lifetime Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Set Real
noncomputable section

abbrev Reports := Fin 4 × Bool → ℕ

/-- Other rows are zero and therefore contribute zero to the corrected sum. -/
def Legal (d : ℝ) (u : State) (q : Reports) : Prop :=
  ∀ p, |d * q p - ‖u.val (signed p)‖| ≤ d

/-- Q = 8N³ gives the threshold 48N³ of the timed watch. -/
def Rings (Q : ℕ) (q : Reports) : Prop := 6*Q ≤ ∑ p, (q p - 1)

variable {d : ℝ} {Q : ℕ} {q : Reports}

theorem within_unit (hd : 0 < d) (hq : 8 ≤ Q) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (fit : Legal d (scene d Q x) q) (i : Fin 4) (b : Bool) :
    |(q (i,b):ℝ) - levels Q x i| ≤ 1 := by
  have h := fit (i,b)
  rw [amplitude hd (by exact_mod_cast hq) hx, ← mul_sub, abs_mul, abs_of_pos hd] at h
  exact le_of_mul_le_mul_left (h.trans_eq (mul_one _).symm) hd

theorem ring (hd : 0 < d) (hq : 8 ≤ Q) (fit : Legal d (scene d Q 1) q) : Rings Q q := by
  have units := within_unit hd hq (show (1:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) fit
  have enough (b : Bool) : 2*Q ≤ q (0,b) ∧ Q+2 ≤ q (1,b) := by
    have a := (abs_le.mp (units 0 b)).1
    have c := (abs_le.mp (units 1 b)).1
    simp [levels, move] at a c
    have aa : 2*Q < q (0,b)+1 := by
      exact_mod_cast (show 2*(Q:ℝ) < q (0,b)+1 by linarith)
    have cc : Q+1 < q (1,b) := by
      exact_mod_cast (show (Q:ℝ)+1 < q (1,b) by linarith)
    omega
  have t := enough true
  have f := enough false
  simp only [Rings, Fintype.sum_prod_type, Fin.sum_univ_four, Fintype.sum_bool]
  omega

theorem quiet (hd : 0 < d) (hq : 8 ≤ Q) (fit : Legal d (scene d Q 0) q) : ¬Rings Q q := by
  have units := within_unit hd hq (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) fit
  have bound (b : Bool) :
      q (0,b) ≤ 2*Q+2 ∧ q (1,b) < Q ∧ q (2,b) < 2 ∧ q (3,b) < 2 := by
    have a := (abs_le.mp (units 0 b)).2
    have c := (abs_le.mp (units 1 b)).2
    have f := (abs_le.mp (units 2 b)).2
    have g := (abs_le.mp (units 3 b)).2
    norm_num [levels, tilt, move, denom, show (2:Fin 4) ≠ 0 by decide,
      show (2:Fin 4) ≠ 1 by decide, show (3:Fin 4) ≠ 0 by decide,
      show (3:Fin 4) ≠ 1 by decide] at a c f g
    have aa : q (0,b) < 2*Q+3 := by
      exact_mod_cast (show (q (0,b):ℝ) < 2*Q+3 by linarith)
    refine ⟨by omega, ?_, ?_, ?_⟩
    · exact_mod_cast (show (q (1,b):ℝ) < Q by linarith)
    · exact_mod_cast (show (q (2,b):ℝ) < 2 by linarith)
    · exact_mod_cast (show (q (3,b):ℝ) < 2 by linarith)
  have t := bound true
  have f := bound false
  simp only [Rings, Fintype.sum_prod_type, Fin.sum_univ_four, Fintype.sum_bool]
  omega

structure Excursion where
  x : ℝ → ℝ
  speed : ℝ → ℝ
  rate : ∀ t, HasDerivAt x (speed t) t
  continuous : Continuous speed
  range : ∀ t, x t ∈ Icc (0:ℝ) 1

def film (d : ℝ) (Q : ℕ) (e : Excursion) (t : ℝ) := scene d Q (e.x t)

def amplitudes (d : ℝ) (Q : ℕ) (e : Excursion) (t : ℝ) := packet d Q (e.x t)

theorem smooth (d : ℝ) (Q : ℕ) (e : Excursion) (i : Fin 4) :
    ContDiff ℝ 1 (fun t => amplitudes d Q e t i) := by
  have cx : ContDiff ℝ 1 e.x := contDiff_one_iff_deriv.mpr
    ⟨fun t => (e.rate t).differentiableAt,
      e.continuous.congr (fun t => (e.rate t).deriv.symm)⟩
  exact (packet_smooth d Q i).comp cx

theorem forced (d : ℝ) (Q : ℕ) (e : Excursion) (s T : ℝ) :
    Arc (film d Q e) (fun t => (forcing (amplitudes d Q e) t).val) s T ∧
    Continuous (fun t => hilbert5 (forcing (amplitudes d Q e) t)) :=
  driven _ (smooth d Q e) s T

theorem same_readings (hd : 0 < d) (hq : 8 ≤ Q) (e f : Excursion) (t : ℝ) :
    wiener (film d Q e t).val = wiener (film d Q f t).val ∧
    observable (film d Q e t) = observable (film d Q f t) ∧
    energy (film d Q e t) = energy (film d Q f t) := by
  have h : (8:ℝ) ≤ Q := by exact_mod_cast hq
  have same := (mass_fixed hd h (e.range t)).trans (mass_fixed hd h (f.range t)).symm
  refine ⟨same, ?_, (energy_fixed hd h (e.range t)).trans (energy_fixed hd h (f.range t)).symm⟩
  rw [film, film, scene, scene, reading, reading]
  rw [show wiener (water (packet d Q (e.x t))).val = _ from same]

theorem same_tests (hd : 0 < d) (hq : 8 ≤ Q) (e f : Excursion) (s t : ℝ)
    (agree : e.x t = f.x t) (cs : List Instruction) :
    arcWeight (film d Q e) s t * payoff cs (film d Q e t) =
    arcWeight (film d Q f) s t * payoff cs (film d Q f t) := by
  have rate : ∀ r, wiener (film d Q e r).val ^ 2 = wiener (film d Q f r).val ^ 2 :=
    fun r => congrArg (· ^ 2) (same_readings hd hq e f r).1
  have value : film d Q e t = film d Q f t := congrArg (scene d Q) agree
  simp only [arcWeight, rate, value]

end
end APulso.WatchWater
