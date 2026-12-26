import APulso.ThreadProfile
import APulso.VerticalReplay
import Toromi.TorusTime

/-! Material threads on the periodic cover. Each coordinate derivative
is compared to Toromi's full Fourier synthesis at the moving point. -/

namespace APulso.Thread
open Nine Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.GlobalControl
open Toromi.SuccessorProcedure Toromi.TorusSeries Toromi.Lifetime Real Set
noncomputable section

/-- A lifted material path, with one-sided segments extended across their
endpoint when giving the derivative. -/
def Follows (v : ℝ → State) (X : ℝ → Point) (t : ℝ) : Prop :=
  ∀ j, HasDerivAt (fun u => X u j) (velocity (v t).val j (X t)).re t

theorem sum_component (v : State) (j : Fin 3) :
    Summable (fun k => ‖v.val k j‖) :=
  .of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => PiLp.norm_apply_le _ _)
    (summable_masses v.property.1.1
      (lower_order v.property.1.1 (by decide : 3 ≤ 5) v.property.2)).2.1

theorem read_sum (u v : State) (j : Fin 3) (x : Point) :
    velocity (addKick u v).val j x = velocity u.val j x + velocity v.val j x := by
  simp only [velocity,series,addKick,Pi.add_apply,PiLp.add_apply,mul_add]
  exact (absolute (sum_component u j) x).tsum_add (absolute (sum_component v j) x)

theorem read_cosine (p : Wave.Mode) (b : ℝ) (j : Fin 3) (x : Point) :
    (velocity (Wave.cosine p b).val j x).re = b * cos (angle p.k x) * (p.v j).re := by
  have off (k : Sobolev.Lattice) (hk : k ∉ ({p.k, -p.k} : Finset Sobolev.Lattice)) :
      character k x * (Wave.cosine p b).val k j = 0 := by
    simp [Wave.cosine,Wave.harmonic,Wave.rows_off _ _ hk]
  rw [velocity,series,tsum_eq_sum off,Finset.sum_pair p.ne_neg,character_neg]
  simp only [Wave.cosine,Wave.harmonic,Wave.rows_pos,Wave.rows_neg,PiLp.smul_apply,smul_eq_mul]
  rw [show star ((b : ℂ)/2) = (b : ℂ)/2 by simp, ← add_mul]
  have real : (character p.k x).re = cos (angle p.k x) := by simp [character,Complex.exp_re]
  rw [show character p.k x + star (character p.k x) = ((2 * (character p.k x).re : ℝ) : ℂ)
      from Complex.add_conj _, real]
  generalize cos (angle p.k x) = c
  simp
  ring

def original (r t : ℝ) : Point := ![r,r,P t * cos r]

/-- Both unedited flows carry exactly the same labeled diagonal. -/
theorem original_follows (r t : ℝ) :
    Follows (ux a) (original r) t ∧ Follows (uy a) (original r) t := by
  constructor <;> intro j <;> fin_cases j <;>
    simp [ux,uy,original,read_cosine,angle,vector,xMode,yMode,Fin.sum_univ_three] <;>
    first | exact (P_deriv t).mul_const (cos r) | exact hasDerivAt_const t r

theorem original_returns (r : ℝ) :
    original r 0 = ![r,r,0] ∧ original r 1 = ![r,r,0] := by
  simp [original,P_zero,P_one]

/-- The physical push changes the velocity, leaving the position continuous. -/
def horizontal (r t : ℝ) := r + 4 * (1 - exp (1/2 - t)) * cos r

def gold (r t : ℝ) : Point := ![horizontal r t, r, P t * cos r]
def blue (v : ℝ → State) (r t : ℝ) : Point :=
  ![horizontal r t, r, P (1/2) * cos r +
    ∫ s in (1/2:ℝ)..t, (velocity (v s).val 2 ![horizontal r s, r, 0]).re]
def early (r t : ℝ) : Point := ![horizontal r t, r, P (1/2) * cos r]

def goldFlow (t : ℝ) := addKick (uy a t) (carrier 4 (1/2) t)
def earlyFlow := carrier 4 (1/2)

theorem horizontal_deriv (r t : ℝ) :
    HasDerivAt (horizontal r) (speed 4 (1/2) t * cos r) t := by
  have d := ((hasDerivAt_id' t).const_sub (1/2)).exp
  convert! (((d.const_sub 1).const_mul 4).mul_const (cos r)).const_add r using 1
  rw [speed,neg_sub]
  ring

theorem gold_follows (r t : ℝ) : Follows goldFlow (gold r) t := by
  intro j
  fin_cases j <;>
    simp [-one_div,goldFlow,read_sum,uy,carrier,kick,gold,read_cosine,angle,vector,yMode,hMode,
      Fin.sum_univ_three] <;>
    first | exact horizontal_deriv _ _ | exact (P_deriv t).mul_const (cos r)
          | exact hasDerivAt_const t r

theorem early_follows (r t : ℝ) : Follows earlyFlow (early r) t := by
  intro j
  fin_cases j <;>
    simp [-one_div,earlyFlow,carrier,kick,early,read_cosine,angle,vector,hMode,Fin.sum_univ_three] <;>
    first | exact horizontal_deriv _ _ | exact hasDerivAt_const t r
          | exact hasDerivAt_const t (P (1/2) * cos r)

theorem position_at_push (r : ℝ) :
    gold r (1/2) = original r (1/2) ∧ early r (1/2) = original r (1/2) := by
  simp [gold,early,original,horizontal]

theorem gold_arc (T : ℝ) : Arc goldFlow (fun t => (uy (a'+a) t).val) (1/2) T :=
  parallel a a' a_deriv _ _ _ (carrier_arc _ _ _)

theorem early_arc (T : ℝ) : Arc earlyFlow (fun _ => 0) (1/2) T :=
  carrier_arc _ _ _

theorem same_velocity {t : ℝ} (ht : 1 ≤ t) : goldFlow t = earlyFlow t := by
  apply Subtype.ext
  change (uy a t).val + _ = _
  rw [(rest (after ht).2.1).2,zero_add]
  rfl

/-- Equal velocities for the entire coast need not give equal heights.
The two movies even have identical overhead projections. -/
theorem different_heights (r : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    gold r t 0 = early r t 0 ∧ gold r t 1 = early r t 1 ∧
    gold r t 2 = 0 ∧ early r t 2 = -(8/5) * cos r := by
  simp [-one_div,gold,early,(after ht).1,P_half]

/-- Exactly the labels on a zero of the cosine coincide after both
gold replays reach the old horizon. -/
theorem gold_eq_early_iff (r : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    gold r t = early r t ↔ cos r = 0 := by
  obtain ⟨x,y,g,e⟩ := different_heights r ht
  constructor
  · intro h
    rw [h,e] at g
    linarith
  intro h
  ext j
  fin_cases j
  · exact x
  · exact y
  · change gold r t 2 = early r t 2
    rw [g,e,h,mul_zero]

end
end APulso.Thread
