import APulso.CurrentWindow
import APulso.CurrentReturn
import APulso.LateRelease
import APulso.LateTones

/-! With a fixed horizontal sine, an open interval of a single
signed reading determines an entire odd sine profile. -/

namespace APulso.Slice.Late
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure Set
noncomputable section

variable {r a b : ℝ} {g h : ℤ → ℂ}

/-- Pure sine data supported on odd transverse frequencies. -/
structure OddSines (g : ℤ → ℂ) : Prop where
  imag : ∀ j, (g j).re = 0
  reflect : ∀ j, g (-j) = (if Even j then (1:ℂ) else -1) * g j

/-- The ordinary real-space horizontal velocity is -2r sin y. -/
theorem wind (r : ℝ) : Band (fun j => (r:ℂ) * grad (tones 1 1) j) := (band 1 1).scale r

private theorem multiplier (r : ℝ) :
    (fun p => -Complex.I * (1:ℂ) * ((r:ℂ) * grad (tones 1 1) p)) =
      Current.sineWind r := by
  funext p
  by_cases one : p = 1
  · subst p
    norm_num [Current.sineWind,grad,tones]
    linear_combination -(r:ℂ) * Complex.I_sq
  by_cases neg : p = -1
  · subst p
    norm_num [Current.sineWind,grad,tones]
    linear_combination (r:ℂ) * Complex.I_sq
  have off : tones 1 1 p = 0 := if_neg (by omega)
  simp [Current.sineWind,grad,one,neg,off]

def under (r : ℝ) (hg : Band g) := (wind r).pair hg

theorem under_current (hg : Band g) (live : 0 < observable (under r hg)) :
    Current (rows 1 1 (PeriodicIVP.flow.value (under r hg))) (Current.sineWind r) 1 := by
  rw [← multiplier]
  simpa only [Nat.cast_one,one_pow] using! Band.current live 1

theorem detect {z : ℤ → ℝ → ℂ} (law : Current z (Current.sineWind r) 1)
    (pureRows : OddSines (fun j => z j 0)) (hr : r ≠ 0) (ha : 0 ≤ a) (ab : a < b)
    (silent : ∀ t ∈ Ioo a b, (z 0 t).im = 0) (j : ℤ) : z j 0 = 0 := by
  obtain ⟨t,ht⟩ := exists_between ab
  have all := law.window hr pureRows.imag pureRows.reflect ha silent t ht
  exact law.backwards (ha.trans ht.1.le) all j

theorem identify (hg : Band g) (hh : Band h) (og : OddSines g) (oh : OddSines h)
    (lg : 0 < observable (under r hg)) (lh : 0 < observable (under r hh))
    (hr : r ≠ 0) (ha : 0 ≤ a) (ab : a < b)
    (same : EqOn (sineMode.signal (under r hg)) (sineMode.signal (under r hh)) (Ioo a b)) :
    g = h := by
  let z (j : ℤ) (t : ℝ) := rows 1 1 (PeriodicIVP.flow.value (under r hg)) j t -
    rows 1 1 (PeriodicIVP.flow.value (under r hh)) j t
  have law : Current z (Current.sineWind r) 1 :=
    (under_current hg lg).sub (under_current hh lh)
  have init (j : ℤ) : z j 0 = g j - h j := by simp [z,under,Band.init]
  have symm : OddSines (fun j => z j 0) := by
    constructor
    · intro j
      simp [init,og.imag,oh.imag]
    intro j
    simp only [init,og.reflect,oh.reflect,mul_sub]
  have silent (t : ℝ) (ht : t ∈ Ioo a b) : (z 0 t).im = 0 := by
    have eq := same ht
    rw [sineMode_signal,sineMode_signal,neg_inj] at eq
    exact (Complex.sub_im _ _).trans (sub_eq_zero.mpr eq)
  funext j
  exact sub_eq_zero.mp ((init j).symm.trans (detect law symm hr ha ab silent j))

end
end APulso.Slice.Late
