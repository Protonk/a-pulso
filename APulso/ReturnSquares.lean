import APulso.AgreementJet
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The transfer and the middle row each satisfy a damped equation.
The endpoint terms in the two integral identities belong to different
rows. Only right derivatives in the open interval are used. -/

namespace APulso.Agreement
open APulso.OddPair Set MeasureTheory
noncomputable section

variable {s b : ℝ}

/-- The oriented integral along the response. Closing a return by a segment
of constant z contributes zero even when the two values of F differ. -/
theorem return_area {μ : ℝ} {z F : ℝ → ℝ} (sb : s ≤ b)
    (cz : ContinuousOn z (Icc s b)) (cF : ContinuousOn F (Icc s b))
    (law : ∀ t ∈ Ioo s b, HasDerivWithinAt z (F t - μ * z t) (Ici t) t) :
    (∫ t in s..b, F t * (F t - μ * z t)) =
      (∫ t in s..b, (F t - μ * z t) ^ 2) + μ / 2 * (z b ^ 2 - z s ^ 2) := by
  have cD := cF.sub (cz.const_mul μ)
  have iA := (cF.fun_mul cD).intervalIntegrable_of_Icc sb (μ := volume)
  have iD := (cD.pow 2).intervalIntegrable_of_Icc sb (μ := volume)
  have deriv (t) (ht : t ∈ Ioo s b) : HasDerivWithinAt (fun x => μ / 2 * z x ^ 2)
      (F t * (F t - μ * z t) - (F t - μ * z t) ^ 2) (Ioi t) t := by
    apply (((law t ht).Ioi_of_Ici.pow 2).const_mul (μ / 2)).congr_deriv
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le sb
    ((cz.pow 2).const_mul (μ / 2)) deriv (iA.sub iD)
  erw [intervalIntegral.integral_sub iA iD] at eq
  simp only [Pi.pow_apply, Pi.sub_apply] at eq
  linarith only [eq]

/-- Integrate the derivative of μ z². The continuous formula for the
velocity makes sense up to the closing date without extending the law. -/
theorem damped_square {μ : ℝ} {z F : ℝ → ℝ} (sb : s ≤ b)
    (cz : ContinuousOn z (Icc s b)) (cF : ContinuousOn F (Icc s b))
    (law : ∀ t ∈ Ioo s b, HasDerivWithinAt z (F t - μ * z t) (Ici t) t) :
    (∫ t in s..b, F t ^ 2) + μ * z s ^ 2 =
      (∫ t in s..b, (F t - μ * z t) ^ 2) + μ^2 * (∫ t in s..b, z t ^ 2) +
        μ * z b ^ 2 := by
  have iF := (cF.pow 2).intervalIntegrable_of_Icc sb (μ := volume)
  have iD := ((cF.sub (cz.const_mul μ)).pow 2).intervalIntegrable_of_Icc sb (μ := volume)
  have iz := ((cz.pow 2).const_mul (μ^2)).intervalIntegrable_of_Icc sb (μ := volume)
  have deriv (t) (ht : t ∈ Ioo s b) : HasDerivWithinAt (fun x => μ * z x ^ 2)
      (F t ^ 2 - (F t - μ * z t) ^ 2 - μ^2 * z t ^ 2) (Ioi t) t := by
    apply (((law t ht).Ioi_of_Ici.pow 2).const_mul μ).congr_deriv
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le sb
    ((cz.pow 2).const_mul μ) deriv ((iF.sub iD).sub iz)
  erw [intervalIntegral.integral_sub (iF.sub iD) iz, intervalIntegral.integral_sub iF iD,
    intervalIntegral.integral_const_mul] at eq
  simp only [Pi.pow_apply, Pi.sub_apply] at eq
  linarith only [eq]

variable {k : ℕ} {d l m r x y p q f : ℝ → ℝ}

def transferDecay (k : ℕ) := (↑(2*k+1 : ℕ) : ℝ)^2 + 3

/-- Both products enter the driving term with the same sign. -/
def transferDrive (k : ℕ) (d l m r x y p q : ℝ → ℝ) (t : ℝ) :=
  2 * (↑(2*k+1 : ℕ) : ℝ) * (d t * l t + d t * r t) +
    correction (d t) (x t) (m t) (y t) (p t) (q t)

theorem Window.symmetric_rate {t : ℝ}
    (h : Window k t d l m r (x t) (y t) (p t) (q t)) :
    HasDerivWithinAt (inflow d l r)
      (transferDrive k d l m r x y p q t - transferDecay k * inflow d l r t) (Ici t) t := by
  apply h.transfer_rate.congr_deriv
  simp only [inflow, rate, transferDrive, transferDecay]
  push_cast
  ring

/-- The two even inputs enter the driving term through their difference. -/
theorem transfer_square (sb : s ≤ b) (cT : ContinuousOn (inflow d l r) (Icc s b))
    (cG : ContinuousOn (transferDrive k d l m r x y p q) (Icc s b))
    (win : ∀ t ∈ Ioo s b, Window k t d l m r (x t) (y t) (p t) (q t)) :
    let T := inflow d l r
    let G := transferDrive k d l m r x y p q
    let A := transferDecay k
    (∫ t in s..b, G t ^ 2) + A * T s ^ 2 =
      (∫ t in s..b, (G t - A * T t) ^ 2) + A^2 * (∫ t in s..b, T t ^ 2) + A * T b ^ 2 :=
  damped_square sb cT cG fun t ht => (win t ht).symmetric_rate

/-- At the middle row the source is the transfer plus the middle input.
No derivative of that input occurs. -/
theorem middle_square (sb : s ≤ b) (cm : ContinuousOn m (Icc s b))
    (cT : ContinuousOn (inflow d l r) (Icc s b)) (cf : ContinuousOn f (Icc s b))
    (law : ∀ t ∈ Ioo s b, HasDerivWithinAt m
      (-rate (2*k+1) * m t + inflow d l r t + f t) (Ici t) t) :
    let T := inflow d l r
    let Q := rate (2*k+1)
    (∫ t in s..b, (T t + f t) ^ 2) + Q * m s ^ 2 =
      (∫ t in s..b, (T t + f t - Q * m t) ^ 2) + Q^2 * (∫ t in s..b, m t ^ 2) +
        Q * m b ^ 2 := by
  apply damped_square sb cm (cT.add cf)
  intro t ht
  apply (law t ht).congr_deriv
  rw [Pi.add_apply]
  ring

private theorem shifted_products {n : ℝ} (hn : 0 < n) (L U C : ℝ) :
    8*n^2 * ((L + C/(4*n))^2 + (U + C/(4*n))^2) =
      (2*n*(L+U) + C)^2 + (2*n)^2 * (L-U)^2 := by
  field_simp
  ring

/-- Splitting the correction equally between the products preserves
their difference. The integral includes the transfer at both ends. -/
theorem products_square (sb : s ≤ b) (cT : ContinuousOn (inflow d l r) (Icc s b))
    (cG : ContinuousOn (transferDrive k d l m r x y p q) (Icc s b))
    (win : ∀ t ∈ Ioo s b, Window k t d l m r (x t) (y t) (p t) (q t)) :
    let n := (↑(2*k+1 : ℕ) : ℝ)
    let T := inflow d l r
    let G := transferDrive k d l m r x y p q
    let A := transferDecay k
    let C t := correction (d t) (x t) (m t) (y t) (p t) (q t)
    8*n^2 * (∫ t in s..b, (d t * l t + C t/(4*n))^2 + (d t * r t + C t/(4*n))^2) +
      A * T s ^ 2 = (∫ t in s..b, (G t - A * T t)^2) +
        (A^2 + (2*n)^2) * (∫ t in s..b, T t ^ 2) + A * T b ^ 2 := by
  intro n T G A C
  have point (t) : 8*n^2 * ((d t * l t + C t/(4*n))^2 + (d t * r t + C t/(4*n))^2) =
      G t ^ 2 + (2*n)^2 * T t ^ 2 := by
    rw [show T t = d t * l t - d t * r t from mul_sub ..]
    exact shifted_products (n := n) (by unfold n; positivity) _ _ _
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [point]
  rw [intervalIntegral.integral_add (f := fun t => G t ^ 2) (g := fun t => (2*n)^2 * T t ^ 2)
    ((cG.pow 2).intervalIntegrable_of_Icc sb)
    (((cT.pow 2).const_mul _).intervalIntegrable_of_Icc sb), intervalIntegral.integral_const_mul]
  linear_combination transfer_square sb cT cG win

/-- Keeping the original products introduces a mixed term. This matters
when the even inputs sustain a tie between two nonzero products. -/
theorem raw_products_square (sb : s ≤ b) (cT : ContinuousOn (inflow d l r) (Icc s b))
    (cG : ContinuousOn (transferDrive k d l m r x y p q) (Icc s b))
    (cC : ContinuousOn (fun t => correction (d t) (x t) (m t) (y t) (p t) (q t)) (Icc s b))
    (win : ∀ t ∈ Ioo s b, Window k t d l m r (x t) (y t) (p t) (q t)) :
    let n := (↑(2*k+1 : ℕ) : ℝ)
    let T := inflow d l r
    let G := transferDrive k d l m r x y p q
    let A := transferDecay k
    let C t := correction (d t) (x t) (m t) (y t) (p t) (q t)
    8*n^2 * (∫ t in s..b, (d t * l t)^2 + (d t * r t)^2) + A * T s ^ 2 =
      (∫ t in s..b, (G t - A * T t - C t)^2 + (A^2 + (2*n)^2) * T t ^ 2 -
        2*A*C t*T t) + A * T b ^ 2 := by
  intro n T G A C
  let X t := C t ^ 2 - 2 * G t * C t + (2*n)^2 * T t ^ 2
  have left (t) : 8*n^2 * ((d t * l t)^2 + (d t * r t)^2) = G t ^ 2 + X t := by
    unfold X
    rw [show T t = d t * l t - d t * r t from mul_sub ..,
      show G t = 2*n*(d t * l t + d t * r t) + C t from rfl]
    ring
  have right (t) : (G t - A * T t - C t)^2 + (A^2 + (2*n)^2) * T t ^ 2 - 2*A*C t*T t =
      (G t - A * T t)^2 + A^2 * T t ^ 2 + X t := by unfold X; ring
  have cX : ContinuousOn X (Icc s b) :=
    ((cC.pow 2).sub ((cG.const_mul 2).mul cC)).add ((cT.pow 2).const_mul _)
  have iX := cX.intervalIntegrable_of_Icc sb (μ := volume)
  have iG := (cG.pow 2).intervalIntegrable_of_Icc sb (μ := volume)
  have iD := ((cG.sub (cT.const_mul A)).pow 2).intervalIntegrable_of_Icc sb (μ := volume)
  have iT := ((cT.pow 2).const_mul (A^2)).intervalIntegrable_of_Icc sb (μ := volume)
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [left, right]
  erw [intervalIntegral.integral_add iG iX, intervalIntegral.integral_add (iD.add iT) iX,
    intervalIntegral.integral_add iD iT, intervalIntegral.integral_const_mul]
  simp only [Pi.pow_apply, Pi.sub_apply]
  linear_combination transfer_square sb cT cG win

/-- With zero middle input we can replace the transfer integral by the
middle row identity. A return of m cancels only its own endpoint terms. -/
theorem successive_squares (sb : s ≤ b) (cm : ContinuousOn m (Icc s b))
    (cT : ContinuousOn (inflow d l r) (Icc s b))
    (cG : ContinuousOn (transferDrive k d l m r x y p q) (Icc s b))
    (win : ∀ t ∈ Ioo s b, Window k t d l m r (x t) (y t) (p t) (q t))
    (law : ∀ t ∈ Ioo s b, HasDerivWithinAt m
      (-rate (2*k+1) * m t + inflow d l r t) (Ici t) t) :
    let n := (↑(2*k+1 : ℕ) : ℝ)
    let T := inflow d l r
    let G := transferDrive k d l m r x y p q
    let A := transferDecay k
    let B := A^2 + (2*n)^2
    let Q := rate (2*k+1)
    let C t := correction (d t) (x t) (m t) (y t) (p t) (q t)
    8*n^2 * (∫ t in s..b, (d t * l t + C t/(4*n))^2 + (d t * r t + C t/(4*n))^2) +
      A * T s ^ 2 + B * Q * m s ^ 2 =
      (∫ t in s..b, (G t - A * T t)^2) + B * (∫ t in s..b, (T t - Q * m t)^2) +
        B * Q^2 * (∫ t in s..b, m t ^ 2) + A * T b ^ 2 + B * Q * m b ^ 2 := by
  intro n T G A B Q C
  have mid := middle_square (k := k) sb cm cT (continuousOn_const (c := 0))
    (by simpa only [add_zero] using law)
  simp only [add_zero] at mid
  linear_combination products_square sb cT cG win + B * mid

end
end APulso.Agreement
