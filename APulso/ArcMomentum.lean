import APulso.ArcOrders
import APulso.RowConvection
import APulso.RowSymbols
import Toromi.TorusMomentum

/-! In §1.28.3 the induction starts from uniform spatial orders.
At each time order the equation supplies one more derivative. Summing
the first derivatives recovers physical momentum through both endpoints. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.TorusSeries Set
noncomputable section

variable {s H t : ℝ}

theorem Rows.field {v : ℝ → Coeffs} {n : ℕ} (h : Rows (Icc s H) n v) :
    Rows (Icc s H) n (fun r => vectorField 1 (v r)) := by
  have e : (fun r => vectorField 1 (v r)) =
      (fun r => PeriodicStability.laplacian (v r) + bilinear (v r) (v r)) := by
    funext r k
    simp only [vectorField, one_smul, Pi.add_apply]
  rw [e]
  exact h.lap.add (h.raw h).project

theorem Rows.component_sum {v : ℝ → Coeffs} (h : Rows (Icc s H) 0 v)
    (ht : t ∈ Icc s H) (j : Fin 3) : Summable (fun k => ‖v t k j‖) := by
  obtain ⟨_,sm,cap⟩ := (h.component j).rapid.majorant 0
  simp only [pow_zero, one_mul] at cap
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (cap t ht) sm

/-- Take a derivative of the synthesized field without assuming the
equation. The converse can then identify the derivative by momentum. -/
theorem Rows.velocity_derivative {v w : ℝ → Coeffs} (hv : Rows (Icc s H) 0 v)
    (hw : Rows (Icc s H) 0 w)
    (d : ∀ t ∈ Icc s H, ∀ k, HasDerivWithinAt (fun r => v r k) (w t k) (Icc s H) t)
    (ht : t ∈ Icc s H) (j : Fin 3) (x : Point) :
    HasDerivWithinAt (fun r => velocity (v r) j x) (velocity (w t) j x) (Icc s H) t := by
  obtain ⟨b,sb,hb⟩ := (hw.component j).rapid.majorant 0
  simp only [pow_zero, one_mul] at hb
  refine closed_hasDeriv_tsum (f := fun k r => character k x * v r k j)
    (g := fun k r => character k x * w r k j) sb ?_ ?_
    (fun _ hr => absolute (hv.component_sum hr j) x) ht
  · intro k r hr
    let ev := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) j
    exact (ev.hasFDerivAt.comp_hasDerivWithinAt r (d r hr k)).const_mul (character k x)
  · intro k r hr
    rw [norm_mul, unit, one_mul]
    exact hb r hr k

/-- Identify the spatial expression independently of the time equation. -/
theorem Rows.velocity_rhs {u : ℝ → State} {f : ℝ → Coeffs}
    (hu : Rows (Icc s H) 0 (fun r => (u r).val)) (hf : Rows (Icc s H) 0 f)
    (ht : t ∈ Icc s H) (j : Fin 3) (x : Point) :
    let a := (u t).val
    velocity (vectorField 1 a + f t) j x =
      (∑ i, dx i (dx i (velocity a j)) x) - (∑ i, velocity a i x * dx i (velocity a j) x) -
        dx j (series (TorusPressure.pressure a)) x + velocity (f t) j x := by
  dsimp only
  rw [← TorusMomentum.spatial_rhs (u t).property.1 (u t).property.2 j x]
  exact TorusCalculus.series_add (hu.field.component_sum ht j) (hf.component_sum ht j) x

variable {u : ℝ → State} {f : ℝ → Coeffs} (arc : Arc u f s H)
  (initial : ∀ n : ℕ, ∃ C : ℝ, ∀ k, length k ^ n * ‖(u s).val k‖ ≤ C)
  (force : ∀ n, Rows (Icc s H) n f)
include arc initial force

private theorem Arc.order_zero : Rows (Icc s H) 0 (fun r => (u r).val) :=
  ⟨arc.rapid_rows initial (force 0).rapid, arc.row_continuous⟩

/-- Continuity of the right hand side determines the derivative relative
to the closed interval, even at the date where the arc equation stops. -/
theorem Arc.rhs_derivative (ht : t ∈ Icc s H) (k : Lattice) :
    HasDerivWithinAt (fun r => (u r).val k)
      (vectorField 1 (u t).val k + f t k) (Icc s H) t :=
  closed_derivative (arc.row_continuous k)
    (((arc.order_zero initial force).field.add (force 0)).cont k)
    (fun r hr => arc.equation r hr k) t ht

/-- Every time derivative has every spatial order uniformly on the attained
interval. No time differentiability of the arc was assumed at its last date. -/
theorem Arc.orders : ∀ n, Rows (Icc s H) n (fun r => (u r).val) := by
  intro n
  induction n with
  | zero => exact arc.order_zero initial force
  | succ n ih =>
    exact ⟨ih.rapid, _, ih.field.add (force n), fun _ ht => arc.rhs_derivative initial force ht⟩

/-- With prescribed projected force, the synthesized velocity satisfies
the physical momentum equation with the periodic mean-zero pressure. -/
theorem Arc.momentum (ht : t ∈ Icc s H) (j : Fin 3) (x : Point) :
    let a := (u t).val
    HasDerivWithinAt (fun r => velocity (u r).val j x)
      ((∑ i, dx i (dx i (velocity a j)) x) - (∑ i, velocity a i x * dx i (velocity a j) x) -
        dx j (series (TorusPressure.pressure a)) x + velocity (f t) j x) (Icc s H) t := by
  have hu := arc.order_zero initial force
  exact (hu.velocity_derivative (hu.field.add (force 0))
    (fun _ hr => arc.rhs_derivative initial force hr) ht j x).congr_deriv
      (hu.velocity_rhs (force 0) ht j x)

end
end APulso
