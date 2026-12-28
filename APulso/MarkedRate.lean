import APulso.LaunchAcceleration
import APulso.CrosswindLaunch

namespace APulso.Crosswind
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open Toromi.GlobalControl Toromi.Lifetime APulso.Interference APulso.Interference.Cosine Set
open Complex (I)
noncomputable section

def marked (u : State) (t : ℝ) : ℝ :=
  (star ((PeriodicIVP.flow.value u t).val (V 0) 2) *
    (-I * (PeriodicIVP.flow.value u t).val (H 1) 0 *
      (PeriodicIVP.flow.value u t).val target 2)).re

def markedRate (u : State) (t : ℝ) : ℝ :=
  let x := (PeriodicIVP.flow.value u t).val
  let f := vectorField 1 x
  (star (f (V 0) 2) * (-I * x (H 1) 0 * x target 2) +
    star (x (V 0) 2) * (-I * f (H 1) 0 * x target 2 + -I * x (H 1) 0 * f target 2)).re

variable (u : State)

theorem marked_right {t : ℝ} (ht : 0 ≤ t) (live : before (PeriodicIVP.flow.limit u) t) :
    HasDerivWithinAt (marked u) (markedRate u t) (Ici t) t := by
  have q := Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt t
    (Trip.coordinate_right u (V 0) 2 ht live)
  have p := ((Trip.coordinate_right u (H 1) 0 ht live).const_mul (-I)).mul
    (Trip.coordinate_right u target 2 ht live)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (q.mul p)

theorem marked_cont (live : ∀ t, 0 ≤ t → before (PeriodicIVP.flow.limit u) t) :
    ContinuousOn (marked u) (Ici 0) := by
  intro t ht
  have row (k : Lattice) (j : Fin 3) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) j).continuous.comp_continuousOn
      (coefficient_path (PeriodicIVP.flow.value u)
        (PeriodicIVP.flow.continuous3 u (t+1) (by linarith [mem_Ici.mp ht])
          (live _ (by linarith [mem_Ici.mp ht]))) k)
  have q := Complex.conjCLE.continuous.comp_continuousOn (row (V 0) 2)
  have p := ((row (H 1) 0).const_mul (-I)).mul (row target 2)
  have c : ContinuousOn (marked u) (Icc 0 (t+1)) :=
    Complex.reCLM.continuous.comp_continuousOn (q.mul p)
  apply (c t ⟨ht,by linarith⟩).mono_of_mem_nhdsWithin
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith : t < t+1))

theorem marked_first (α : ℂ) (hp : u.val target 2 = 0)
    (hq : u.val (V 0) 2 = α) (hh : u.val (H 1) 0 = 1)
    (fp : vectorField 1 u.val target 2 = -I * α) :
    markedRate u 0 = -‖α‖^2 := by
  simp [markedRate,PeriodicIVP.flow.initial,hp,hq,hh,fp,Complex.sq_norm,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem marked_second (s : Finset Lattice) (off : ∀ p ∉ s, u.val p = 0)
    (α b : ℂ) (hp : u.val target 2 = 0)
    (hq : u.val (V 0) 2 = α) (hh : u.val (H 1) 0 = 1)
    (fp : vectorField 1 u.val target 2 = -I * α)
    (fq : vectorField 1 u.val (V 0) 2 = b * star α)
    (fh : vectorField 1 u.val (H 1) 0 = -1)
    (ap : Trip.acceleration u target s 2 = 3*I*α - 2*I*b*star α) :
    HasDerivWithinAt (markedRate u) (5*‖α‖^2 - 4*(b * star α^2).re) (Ici 0) 0 := by
  have pos := PeriodicIVP.flow.positive u
  have q := Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt 0
    (Trip.coordinate_right u (V 0) 2 le_rfl pos)
  have dq := Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt 0
    (Trip.acceleration_right u (V 0) s off 2)
  have h := (Trip.coordinate_right u (H 1) 0 le_rfl pos).const_mul (-I)
  have dh := (Trip.acceleration_right u (H 1) s off 0).const_mul (-I)
  have p := Trip.coordinate_right u target 2 le_rfl pos
  have dp := Trip.acceleration_right u target s off 2
  have rate := (dq.mul (h.mul p)).add (q.mul ((dh.mul p).add (h.mul dp)))
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 0 rate).congr_deriv
  rw [show (star α)^2 = star α * star α from pow_two _]
  simp [PeriodicIVP.flow.initial,hp,hq,hh,fp,fq,fh,ap,Complex.sq_norm,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

end
end APulso.Crosswind
