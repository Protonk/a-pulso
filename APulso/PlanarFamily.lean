import APulso.PlanarCoast
import APulso.CarryReflection
import APulso.MarkedRate
import APulso.FourierFlip

/-! Relative observations in one planar motion. The whole horizontal
flow evolves. Only its independence of the vertical launch is used. -/

namespace APulso.Crosswind
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability Toromi.Lifetime
open APulso.Interference APulso.Interference.Cosine APulso.FourierFlip APulso.Brocot
open Complex (I)
open scoped InnerProductSpace
noncomputable section

/-- Additive labels for vertical velocities over a common planar datum. -/
structure Family where
  launch : ℂ → State
  planar : Planar (launch 0).val
  vert : ∀ x, Vertical ((launch x).val - (launch 0).val)
  add : ∀ x y, (launch (x+y)).val = (launch x).val + (launch y).val - (launch 0).val

namespace Family
variable (F : Family)

abbrev run (α : ℂ) (t : ℝ) := (PeriodicIVP.flow.value (F.launch α) t).val
abbrev effect (α : ℂ) := marked (F.launch α)

theorem increment (x d : ℂ) :
    (F.launch (x+d)).val - (F.launch x).val = (F.launch d).val - (F.launch 0).val := by
  rw [F.add]; abel

theorem global (α : ℂ) : 0 < observable (F.launch α) := by
  apply observable_pos_of_planar F.planar
  · exact (observable_pos_iff_global _).mpr F.planar.global
  · exact F.vert α

variable (α : ℂ) {t : ℝ}

theorem live (ht : 0 ≤ t) : t ∈ (flowPrefix (F.launch α)).attained :=
  (exactWeight _).global_of_pos (F.global α) t ht

theorem base (ht : 0 ≤ t) : Planar (PeriodicIVP.flow.value (F.launch 0) t).val :=
  F.planar.coast (F.live 0 ht) t (Set.right_mem_Icc.mpr ht)

theorem vertical (ht : 0 ≤ t) :
    Vertical ((PeriodicIVP.flow.value (F.launch α) t).val -
      (PeriodicIVP.flow.value (F.launch 0) t).val) := by
  have plane := F.planar.coast (F.live 0 ht)
  exact (Arc.of_coast (F.live α ht)).vertical_difference (Arc.of_coast (F.live 0 ht))
    (fun x hx => (plane x hx).plane)
    (fun _ _ => by rw [sub_zero]; exact Vertical.zero)
    (by rw [PeriodicIVP.flow.initial,PeriodicIVP.flow.initial]; exact F.vert α)
    t (Set.right_mem_Icc.mpr ht)

private theorem reflect (x y : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (PeriodicIVP.flow.value (F.launch y) t).val =
    (PeriodicIVP.flow.value (F.launch ((x+y)/2)) t).val -
    ((PeriodicIVP.flow.value (F.launch x) t).val -
      (PeriodicIVP.flow.value (F.launch ((x+y)/2)) t).val) := by
  let c := (x+y)/2
  have init : (F.launch y).val = (F.launch c).val - ((F.launch x).val - (F.launch c).val) := by
    have h := F.add c c
    rw [show c+c = x+y by unfold c; ring,F.add x y] at h
    rw [sub_sub_eq_add_sub]
    exact eq_sub_of_add_eq (by rw [add_comm]; exact sub_left_inj.mp h)
  have arc := (Arc.of_coast (F.live x ht)).mirror_vertical (Arc.of_coast (F.live c ht))
    (by
      intro r hr k hk
      exact sub_eq_zero.mp ((F.vertical c hr.1).plane k hk) |>.trans ((F.base hr.1).plane k hk))
    (by
      intro r hr
      simpa only [sub_sub_sub_cancel_right] using (F.vertical x hr.1).sub (F.vertical c hr.1))
  simp only [neg_zero] at arc
  have eq := Arc.unique (Arc.of_coast (F.live y ht)) arc (by
    simp only [PeriodicIVP.flow.initial]
    exact Subtype.ext init)
  exact congrArg Subtype.val (eq (Set.right_mem_Icc.mpr ht))

theorem coast_add (α β : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (PeriodicIVP.flow.value (F.launch (α+β)) t).val =
    (PeriodicIVP.flow.value (F.launch α) t).val + (PeriodicIVP.flow.value (F.launch β) t).val -
    (PeriodicIVP.flow.value (F.launch 0) t).val := by
  have h := F.reflect (α+β) 0 ht
  rw [add_zero] at h
  rw [h,F.reflect α β ht]
  abel

def incomingWork (α : ℂ) (t : ℝ) :=
  orderedWork (PeriodicIVP.flow.value (F.launch α) t) (V 0) target

theorem part (α : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    F.incomingWork α t = F.incomingWork 0 t + F.effect α t := by
  have x (k : Lattice) : F.run α t k 0 = F.run 0 t k 0 :=
    sub_eq_zero.mp ((F.vertical α ht).first k)
  have y (k : Lattice) : F.run α t k 1 = F.run 0 t k 1 :=
    sub_eq_zero.mp ((F.vertical α ht).second k)
  have z (k : Lattice) : F.run 0 t k 2 = 0 := (F.base ht).flat k
  have orth : F.run 0 t (H 1) 1 = 0 := by
    have h := (PeriodicIVP.flow.value (F.launch 0) t).property.1.2.2 (H 1)
    simpa [H,freq,PiLp.inner_apply,Fin.sum_univ_three,Matrix.cons_val_two,run] using h
  rw [incomingWork,incomingWork,orderedWork_eq,orderedWork_eq,effect,marked,Sobolev.work,Sobolev.work,
    show V 0 - target = H 1 from rfl]
  change (-Complex.I * inner ℂ (freq target) (F.run α t (H 1)) *
      inner ℂ (F.run α t (V 0)) (F.run α t target)).re =
    (-Complex.I * inner ℂ (freq target) (F.run 0 t (H 1)) *
      inner ℂ (F.run 0 t (V 0)) (F.run 0 t target)).re + _
  have freqT : freq target = WithLp.toLp 2 (![1,-1,0] : Fin 3 → ℂ) := by
    norm_num [target,freq]
  simp [freqT,PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,Matrix.cons_val_two,
    x,y,z,orth,Complex.mul_re,Complex.mul_im]
  ring


/-- The vertical responses add along the actual planar motion. -/
theorem z_add (x y : ℂ) (ht : 0 ≤ t) (k : Lattice) :
    F.run (x+y) t k 2 = F.run x t k 2 + F.run y t k 2 := by
  have eq : F.run (x+y) t = F.run x t + F.run y t - F.run 0 t := F.coast_add x y ht
  have z : F.run 0 t k 2 = 0 := (F.base ht).flat k
  rw [eq,Pi.sub_apply,PiLp.sub_apply,z,sub_zero]
  rfl

theorem horizontal (ht : 0 ≤ t) :
    F.run α t (H 1) 0 = F.run 0 t (H 1) 0 :=
  sub_eq_zero.mp ((F.vertical α ht).first _)

theorem formula (ht : 0 ≤ t) :
    F.effect α t = (star (F.run α t (V 0) 2) *
      (-I * F.run 0 t (H 1) 0 * F.run α t target 2)).re := by
  rw [← F.horizontal α ht]
  rfl

/-- Pair the kick with the difference of the two backgrounds, once
at the receiving row and once at the transported row. -/
def mixed (d z : ℂ) (t : ℝ) : ℝ :=
  (star (F.run d t (V 0) 2) * (-I * F.run 0 t (H 1) 0 * F.run z t target 2) +
   star (F.run z t (V 0) 2) * (-I * F.run 0 t (H 1) 0 * F.run d t target 2)).re

theorem change (d x y : ℂ) (ht : 0 ≤ t) :
    (F.effect (d+x) t - F.effect (d+y) t) - (F.effect x t - F.effect y t) =
    F.mixed d (x-y) t := by
  have sub (k) : F.run (x-y) t k 2 = F.run x t k 2 - F.run y t k 2 := by
    rw [eq_sub_iff_add_eq,← F.z_add _ _ ht,sub_add_cancel]
  simp only [F.formula _ ht,mixed,F.z_add _ _ ht,sub,star_add,star_sub,
    mul_add,mul_sub,add_mul,sub_mul,Complex.add_re,Complex.sub_re]
  ring

theorem work_iff (d x y : ℂ) (ht : 0 ≤ t) :
    F.incomingWork (d+x) t - F.incomingWork (d+y) t =
      F.incomingWork x t - F.incomingWork y t ↔ F.mixed d (x-y) t = 0 := by
  rw [← F.change d x y ht,sub_eq_zero]
  rw [F.part (d+x) ht,F.part (d+y) ht,F.part x ht,F.part y ht,
    add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]

/-- The reflection fixing the kick fixes its phases on the observed rows. -/
theorem real_axis (x : ℂ) (d : Fixed 2 2 (F.launch x)) (ht : 0 ≤ t) :
    let u := (PeriodicIVP.flow.value (F.launch x) t).val
    (u (V 0) 2).im = 0 ∧ (u target 2).re = 0 ∧ (u (H 1) 0).im = 0 := by
  have h := FourierFlip.coast 2 2 d ht (F.live _ ht).2
  intro u
  have r := congrArg (fun v : CVec => (v 2).im) (h (V 0))
  have s := congrArg (fun v : CVec => (v 2).re) (h target)
  have b := congrArg (fun v : CVec => (v 0).im) (h (H 1))
  norm_num [phase,conjVec,Complex.I_sq,V,H,target] at r s b
  simp only [u,V,H,target]
  exact ⟨by linarith,by linarith,by linarith⟩

/-- The second reflection exchanges the two restrictions on the vertical rows. -/
theorem imag_axis (x : ℂ) (d : Fixed 0 2 (F.launch x)) (ht : 0 ≤ t) :
    let u := (PeriodicIVP.flow.value (F.launch x) t).val
    (u (V 0) 2).re = 0 ∧ (u target 2).im = 0 := by
  have h := FourierFlip.coast 0 2 d ht (F.live _ ht).2
  intro u
  have r := congrArg (fun v : CVec => (v 2).re) (h (V 0))
  have s := congrArg (fun v : CVec => (v 2).im) (h target)
  norm_num [phase,conjVec,Complex.I_sq,V,target,zpow_neg] at r s
  simp only [u,V,target]
  exact ⟨by linarith,by linarith⟩

theorem split_effect (x y : ℂ) (fx : Fixed 2 2 (F.launch x)) (fy : Fixed 0 2 (F.launch y))
    (ht : 0 ≤ t) : F.effect (x+y) t = F.effect x t + F.effect y t := by
  obtain ⟨h₁,h₂,h₃⟩ := F.real_axis x fx ht
  obtain ⟨g₁,g₂⟩ := F.imag_axis y fy ht
  change (F.run x t (V 0) 2).im = 0 at h₁
  change (F.run x t target 2).re = 0 at h₂
  change (F.run x t (H 1) 0).im = 0 at h₃
  change (F.run y t (V 0) 2).re = 0 at g₁
  change (F.run y t target 2).im = 0 at g₂
  rw [F.horizontal x ht] at h₃
  simp only [F.formula _ ht,F.z_add _ _ ht]
  simp [Complex.mul_re,Complex.mul_im,h₁,h₂,h₃,g₁,g₂]
  ring

end Family
end
end APulso.Crosswind
