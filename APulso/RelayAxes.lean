import APulso.RelayFamily
import APulso.VerticalScale

/-! On a real seed the two axis readings determine the response to
every vertical amplitude throughout the common coast. -/

namespace APulso.Crosswind.Relay
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open APulso.Interference APulso.Interference.Cosine Complex
noncomputable section
variable (α b : ℂ)

theorem launch_scale (c : ℝ) :
    (launch (c*α) b).val - (launch 0 b).val =
      c • ((launch α b).val - (launch 0 b).val) := by
  ext k j
  simp only [Pi.sub_apply,Pi.smul_apply,at_key,add_sub_add_right_eq_sub,
    Launch.raw,Profile.launch,profile]
  split_ifs <;> fin_cases j <;>
    simp [Z,Complex.real_smul,Matrix.cons_val_two] <;> ring

theorem z_scale (c : ℝ) {t : ℝ} (ht : 0 ≤ t) (k : Lattice) :
    (family b).run (c*α) t k 2 = c * (family b).run α t k 2 := by
  have start : launch (c*α) b = verticalScale (launch 0 b) (launch α b) c := by
    apply Subtype.ext
    exact sub_left_injective ((launch_scale α b c).trans (verticalScale_diff _ _ _).symm)
  have arc := (Arc.of_coast ((family b).live 0 ht)).vertical_scale
    (Arc.of_coast ((family b).live α ht)) (fun _ h => (family b).base h.1)
    (fun _ h => (family b).vertical α h.1) c
  simp only [smul_zero] at arc
  have eq := Arc.unique (Arc.of_coast ((family b).live (c*α) ht)) arc
    (by simp only [PeriodicIVP.flow.initial]; exact start)
  have h := congrArg Subtype.val (eq (Set.right_mem_Icc.mpr ht))
  have diff : (family b).run (c*α) t - (family b).run 0 t =
      c • ((family b).run α t - (family b).run 0 t) :=
    (congrArg (fun x => x - (family b).run 0 t) h).trans (verticalScale_diff _ _ _)
  have v := congrArg (fun x : Coeffs => x k 2) diff
  have zero : (family b).run 0 t k 2 = 0 := ((family b).base ht).flat k
  simpa only [Pi.sub_apply,Pi.smul_apply,PiLp.smul_apply,PiLp.sub_apply,zero,
    sub_zero,Complex.real_smul] using v

theorem scale (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    marked (launch (c*α) b) t = c^2 * marked (launch α b) t := by
  change (family b).effect (c*α) t = c^2 * (family b).effect α t
  rw [(family b).formula _ ht,(family b).formula _ ht,z_scale α b c ht,z_scale α b c ht]
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem axes (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    marked (launch α x) t = α.re^2 * marked (launch 1 x) t +
      α.im^2 * marked (launch I x) t := by
  have a := (family x).split_effect α.re (α.im*I) (symmetries α.re x).1 (symmetries α.im x).2 ht
  change marked (launch (α.re+α.im*I) x) t =
    marked (launch α.re x) t + marked (launch (α.im*I) x) t at a
  rw [Complex.re_add_im] at a
  rw [a,scale I _ α.im ht]
  have h := scale 1 x α.re ht
  rw [mul_one] at h
  rw [h]

end
end APulso.Crosswind.Relay
