import APulso.CommonKick
import APulso.ThreeTables

namespace APulso.Interference.Cosine.Profile.Products
open ThreeRows
noncomputable section
variable {m N : ℕ} {w u v z : LaunchData m}

private theorem turn_table (u w : LaunchData m) (t : ℝ) :
    gram (u + kickTurn w t) = gram u + t • cross u (kickTurn w 1) + t^2 • gram w := by
  funext i j
  simp [gram,cross,kickTurn,bracket,Complex.mul_re,Complex.mul_im]
  ring

/-- Three distinct tables on one record sample a quadratic in the turn parameter.
The leading coefficient must vanish on that record's observation map. -/
theorem measure_kick_zero (hw : w (front 0) ≠ 0) (i : Fin (m+1))
    (hi : bracket (w (front i)) (Complex.I * w (front 0)) ≠ 0)
    (uv : gram u ≠ gram v) (uz : gram u ≠ gram z) (vz : gram v ≠ gram z)
    (hv : cross w (v-u) = 0) (hz : cross w (z-u) = 0)
    (rv : measure m N (gram v) = measure m N (gram u))
    (rz : measure m N (gram z) = measure m N (gram u)) :
    measure m N (gram w) = 0 := by
  obtain ⟨s,hs⟩ := (cross_iff_turn hw i hi).mp hv
  obtain ⟨t,ht⟩ := (cross_iff_turn hw i hi).mp hz
  rw [sub_eq_iff_eq_add'] at hs ht
  subst v z
  have sn : s ≠ 0 := by
    rintro rfl
    apply uv
    rw [turn_table]
    simp
  have tn : t ≠ 0 := by
    rintro rfl
    apply uz
    rw [turn_table]
    simp
  have st : s - t ≠ 0 := sub_ne_zero.mpr (fun e => vz (by rw [e]))
  rw [turn_table,map_add,map_add,map_smul,map_smul] at rv rz
  funext j
  have a := congrFun rv j
  have b := congrFun rz j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at a b
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero sn tn) st)
  rw [Pi.zero_apply,mul_zero]
  linear_combination t * a - s * b

/-- Even with a transverse kick, the two endpoints can use four real rows. -/
theorem full_pair_exists : ∃ w u v : LaunchData 3,
    w (front 0) ≠ 0 ∧ bracket (w (front 1)) (Complex.I * w (front 0)) ≠ 0 ∧
    cross w (v-u) = 0 ∧ ¬ BelowFour (gram v - gram u) := by
  let w : LaunchData 3 := ![1,Complex.I,0,0,0,0,0]
  let u : LaunchData 3 := ![0,0,1,Complex.I,0,0,0]
  let v := u + kickTurn w 1
  have hw : w (front 0) ≠ 0 := one_ne_zero
  have hi : bracket (w (front 1)) (Complex.I * w (front 0)) ≠ 0 := by
    change bracket Complex.I (Complex.I * 1) ≠ 0
    simp [bracket]
  refine ⟨w,u,v,hw,hi,(cross_iff_turn hw 1 hi).mpr ⟨1,by simp [v]⟩,?_⟩
  intro h
  have d := h id front
  have e : (Matrix.of fun i j : Fin 4 => (gram v - gram u) i (front j)) =
      !![1,0,0,1; 0,1,-1,0; 0,-1,0,0; 1,0,0,0] := by
    have ev : v = ![Complex.I,-1,1,Complex.I,0,0,0] := by
      funext j
      simp only [v,Pi.add_apply,kickTurn]; fin_cases j <;> simp [u,w,Matrix.cons_val_two,Matrix.cons_val_three]
    rw [ev]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [u,gram,bracket,front,Complex.mul_re,Complex.mul_im,
        Matrix.cons_val_two,Matrix.cons_val_three]
  simp only [id_eq] at d
  rw [e] at d
  let B : Matrix (Fin 4) (Fin 4) ℝ := !![0,0,0,1; 0,0,-1,0; 0,-1,-1,0; 1,0,0,-1]
  have inv : (!![1,0,0,1; 0,1,-1,0; 0,-1,0,0; 1,0,0,0] : Matrix (Fin 4) (Fin 4) ℝ) * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply,
        Matrix.cons_val_two,Matrix.cons_val_three]
  apply_fun Matrix.det at inv
  rw [Matrix.det_mul,d,zero_mul,Matrix.det_one] at inv
  exact zero_ne_one inv

end
end APulso.Interference.Cosine.Profile.Products
