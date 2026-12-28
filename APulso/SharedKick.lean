import APulso.KickRank
import APulso.LineRecord

/-! If three distinct launch tables on one record survive the same
centre-changing kick on that record, a nonzero table of rank at most
two is lost. The low-rank direction need not be the kick itself. -/

namespace APulso.Interference.Cosine.Profile.Products
open ThreeRows
noncomputable section
variable {m N : ℕ} {w u v z : LaunchData m}

private theorem two_terms {g : Table m} (a b : Fin (m+1) → ℝ)
    (x y : Fin (2*m+1) → ℝ) (eq : ∀ i j, g i j = a i * x j + b i * y j) :
    BelowThree g := by
  intro r c
  simp only [Matrix.det_fin_three,Matrix.of_apply,eq]
  ring

private theorem parallel {x y : ℂ} (hx : x ≠ 0)
    (h : bracket y (Complex.I * x) = 0) : ∃ t : ℝ, y = t * x := by
  have ne := mul_ne_zero Complex.I_ne_zero hx
  obtain ⟨t,ht⟩ := perp_multiple (y := y) ne (by
    simp [bracket,Complex.mul_re,Complex.mul_im] at h ⊢
    linarith)
  refine ⟨-t,?_⟩
  rw [ht,← mul_assoc, mul_assoc _ Complex.I Complex.I,Complex.I_mul_I]
  simp

private theorem mixed {j : Fin (2*m+1)}
    (hw : w (front 0) ≠ 0)
    (hj : bracket (w j) (Complex.I * w (front 0)) ≠ 0)
    (hv : cross w (v-u) = 0) :
    ∃ (s : ℝ) (b : Fin (2*m+1) → ℝ),
      (∀ i, v (front i) - u (front i) = s * Complex.I * w (front i)) ∧
      (∀ k, v k - u k = b k * Complex.I * w (front 0) + s * Complex.I * w k) := by
  obtain ⟨s,e,d,_,h0,h⟩ := (cross_iff_residual hw).mp hv
  choose b hb using fun k => perp_multiple hw (h0 k)
  have t (k) := congrFun d k
  refine ⟨s,b,fun i => ?_,fun k => by simpa only [Pi.sub_apply,Pi.add_apply,kickTurn,hb] using t k⟩
  have z : b (front i) * bracket (w j) (Complex.I * w (front 0)) = 0 := by
    have a := (h i j).2
    rw [hb] at a
    simp only [bracket,Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,
      Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im] at a ⊢
    linear_combination a
  simpa [hb,(mul_eq_zero.mp z).resolve_right hj,kickTurn] using t (front i)

private theorem diff_gram (u v : LaunchData m) (i j) :
    (gram v - gram u) i j = bracket (u (front i)) (v j-u j) +
      bracket (v (front i)-u (front i)) (v j) := by
  simp [gram,bracket,Complex.mul_re]
  ring

private theorem cancel_turn {j : Fin (2*m+1)} (hw : w (front 0) ≠ 0)
    (hj : bracket (w j) (Complex.I * w (front 0)) ≠ 0)
    (line : ∀ i, bracket (w (front i)) (Complex.I * w (front 0)) = 0)
    (hv : cross w (v-u) = 0) (hz : cross w (z-u) = 0) :
    ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧
      BelowThree (x • (gram v - gram u) + y • (gram z - gram u)) := by
  choose a ha using fun i => parallel hw (line i)
  obtain ⟨s,b,vs,vd⟩ := mixed hw hj hv
  obtain ⟨t,c,zt,zd⟩ := mixed hw hj hz
  obtain ⟨x,y,ne,zero⟩ : ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ x*s+y*t=0 := by
    by_cases sn : s = 0
    · exact ⟨1,0,Or.inl one_ne_zero,by simp [sn]⟩
    exact ⟨t,-s,Or.inr (neg_ne_zero.mpr sn),by ring⟩
  refine ⟨x,y,ne,two_terms (fun i => bracket (u (front i)) (Complex.I * w (front 0))) a
    (fun k => x*b k+y*c k)
    (fun k => x*s*bracket (Complex.I * w (front 0)) (v k) +
      y*t*bracket (Complex.I * w (front 0)) (z k)) ?_⟩
  intro i k
  change x * (gram v - gram u) i k + y * (gram z - gram u) i k = _
  rw [diff_gram,diff_gram,vs,vd,zt,zd,ha i]
  have aux := congrArg (fun r => r * bracket (u (front i)) (Complex.I * w k)) zero
  simp only [bracket,Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,
    Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im] at aux ⊢
  linear_combination aux

/-- The first three tables are distinct and share a record. One kick
keeps their differences and preserves that record at even one label.
Assume it moves that table and changes the central coefficient. -/
theorem shared_kick (hw : w (front 0) ≠ 0) (move : gram (u+w) ≠ gram u)
    (uv : gram u ≠ gram v) (uz : gram u ≠ gram z) (vz : gram v ≠ gram z)
    (hv : cross w (v-u) = 0) (hz : cross w (z-u) = 0)
    (rv : readings N v = readings N u) (rz : readings N z = readings N u)
    (ru : readings N (u+w) = readings N u) :
    ∃ g : Table m, g ≠ 0 ∧ Symmetric g ∧ measure m N g = 0 ∧ BelowThree g := by
  have launch (x : LaunchData m) : LaunchTable (gram x) := launchTable_iff.mpr ⟨x,rfl⟩
  have sym (x : LaunchData m) : Symmetric (gram x - gram u) := by
    intro i k
    simp only [Pi.sub_apply,(launch x).1 i k,(launch u).1 i k]
  unfold readings at *
  by_cases line : ∀ i, bracket (w (front i)) (Complex.I * w (front 0)) = 0
  · by_cases all : ∀ j, bracket (w j) (Complex.I * w (front 0)) = 0
    · choose a ha using fun j => parallel hw (all j)
      refine ⟨_,sub_ne_zero.mpr move,sym _,by rw [map_sub,ru,sub_self],?_⟩
      apply two_terms (fun i => bracket (u (front i)) (w (front 0))) (fun i => a (front i))
        a (fun j => bracket (w (front 0)) ((u+w) j))
      intro i j
      rw [diff_gram,Pi.add_apply,Pi.add_apply,add_sub_cancel_left,add_sub_cancel_left]
      rw [ha j,ha (front i)]
      simp [bracket,Complex.mul_re,Complex.mul_im]
      ring
    push Not at all
    obtain ⟨j,hj⟩ := all
    obtain ⟨x,y,ne,small⟩ := cancel_turn hw hj line hv hz
    by_cases eq : x • (gram v - gram u) + y • (gram z - gram u) = 0
    · have xn : x ≠ 0 := by
        intro hx
        rw [hx,zero_smul,zero_add] at eq
        exact (smul_ne_zero (ne.resolve_left (not_not.mpr hx)) (sub_ne_zero.mpr uz.symm)) eq
      have rel : gram v - gram u = (x⁻¹ * -y) • (gram z - gram u) := by
        rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_left eq,inv_smul_smul₀ xn]
      have a : x⁻¹ * -y ≠ 0 := fun h => uv.symm (sub_eq_zero.mp (by rw [rel,h,zero_smul]))
      have b : x⁻¹ * -y ≠ 1 := fun h => vz (sub_left_injective
        (show gram v - gram u = gram z - gram u by rw [rel,h,one_smul]))
      exact ⟨_,sub_ne_zero.mpr uz.symm,sym _,by rw [map_sub,rz,sub_self],belowThree_of_line a b rel⟩
    refine ⟨_,eq,?_,by rw [map_add,map_smul,map_smul,map_sub,map_sub,rv,rz,sub_self,
      smul_zero,smul_zero,zero_add],small⟩
    intro i k
    change x * (gram v - gram u) i (front k) + y * (gram z - gram u) i (front k) = _
    rw [sym v i k,sym z i k]
    rfl
  push Not at line
  obtain ⟨i,hi⟩ := line
  refine ⟨gram w,?_,(launch w).1,measure_kick_zero hw i hi uv uz vz hv hz rv rz,(launch w).2.1⟩
  intro zero
  have e : bracket (w (front 0)) (w (front 0)) = 0 := congrFun (congrFun zero 0) (front 0)
  simp only [bracket,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re] at e
  exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)) e

end
end APulso.Interference.Cosine.Profile.Products
