import APulso.CancellationInside
import APulso.CancellationMix

/-! Any finite number of reversals fits immediately to the right of a
prescribed point. The lower values there stay fixed throughout the construction. -/

namespace APulso.Agreement
open Set Filter
open scoped Topology

variable {t H U R : ℝ}

/-- A sufficiently small positive multiple preserves finitely many strict signs. -/
private theorem keep_signs (a c : ℕ → ℝ → ℝ) (n m : ℕ) (x : ℕ → ℝ)
    (old : ∀ i ≤ m, 0 < (-1:ℝ)^i * R * reversed a n (x i)) :
    ∃ ε > (0:ℝ), ∀ i ≤ m,
      0 < (-1:ℝ)^i * R * reversed (fun j y => a j y + ε * c j y) n (x i) := by
  have keep : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i ∈ Iic m,
      0 < (-1:ℝ)^i * R * reversed (fun j y => a j y + ε * c j y) n (x i) := by
    refine (eventually_all_finite (finite_Iic m)).mpr fun i hi => ?_
    let f (ε : ℝ) := (-1:ℝ)^i * R * reversed (fun j y => a j y + ε * c j y) n (x i)
    have hf : Continuous f := by unfold f reversed; fun_prop
    have h0 : 0 < f 0 := by simpa [f, reversed] using old i hi
    exact hf.continuousWithinAt.eventually (lt_mem_nhds h0)
  exact ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and keep).exists

/-- On one unforced arc, prescribe every row below n+1, first nonzero
order k at row n+1 and its sign, together with m successive reversals
inside (t,U). The m+1 samples are strictly increasing. -/
theorem coast_turns (n m k : ℕ) (b : ℕ → ℝ) (hR : R ≠ 0)
    (ht : t ∈ Ico 0 H) (hu : U ∈ Ioc t H) :
    ∃ (a : ℕ → ℝ → ℝ) (x : ℕ → ℝ), OnCoast a (n+(k+m)+1) H ∧
      (∀ j ≤ n, a j t = b j) ∧ (∀ j < k, jet j (reversed a (n+1)) t = 0) ∧
      0 < R * jet k (reversed a (n+1)) t ∧ (∀ i < m, x i < x (i+1)) ∧
      ∀ i ≤ m, x i ∈ Ioo t U ∧ 0 < (-1:ℝ)^i * R * reversed a (n+1) (x i) := by
  induction m generalizing k R with
  | zero =>
    obtain ⟨a,ha,lo,hz,r,pos⟩ := coast_departure n k b hR ht
    obtain ⟨y,hy,sign⟩ := ((show ∀ᶠ y in 𝓝[>] t, y ∈ Ioo t U from Ioo_mem_nhdsGT hu.1).and pos).exists
    refine ⟨a,fun _ => y,ha,lo,hz,?_,by simp,?_⟩
    · rw [r]
      exact mul_self_pos.mpr hR
    · simpa using And.intro hy sign
  | succ m ih =>
    obtain ⟨a,x,ha,lo,hz,_,order,old⟩ := ih (k+1) (neg_ne_zero.mpr hR)
    obtain ⟨c,hc,lc,cz,cr,_⟩ := coast_departure n k 0 hR ht
    obtain ⟨ε,he,keep⟩ := keep_signs a c (n+1) m x (R := -R) fun i hi => (old i hi).2
    let w (j : ℕ) (y : ℝ) := a j y + ε * c j y
    have hw : OnCoast w (n+(k+(m+1))+1) H := by
      rw [show k+(m+1) = k+1+m by omega]
      exact ha.add_scaled hc (by omega) ε (ht.1.trans ht.2.le)
    have quiet (j) (hj : j < k) : jet j (reversed w (n+1)) t = 0 := by
      unfold w
      rw [ha.add_scaled_jet hc ε n j ht, hz j (by omega), cz j hj]
      ring
    have hit : jet k (reversed w (n+1)) t = ε * R := by
      unfold w
      rw [ha.add_scaled_jet hc ε n k ht, hz k (by omega), cr, zero_add]
    have pos := right_sign (g := fun j => jet j (reversed w (n+1))) ht
      (fun j _ => hw.law.predict_jet_cont (fun i => (hw.cont i).mono Ico_subset_Icc_self) n j)
      (fun j _ _ hy => hw.law.predict_jet n j hy) quiet (hit ▸ mul_ne_zero he.ne' hR)
    have near : ∀ᶠ y in 𝓝[>] t, y ∈ Ioo t (x 0) := Ioo_mem_nhdsGT (old 0 (by omega)).1.1
    obtain ⟨y,hy,sign⟩ := (near.and pos).exists
    let z : ℕ → ℝ | 0 => y | i+1 => x i
    refine ⟨w,z,hw,?_,quiet,?_,?_,?_⟩
    · intro j hj
      simp [w,lo j hj,lc j hj]
    · rw [hit, mul_left_comm]
      exact mul_pos he (mul_self_pos.mpr hR)
    · intro i hi
      cases i with
      | zero => exact hy.2
      | succ i => exact order i (by omega)
    · intro i hi
      cases i with
      | zero =>
        have hs := sign 0 (by omega)
        rw [hit, mul_assoc] at hs
        refine ⟨⟨hy.1,hy.2.trans (old 0 (by omega)).1.2⟩,?_⟩
        rw [pow_zero, one_mul]
        exact pos_of_mul_pos_right hs he.le
      | succ i =>
        refine ⟨(old i (by omega)).1,?_⟩
        rw [pow_succ, mul_assoc _ (-1:ℝ) R, neg_one_mul]
        exact keep i (by omega)

end APulso.Agreement
