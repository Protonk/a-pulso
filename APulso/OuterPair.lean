import APulso.AbsentProduct

/-! A pair of far right rows delays the first possible difference by
m-1 orders while leaving 4m+1 independent product differences. -/

namespace APulso.Interference.Cosine.Profile.Products
open ThreeRows
noncomputable section
variable {m N : ℕ}

def outer (m : ℕ) : LaunchData m := fun j =>
  if j.val = m then Complex.I else if j.val = m-1 then 1 else 0

def cross (u : LaunchData m) : LaunchData m →ₗ[ℝ] Table m where
  toFun v i j := bracket (u (front i)) (v j) + bracket (v (front i)) (u j)
  map_add' := by
    intro v w
    funext i j
    simp [bracket,add_mul,mul_add]
    ring
  map_smul' := by
    intro c v
    funext i j
    simp [bracket,Complex.real_smul,Complex.mul_re,Complex.mul_im]
    ring

theorem reflected (u v : LaunchData m) :
    gram (v+u) - gram (v-u) = (2:ℝ) • cross u v := by
  funext i j
  simp [gram,cross,bracket,Complex.mul_re]
  ring

private theorem local_row (n : ℕ) (μ : ℝ) (k : ℤ) (f : ℤ → ℝ)
    (h : ∀ j : ℤ, k-n ≤ j → j ≤ k+n → f j = 0) : row n μ k f = 0 := by
  induction n generalizing μ k with
  | zero => exact h k (by simp) (by simp)
  | succ n ih =>
    rw [row,LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,LinearMap.smul_apply,ih μ k,ih (μ-1) (k-1),ih (μ-1) (k+1)]
    · simp
    all_goals intro j lo hi; apply h <;> omega

private theorem near (v : LaunchData m) (i j : ℤ)
    (hi : i.natAbs < m-1) (hj : j < (↑(m-1 : ℕ) : ℤ)) :
    cell m i j (cross (outer m) v) = 0 := by
  have raw (t : Fin (2*m+1)) (ht : t.val < m-1 ∨ m < t.val) :
      outer m t = 0 := by
    simp [outer,show t.val ≠ m by omega,show t.val ≠ m-1 by omega]
  have z (a : Fin (m+1)) (b : Fin (2*m+1)) (ha : a.val < m-1)
      (hb : b.val < m-1 ∨ m < b.val) : cross (outer m) v a b = 0 := by
    have h := raw (front a) (Or.inl ha)
    simp [cross,h,raw b hb,bracket]
  unfold cell
  split_ifs <;> simp only [LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.zero_apply,
    LinearMap.coe_mk,AddHom.coe_mk]
  all_goals
    apply smul_eq_zero_of_right
    first
    | apply z <;> dsimp <;> omega
    | apply sub_eq_zero.mpr
      exact (z _ _ hi (by dsimp; omega)).trans (z _ _ hi (by dsimp; omega)).symm

theorem late_pair (v : LaunchData m) (i j : ℕ) (early : i+j < m-1) :
    pair m i j (cross (outer m) v) = 0 := by
  change (1/2:ℝ) • row i (-1) 0
    (fun k => row j 0 (-1) (fun l => cell m k l (cross (outer m) v))) = _
  apply smul_eq_zero_of_right
  apply local_row
  intro k lo hi
  apply local_row
  intro l a b
  exact near _ _ _ (by omega) (by omega)

theorem late_test (v : LaunchData m) (n i j : ℕ) (early : i+j+n < m-1) :
    test m n i j (cross (outer m) v) = 0 := by
  induction n generalizing i j with
  | zero => exact late_pair v i j early
  | succ n ih =>
    rw [test,LinearMap.add_apply,ih (i+1) j (by omega),ih i (j+1) (by omega),add_zero]

def penult (m : ℕ) : Fin (m+1) := ⟨m-1, by omega⟩

theorem cross_zero (hm : 1 ≤ m) {v : LaunchData m} (hv : cross (outer m) v = 0)
    (pin : (v (front (penult m))).im = 0) : v = 0 := by
  let a := penult m
  let b := Fin.last m
  have ha : outer m (front a) = 1 := by
    simp [outer,front,a,penult,show m-1 ≠ m by omega]
  have hb : outer m (front b) = Complex.I := by simp [outer,front,b]
  have atRow (i : Fin (m+1)) (j : Fin (2*m+1)) :
      bracket (outer m (front i)) (v j) + bracket (v (front i)) (outer m j) = 0 :=
    congrFun (congrFun hv i) j
  have va : v (front a) = 0 := by
    have e := atRow a (front a)
    simp [ha,bracket] at e
    exact Complex.ext (by simp; linarith) pin
  have real (j) : (v j).re = 0 := by
    simpa [ha,va,bracket] using atRow a j
  have vb : v (front b) = 0 := by
    have e := atRow b (front b)
    simp [hb,bracket,Complex.mul_re] at e
    exact Complex.ext (real _) (by simp; linarith)
  funext j
  have im : (v j).im = 0 := by
    simpa [hb,vb,bracket,Complex.mul_re] using atRow b j
  exact Complex.ext (real _) im

private def late (m N : ℕ) : LaunchData m →ₗ[ℝ] ((Fin (N-(m-1)) → ℝ) × ℝ) :=
  ((LinearMap.pi fun n : Fin (N-(m-1)) =>
    test m (m-1+n.val) 0 0).comp (cross (outer m))).prod
      (Complex.imLm.comp (LinearMap.proj (front (penult m))))

private theorem late_zero {v : LaunchData m} (h : late m N v = 0) :
    measure m N (cross (outer m) v) = 0 := by
  ext n
  change test m n.val 0 0 (cross (outer m) v) = 0
  by_cases early : n.val < m-1
  · exact late_test v _ _ _ (by omega)
  let k : Fin (N-(m-1)) := ⟨n.val-(m-1),by omega⟩
  have eq : test m (m-1+k.val) 0 0 (cross (outer m) v) = 0 :=
    congrFun (congrArg Prod.fst h) k
  rwa [show m-1+k.val = n.val by dsimp [k]; omega] at eq

theorem delayed_difference (hm : 1 ≤ m) (short : N < 5*m) :
    ∃ v : LaunchData m,
      readings N (v+outer m) = readings N (v-outer m) ∧
      gram (v+outer m) ≠ gram (v-outer m) := by
  have dim : ¬Function.Injective (late m N) := by
    intro inj
    have le := LinearMap.finrank_le_finrank_of_injective inj
    simp [LaunchData,Module.finrank_pi_fintype,Module.finrank_prod] at le
    omega
  rw [injective_iff_map_eq_zero] at dim
  push Not at dim
  obtain ⟨v,hv,ne⟩ := dim
  refine ⟨v,?_,?_⟩
  · rw [readings,readings,← sub_eq_zero,← map_sub,reflected,map_smul,late_zero hv,smul_zero]
  intro agree
  have zero := reflected (outer m) v
  rw [agree,sub_self,eq_comm,smul_eq_zero] at zero
  exact ne (cross_zero hm (zero.resolve_left (by norm_num)) (congrArg Prod.snd hv))

theorem necessary (hm : 1 ≤ m) (identifies :
    ∀ p q : Profile, p.width ≤ m → q.width ≤ m → record N p = record N q → table m p = table m q) :
    5*m ≤ N := by
  by_contra! short
  obtain ⟨v,same,ne⟩ := delayed_difference hm short
  exact ne (absence_iff.mp (test_profiles.mpr identifies) _ _ same)

end
end APulso.Interference.Cosine.Profile.Products
