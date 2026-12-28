import APulso.ProductRecovery

/-! A failure to recover a square can always be witnessed by two
launches in the same wind with a zero on one side. The common record
can change in taking this witness. All statements concern a fixed
width and a fixed set of consecutive readings. -/

namespace APulso.Interference.Cosine.Profile.Products
open ThreeRows
noncomputable section

abbrev LaunchData (m : ℕ) := Fin (2*m+1) → ℂ

variable {m N : ℕ}

def readings (N : ℕ) (u : LaunchData m) := measure m N (gram u)

theorem actual (N : ℕ) (u : LaunchData m) :
    ∃ p : Profile, p.width = m ∧ coords p m = u ∧ record N p = readings N u := by
  obtain ⟨p,hp,rfl⟩ := realize u
  exact ⟨p,hp,rfl,by rw [readings,gram_coords,measure_table p hp.le]⟩

def first (a b : ℂ) (u v : LaunchData m) : LaunchData m := star a • u - star b • v

def second (a b : ℂ) (u v : LaunchData m) : LaunchData m := a • v - b • u

private theorem change (a b x y s t : ℂ) :
    bracket (star a * x - star b * y) (star a * s - star b * t) -
    bracket (a * y - b * x) (a * t - b * s) =
      (‖a‖^2 - ‖b‖^2) * (bracket x s - bracket y t) := by
  simp [bracket,Complex.mul_re,Complex.mul_im,Complex.sq_norm,Complex.normSq_apply]
  ring

/-- Mixing two lists multiplies their table difference by one scalar. -/
theorem mix (a b : ℂ) (u v : LaunchData m) :
    gram (first a b u v) - gram (second a b u v) =
      (‖a‖^2 - ‖b‖^2) • (gram u - gram v) := by
  funext i j
  exact change a b (u (front i)) (v (front i)) (u j) (v j)

theorem mix_readings (a b : ℂ) {u v : LaunchData m} (same : readings N u = readings N v) :
    readings N (first a b u v) = readings N (second a b u v) := by
  unfold readings at *
  rw [← sub_eq_zero,← map_sub,mix,map_smul,map_sub,same,sub_self,smul_zero]

variable (L : LaunchData m →ₗ[ℂ] ℂ)

theorem extinguish (u v : LaunchData m) :
    L (second (L u) (L v) u v) = 0 := by
  simp [second,mul_comm]

theorem gap (u v : LaunchData m) :
    L (first (L u) (L v) u v) = ((‖L u‖^2 - ‖L v‖^2 : ℝ) : ℂ) := by
  simp only [first,map_sub,map_smul,smul_eq_mul,Complex.ofReal_sub,
    Complex.sq_norm,Complex.normSq_eq_conj_mul_self,Complex.star_def]

/-- The zero test is required across the class, not only at the
record currently in hand. It determines every level of the square. -/
theorem zero_iff_square :
    (∀ u v : LaunchData m, readings N u = readings N v → L v = 0 → L u = 0) ↔
    (∀ u v : LaunchData m, readings N u = readings N v → ‖L u‖^2 = ‖L v‖^2) := by
  constructor
  · intro u0 u v same
    have h := u0 _ _ (mix_readings (L u) (L v) same) (extinguish L u v)
    rw [gap,Complex.ofReal_eq_zero,sub_eq_zero] at h
    exact h
  intro sq u v same zero
  simpa [zero] using sq u v same

theorem mix_distance (a b : ℂ) (u v : LaunchData m) :
    ‖readings N (first a b u v) - readings N (second a b u v)‖ =
      |‖a‖^2 - ‖b‖^2| * ‖readings N u - readings N v‖ := by
  unfold readings
  rw [← map_sub,mix,map_smul,map_sub,norm_smul,Real.norm_eq_abs]

/-- A lower bound on the record gap from the zero test extends to
arbitrary pairs with the same constant. No stock cap is imposed. -/
theorem zero_bound_iff (d : ℝ) :
    (∀ u v : LaunchData m, L v = 0 → d * ‖L u‖^2 ≤ ‖readings N u - readings N v‖) ↔
    (∀ u v : LaunchData m,
      d * |‖L u‖^2 - ‖L v‖^2| ≤ ‖readings N u - readings N v‖) := by
  constructor
  · intro estimate u v
    by_cases h : ‖L u‖^2 - ‖L v‖^2 = 0
    · simp [h]
    have e := estimate (first (L u) (L v) u v) _ (extinguish L u v)
    rw [gap,Complex.norm_real,Real.norm_eq_abs,mix_distance,sq,← mul_assoc,
      mul_comm d,mul_assoc] at e
    exact le_of_mul_le_mul_left e (abs_pos.mpr h)
  intro estimate u v zero
  simpa [zero] using estimate u v

theorem normalize {u v : LaunchData m} (ne : ‖L u‖^2 ≠ ‖L v‖^2) :
    ∃ U V : LaunchData m, L U = 1 ∧ L V = 0 ∧
      gram U - gram V = (‖L u‖^2 - ‖L v‖^2)⁻¹ • (gram u - gram v) := by
  let δ := ‖L u‖^2 - ‖L v‖^2
  have nz : δ ≠ 0 := sub_ne_zero.mpr ne
  have scaled (z : LaunchData m) :
      gram ((↑δ⁻¹ : ℂ) • z) = (δ⁻¹)^2 • gram z := by
    funext i j
    simp only [gram,bracket,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
    ring
  refine ⟨(↑δ⁻¹ : ℂ) • first (L u) (L v) u v, (↑δ⁻¹ : ℂ) • second (L u) (L v) u v, ?_, ?_, ?_⟩
  · rw [map_smul,gap,smul_eq_mul,← Complex.ofReal_mul,inv_mul_cancel₀ nz,Complex.ofReal_one]
  · rw [map_smul,extinguish,smul_zero]
  rw [scaled,scaled,← smul_sub,mix,smul_smul,sq,mul_assoc,inv_mul_cancel₀ nz,mul_one]

theorem unit_witness {u v : LaunchData m} (same : readings N u = readings N v)
    (ne : ‖L u‖^2 ≠ ‖L v‖^2) :
    ∃ U V : LaunchData m, L U = 1 ∧ L V = 0 ∧ readings N U = readings N V := by
  obtain ⟨U,V,one,zero,diff⟩ := normalize L ne
  refine ⟨U,V,one,zero,?_⟩
  unfold readings at *
  rw [← sub_eq_zero,← map_sub,diff,map_smul,map_sub,same,sub_self,smul_zero]

private theorem continuous_gram : Continuous (gram (m := m)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [gram,bracket]
  fun_prop

/-- For the uniform bound on the *whole* table, a single fixed probe
suffices. The other coordinates must be free in the normalized test. -/
theorem unit_bound_iff (has : ∃ w, L w = 1) (d : ℝ) :
    (∀ u v : LaunchData m, L u = 1 → L v = 0 →
      d * ‖gram u - gram v‖ ≤ ‖readings N u - readings N v‖) ↔
    (∀ u v : LaunchData m, d * ‖gram u - gram v‖ ≤ ‖readings N u - readings N v‖) := by
  refine ⟨fun test => ?_,fun bound u v _ _ => bound u v⟩
  have unequal (u v : LaunchData m) (h : ‖L u‖^2 ≠ ‖L v‖^2) :
      d * ‖gram u - gram v‖ ≤ ‖readings N u - readings N v‖ := by
    obtain ⟨U,V,one,zero,diff⟩ := normalize L h
    have e := test U V one zero
    unfold readings at *
    rw [← map_sub,diff,norm_smul,map_smul,map_sub,norm_smul,mul_left_comm] at e
    exact le_of_mul_le_mul_left e (norm_pos_iff.mpr (inv_ne_zero (sub_ne_zero.mpr h)))
  intro u v
  by_cases h : ‖L u‖^2 = ‖L v‖^2
  · obtain ⟨w,hw⟩ := has
    have path : ∃ f : ℝ → LaunchData m, Continuous f ∧ f 0 = u ∧
        ∀ t, 0 < t → ‖L u‖ < ‖L (f t)‖ := by
      by_cases z : L u = 0
      · refine ⟨fun t => u + (t : ℂ) • w, by fun_prop, by simp, ?_⟩
        intro t ht
        simp [z,hw,ht.ne']
      refine ⟨fun t => ((1+t : ℝ) : ℂ) • u, by fun_prop, by simp, ?_⟩
      intro t ht
      rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith),add_mul,
        one_mul]
      exact lt_add_of_pos_right _ (mul_pos ht (norm_pos_iff.mpr z))
    obtain ⟨f,cf,start,grow⟩ := path
    have cg := continuous_gram.comp cf
    have cr := (measure m N).continuous_of_finiteDimensional.comp cg
    have closed : IsClosed {t : ℝ |
        d * ‖gram (f t) - gram v‖ ≤ ‖readings N (f t) - readings N v‖} :=
      isClosed_le (continuous_const.mul (cg.sub continuous_const).norm)
        (cr.sub continuous_const).norm
    have inc : Set.Ioi (0 : ℝ) ⊆ {t : ℝ |
        d * ‖gram (f t) - gram v‖ ≤ ‖readings N (f t) - readings N v‖} := by
      intro t ht
      apply unequal
      rw [← h]
      exact (pow_lt_pow_left₀ (grow t ht) (norm_nonneg _) (by decide : 2 ≠ 0)).ne'
    have e := closure_minimal inc closed
    rw [closure_Ioi] at e
    have lim := e (show (0 : ℝ) ∈ Set.Ici 0 by simp)
    rw [Set.mem_ofPred_eq,start] at lim
    exact lim
  exact unequal u v h

def Detects (i : Fin (m+1)) (N : ℕ) : Prop :=
  ∀ u v : LaunchData m, readings N u = readings N v →
    L v = 0 → bracket (u (front i)) (L u) = 0

theorem Detects.alternative {L : LaunchData m →ₗ[ℂ] ℂ} {i : Fin (m+1)}
    (detects : Detects L i N) {u v : LaunchData m} (same : readings N u = readings N v) :
    ‖L u‖^2 = ‖L v‖^2 ∨ bracket (u (front i)) (L u) = bracket (v (front i)) (L v) := by
  have h := detects _ _ (mix_readings (L u) (L v) same) (extinguish L u v)
  have id := change (L u) (L v) (u (front i)) (v (front i)) (L u) (L v)
  have zero : bracket (second (L u) (L v) u v (front i)) (L (second (L u) (L v) u v)) = 0 := by
    simp [extinguish,bracket]
  simp only [first,second,Pi.sub_apply,Pi.smul_apply,map_sub,map_smul,smul_eq_mul] at h zero
  rw [h,zero,sub_zero,eq_comm,mul_eq_zero,sub_eq_zero,sub_eq_zero] at id
  exact id

def atCol (m : ℕ) (j : Fin (2*m+1)) : LaunchData m →ₗ[ℂ] ℂ := LinearMap.proj j

/-- Check only experiments in which a specified coordinate or its sum
with the specified recipient input is zero on one launch. -/
def AbsenceTest (m N : ℕ) : Prop :=
  ∀ (i : Fin (m+1)) (j : Fin (2*m+1)),
    Detects (atCol m j) i N ∧ Detects (atCol m j + atCol m (front i)) i N

private theorem self (x : ℂ) : bracket x x = ‖x‖^2 := by
  simp [bracket,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re]

private theorem add (x y : ℂ) :
    bracket x (y+x) = bracket x y + ‖x‖^2 := by
  rw [← self]
  simp [bracket,mul_add]

private theorem total (x y : ℂ) :
    ‖y+x‖^2 = ‖y‖^2 + ‖x‖^2 + 2 * bracket x y := by
  simp [bracket,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re]
  ring

theorem absence_iff : AbsenceTest m N ↔
    ∀ u v : LaunchData m, readings N u = readings N v → gram u = gram v := by
  constructor
  · intro test u v same
    funext i j
    have diag := (test i (front i)).1.alternative same
    change ‖u (front i)‖^2 = ‖v (front i)‖^2 ∨
      bracket (u (front i)) (u (front i)) = bracket (v (front i)) (v (front i)) at diag
    rw [self,self,or_self] at diag
    rcases (test i j).1.alternative same with sizes|done
    · change ‖u j‖^2 = ‖v j‖^2 at sizes
      have both := (test i j).2.alternative same
      change ‖u j + u (front i)‖^2 = ‖v j + v (front i)‖^2 ∨
        bracket (u (front i)) (u j + u (front i)) = bracket (v (front i)) (v j + v (front i)) at both
      rw [total,total,add,add] at both
      unfold gram
      rcases both with sum|sum <;> linarith only [sum,diag,sizes]
    exact done
  intro identifies i j
  have eq {u v : LaunchData m} (same : readings N u = readings N v) (k) :
      bracket (u (front i)) (u k) = bracket (v (front i)) (v k) :=
    congrFun (congrFun (identifies u v same) i) k
  constructor
  · intro u v same zero
    change v j = 0 at zero
    change bracket _ (u j) = _
    rw [eq same,zero]
    simp [bracket]
  intro u v same zero
  change v j + v (front i) = 0 at zero
  change bracket _ (u j + u (front i)) = _
  rw [add,← self,eq same,eq same,self,← add,zero]
  simp [bracket]

theorem test_profiles : AbsenceTest m N ↔
    ∀ p q : Profile, p.width ≤ m → q.width ≤ m → record N p = record N q → table m p = table m q := by
  rw [absence_iff]
  constructor
  · intro test p q hp hq same
    rw [← gram_coords p,← gram_coords q]
    apply test
    rw [readings,readings,gram_coords,gram_coords,measure_table p hp,measure_table q hq,same]
  intro test u v same
  obtain ⟨p,hp,rfl,hu⟩ := actual N u
  obtain ⟨q,hq,rfl,hv⟩ := actual N v
  rw [gram_coords,gram_coords]
  exact test p q hp.le hq.le (by rw [hu,hv,same])

/-- Compare only a unit initial centre with an empty one, in the same
wind. This leaves the best uniform constant for all entries unchanged. -/
theorem centre_bound_iff (d : ℝ) :
    (∀ p q : Profile, p.width ≤ m → q.width ≤ m → p.c 0 = 1 → q.c 0 = 0 →
      d * ‖table m p - table m q‖ ≤ ‖record N p - record N q‖) ↔
    (∀ p q : Profile, p.width ≤ m → q.width ≤ m →
      d * ‖table m p - table m q‖ ≤ ‖record N p - record N q‖) := by
  refine ⟨fun test => ?_,fun bound p q hp hq _ _ => bound p q hp hq⟩
  have centre (p : Profile) : atCol m 0 (coords p m) = p.c 0 := by
    change entry p m 0 = _
    simp [entry,seen,raw,turn]
  have allPairs := (unit_bound_iff (N := N) (atCol m 0) ⟨fun _ => 1,rfl⟩ d).mp
  have bound : ∀ u v : LaunchData m, d * ‖gram u - gram v‖ ≤ ‖readings N u - readings N v‖ := by
    apply allPairs
    intro u v one zero
    obtain ⟨p,hp,rfl,hu⟩ := actual N u
    obtain ⟨q,hq,rfl,hv⟩ := actual N v
    rw [centre] at one zero
    rw [gram_coords,gram_coords,← hu,← hv]
    exact test p q hp.le hq.le one zero
  intro p q hp hq
  have e := bound (coords p m) (coords q m)
  rwa [readings,readings,gram_coords,gram_coords,measure_table p hp,measure_table q hq] at e

end
end APulso.Interference.Cosine.Profile.Products
