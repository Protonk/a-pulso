import APulso.CentreReading
import APulso.ThreeTables

/-! What is left undecided on one fixed list of readings? -/

namespace APulso.Interference.Cosine.Profile.Products
noncomputable section
variable {m N : ℕ}

/-- The directions missed by the record, represented by their unique
point with centre entry one when the extra centre test succeeds. -/
def Slice (m N : ℕ) : Set (Table m) := {g | Invisible N g ∧ g 0 0 = 1}

def NoThree (m N : ℕ) : Prop :=
  ∀ x ∈ Slice m N, ∀ y ∈ Slice m N, ∀ z ∈ Slice m N,
    ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → z = a • x + b • y → x = y

def FullFour (m N : ℕ) : Prop :=
  ∀ g : Table m, Invisible N g → BelowFour g → g = 0

theorem in_slice {g : Table m} (h : Invisible N g) (nz : g 0 0 ≠ 0) :
    (g 0 0)⁻¹ • g ∈ Slice m N := by
  refine ⟨⟨?_,?_,by rw [map_smul,h.2.2,smul_zero]⟩,inv_mul_cancel₀ nz⟩
  · intro i j
    simp only [Pi.smul_apply,h.1 i j]
  intro r c
  change ((g 0 0)⁻¹ • block g r c).det = 0
  rw [Matrix.det_smul,h.2.1,mul_zero]

theorem same_line (centre : WithCentre m N) (few : NoThree m N)
    {g k : Table m} (hg : Invisible N g) (hk : Invisible N k) (hd : Invisible N (g-k))
    (ng : g ≠ 0) (nk : k ≠ 0) (diff : g ≠ k) :
    ∃ t : ℝ, t ≠ 0 ∧ t ≠ 1 ∧ g = t • k := by
  have a : g 0 0 ≠ 0 := fun e => ng (centre g hg e)
  have b : k 0 0 ≠ 0 := fun e => nk (centre k hk e)
  have c : (g-k) 0 0 ≠ 0 := fun e => diff (sub_eq_zero.mp (centre _ hd e))
  let s := ((g-k) 0 0)⁻¹
  have ns : s ≠ 0 := inv_ne_zero c
  have eq := few _ (in_slice hg a) _ (in_slice hk b) _ (in_slice hd c)
    (s * g 0 0) (-(s * k 0 0)) (mul_ne_zero ns a) (neg_ne_zero.mpr (mul_ne_zero ns b))
    (by rw [neg_smul,smul_smul,smul_smul,mul_inv_cancel_right₀ a,mul_inv_cancel_right₀ b,
      smul_sub,sub_eq_add_neg])
  refine ⟨g 0 0 * (k 0 0)⁻¹,mul_ne_zero a (inv_ne_zero b),?_,?_⟩
  · intro one
    exact c (sub_eq_zero.mpr ((mul_inv_eq_one₀ b).mp one))
  rw [mul_smul,← eq,smul_inv_smul₀ a]

def AtMostTwo (m N : ℕ) : Prop :=
  ∀ u v w : LaunchData m, readings N u = readings N w → readings N v = readings N w →
    gram u = gram v ∨ gram u = gram w ∨ gram v = gram w

theorem at_most_two (centre : WithCentre m N) (rank : FullFour m N)
    (few : NoThree m N) : AtMostTwo m N := by
  intro u v w uw vw
  by_contra! ne
  have g := invisible_diff uw
  have k := invisible_diff vw
  have d : Invisible N ((gram u - gram w) - (gram v - gram w)) := by
    rw [sub_sub_sub_cancel_right]
    exact invisible_diff (uw.trans vw.symm)
  obtain ⟨t,nz,one,line⟩ := same_line centre few g k d
    (sub_ne_zero.mpr ne.2.1) (sub_ne_zero.mpr ne.2.2)
    (fun e => ne.1 (sub_left_inj.mp e))
  exact ne.2.2 (sub_eq_zero.mp (rank _ k (belowFour_of_line nz one line)))

theorem same_alternative (two : AtMostTwo m N)
    {u v w : LaunchData m} (uw : readings N u = readings N w)
    (vw : readings N v = readings N w) (hu : u 0 ≠ 0) (hv : v 0 ≠ 0) (hw : w 0 = 0) :
    gram u = gram v := by
  have ne (x : LaunchData m) (h : x 0 ≠ 0) : gram x ≠ gram w := by
    intro e
    have eq := congrFun (congrFun e 0) 0
    simp [gram_centre,hw,h] at eq
  exact (two u v w uw vw).resolve_right (not_or.mpr ⟨ne u hu,ne v hv⟩)

/-- On one ambiguous record the occupied-minus-empty difference of the
next readings is independent of both launches, including their sizes. -/
theorem fixed_difference (centre : WithCentre m N) (two : AtMostTwo m N)
    (decide : DecidesCentre m (N+1)) (r : Fin N → ℝ)
    {u v : LaunchData m} (hu : readings N u = r) (hv : readings N v = r)
    (occupied : u 0 ≠ 0) (empty : v 0 = 0) :
    ∃ d : ℝ, d ≠ 0 ∧ ∀ a b : LaunchData m, readings N a = r → readings N b = r →
      a 0 ≠ 0 → b 0 = 0 → test m N 0 0 (gram a - gram b) = d := by
  refine ⟨test m N 0 0 (gram u - gram v),?_,?_⟩
  · intro zero
    have eq := (extend_record _).mpr ⟨(invisible_diff (hu.trans hv.symm)).2.2,zero⟩
    rw [map_sub,sub_eq_zero] at eq
    exact occupied (decide u v eq empty)
  intro a b ha hb oa eb
  rw [same_alternative two (ha.trans hv.symm) (hu.trans hv.symm) oa occupied empty,
    recover_with_centre centre (hb.trans hv.symm) (by rw [eb,empty])]

end
end APulso.Interference.Cosine.Profile.Products
