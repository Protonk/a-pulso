import APulso.InteriorMoment

/-! Keep the switch at one and inspect the entire mean as far into
its derivatives as desired. A single fixed sine test at time 9/8
then separates the two futures by at least 1/131072. -/

namespace APulso.Slice
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure Set
noncomputable section

/-- The normalized mean pairing of the vertical velocity with sin x. -/
def sine (u : ℝ → State) (t : ℝ) : ℝ := -((u t).val (1,0,0) 2).im

theorem example_moment (m : ℕ) :
    ∃ x y u g v f, FixedWave (m+1) (1/64) (1/8) x y ∧
      Moment (m+1) (1/64) 1 x u g ∧ Moment (m+1) (1/64) 1 y v f ∧
      3 * (∫ t in (0:ℝ)..1, minusOne (g t).val) ≤ 1/4 ∧
      3 * (∫ t in (0:ℝ)..1, minusOne (f t).val) ≤ 1/4 ∧
      ∀ t ∈ Icc (9/8:ℝ) (5/4), 1/262144 ≤ sine u t ∧ sine v t ≤ -(1/262144) := by
  obtain ⟨x,y,u,g,v,f,pair,left,right,wave⟩ := interior_wave
    (H := 1) (r := 1/64) (h := 1/8) one_pos (by norm_num) le_rfl
    (by norm_num) (by norm_num) (Nat.succ_pos m)
  refine ⟨x,y,u,g,v,f,pair,left,right,left.cost.trans_eq (by norm_num),
    right.cost.trans_eq (by norm_num),fun t ht => ?_⟩
  obtain ⟨amp,neg⟩ := wave (t-1) ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have op := congrArg Complex.im neg
  simp only [reading,add_sub_cancel,Complex.neg_im] at amp op
  unfold sine
  constructor <;> linarith only [amp,op,ht.1]

end
end APulso.Slice
