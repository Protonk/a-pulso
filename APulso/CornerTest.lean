import APulso.SharedCorner
import APulso.LineRecord

/-! Test two proposed differences without supplying a reference launch. -/

namespace APulso.Interference.Cosine.Profile.Products
open Matrix
noncomputable section

def squarePart (g : Table 5) : Matrix (Fin 6) (Fin 6) ℝ :=
  (Matrix.of g).submatrix id (front (m := 5))

def commonTable (g h : Table 5) : Table 5 :=
  (-2 : ℝ) • (squarePart g * (squarePart g + squarePart h)⁻¹ * Matrix.of h)

/-- Invertibility of the sum can be tested on the differences alone. -/
theorem recover_common {u v w : LaunchData 5}
    (hn : (squarePart (gram u - gram w) + squarePart (gram v - gram w)).det ≠ 0) :
    commonTable (gram u - gram w) (gram v - gram w) = gram w := by
  let a : Fin 3 → LaunchData 5 := ![u,v,w]
  let b := fun i j => a i (front (m := 5) j)
  let S := cornerRows b
  let T := cornerRows a
  have sq (k : Fin 3) : squarePart (gram (a k)) = cornerTable k S S := by
    ext i j
    rw [cornerTable,Matrix.mul_apply]
    fin_cases k <;>
      simp [squarePart,S,b,cornerSelector,cornerRows,Fin.sum_univ_succ,gram,
        ThreeRows.bracket,Complex.mul_re]
  let d := cornerTable 0 S S - cornerTable 2 S S
  let e := cornerTable 1 S S - cornerTable 2 S S
  have first : squarePart (gram u - gram w) = d :=
    congrArg₂ (· - ·) (sq 0) (sq 2)
  have next : squarePart (gram v - gram w) = e :=
    congrArg₂ (· - ·) (sq 1) (sq 2)
  rw [first,next] at hn
  have ind : S.det ≠ 0 := by
    intro zero
    simp only [d,e,cornerTable,← Matrix.sub_mul,← Matrix.add_mul,Matrix.det_mul,
      zero,mul_zero,ne_eq,not_true_eq_false] at hn
  have E : Matrix.of (gram v - gram w) = cornerTable 1 S T - cornerTable 2 S T :=
    congrArg₂ (· - ·) (cornerTable_gram a 1).symm (cornerTable_gram a 2).symm
  unfold commonTable
  rw [first,next,E]
  exact (shared_corner S T ind).2.trans (cornerTable_gram a 2)

/-- Each comparison has zero readings. Decide whether the two comparisons
have a common launch, including the tails and the record it supplies. -/
theorem common_iff {N : ℕ} {g h : Table 5}
    (hn : (squarePart g + squarePart h).det ≠ 0)
    (hg : measure 5 N g = 0) (hh : measure 5 N h = 0) :
    (∃ u v w : LaunchData 5, gram u - gram w = g ∧ gram v - gram w = h ∧
        readings N u = readings N w ∧ readings N v = readings N w) ↔
      LaunchTable (commonTable g h) ∧ LaunchTable (g + commonTable g h) ∧
        LaunchTable (h + commonTable g h) := by
  constructor
  · rintro ⟨u,v,w,rfl,rfl,_,_⟩
    rw [recover_common hn,sub_add_cancel,sub_add_cancel]
    exact ⟨launchTable_iff.mpr ⟨w,rfl⟩,launchTable_iff.mpr ⟨u,rfl⟩,launchTable_iff.mpr ⟨v,rfl⟩⟩
  rintro ⟨a,b,c⟩
  obtain ⟨w,ew⟩ := launchTable_iff.mp a
  obtain ⟨u,eu⟩ := launchTable_iff.mp b
  obtain ⟨v,ev⟩ := launchTable_iff.mp c
  refine ⟨u,v,w,?_⟩
  simp [readings,ew,eu,ev,hg,hh]

end
end APulso.Interference.Cosine.Profile.Products
