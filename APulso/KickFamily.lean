import APulso.NextReading

namespace APulso.Interference.Cosine.Profile.Products.KickFamily
noncomputable section
variable {m N : ℕ}

def member (u w : LaunchData m) (t : ℝ) : LaunchData m :=
  fun j => u j + t * Complex.I * w j

theorem shift (u w : LaunchData m) (t : ℝ) :
    gram (member u w t + w) - gram (member u w t) = gram (u+w) - gram u := by
  funext i j
  simp [gram,member,ThreeRows.bracket,Complex.mul_re,Complex.mul_im]
  ring

theorem pairwise (u w : LaunchData m) (s t : ℝ) :
    gram (member u w s + w) - gram (member u w t + w) =
      gram (member u w s) - gram (member u w t) := by
  have h := (shift u w s).trans (shift u w t).symm
  exact sub_eq_sub_iff_sub_eq_sub.mp h

theorem squares (u w : LaunchData m) (hu : u 0 = 0) (t : ℝ) :
    ‖member u w t 0‖^2 = t^2 * ‖w 0‖^2 ∧
    ‖(member u w t + w) 0‖^2 = (1+t^2) * ‖w 0‖^2 := by
  constructor
  all_goals simp [member,hu,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  all_goals ring_nf
  rw [sq_abs,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem distinct (u w : LaunchData m) (hu : u 0 = 0) (hw : w 0 ≠ 0) :
    Set.InjOn (fun t => gram (member u w t)) (Set.Ici (0 : ℝ)) := by
  intro s hs t ht h
  have e := congrFun (congrFun h 0) 0
  change ThreeRows.bracket (member u w s 0) (member u w s 0) =
    ThreeRows.bracket (member u w t 0) (member u w t 0) at e
  simp only [ThreeRows.bracket,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re,
    (squares u w hu _).1] at e
  exact (sq_eq_sq₀ hs ht).mp (mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)) e)

theorem witness (h : ¬ DecidesCentre m N) :
    ∃ u w : LaunchData m, u 0 = 0 ∧ w 0 ≠ 0 ∧
      ∀ t : ℝ, readings N (member u w t) = readings N (member u w t + w) := by
  unfold DecidesCentre at h
  push Not at h
  obtain ⟨v,u,eq,hu,hv⟩ := h
  refine ⟨u,v-u,hu,by simpa [hu] using hv,?_⟩
  intro t
  unfold readings at *
  apply sub_eq_zero.mp
  rw [← map_sub,← neg_sub,shift,map_neg,add_sub_cancel,map_sub,eq,sub_self,neg_zero]

end
end APulso.Interference.Cosine.Profile.Products.KickFamily
