import APulso.KickFamily
import APulso.ProductHistory

/-! For an absolute record supplemented by all future comparisons,
a whole labelled family can be as ambiguous as one launch. -/

namespace APulso.Interference.Cosine.Profile.Products.KickFamily
noncomputable section
variable {m N : ℕ}

/-- The alternatives share every absolute record label by label and
every comparison at all dates. The same velocity increment relates them. -/
theorem coast_witness (h : ¬ DecidesCentre m N) :
    ∃ (f g : ℝ → Profile) (w : LaunchData m),
      coords (f 0) m 0 = 0 ∧ coords (g 0) m 0 ≠ 0 ∧
      Set.InjOn (fun r => table m (f r)) (Set.Ici 0) ∧
      (∀ r, (f r).width = m ∧ (g r).width = m ∧
        coords (g r) m = coords (f r) m + w ∧ record N (f r) = record N (g r)) ∧
      ∀ r s t : ℝ, 0 ≤ t →
        contact ((g r).coast t) t (-1) - contact ((g s).coast t) t (-1) =
        contact ((f r).coast t) t (-1) - contact ((f s).coast t) t (-1) := by
  obtain ⟨u,w,hu,hw,eq⟩ := witness h
  choose f fw fc fr using fun r : ℝ => actual N (member u w r)
  choose g gw gc gr using fun r : ℝ => actual N (member u w r + w)
  refine ⟨f,g,w,by simp [fc,member,hu],by simp [gc,member,hu,hw],?_,?_,?_⟩
  · simp_rw [← gram_coords,fc]
    exact distinct u w hu hw
  · intro r
    exact ⟨fw r,gw r,by rw [gc,fc],by rw [fr,gr,eq]⟩
  · intro r s t ht
    apply contact_difference (gw r).le (gw s).le (fw r).le (fw s).le _ ht
    simp only [← gram_coords,gc,fc,pairwise]

end
end APulso.Interference.Cosine.Profile.Products.KickFamily
