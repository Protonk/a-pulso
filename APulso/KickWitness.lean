import APulso.KickFamily
import APulso.ProductHistory

/-! For an absolute record supplemented by all future comparisons,
a whole labelled family can be as ambiguous as one launch. -/

namespace APulso.Interference.Cosine.Profile.Products.KickFamily
noncomputable section
variable {m N : ℕ}

/-- A common displacement in the list of rotated launch coordinates
gives the same increment of the entire Fourier velocity field. -/
theorem same_increment {p q x y : Profile} (hp : p.width ≤ m) (hq : q.width ≤ m)
    (hx : x.width ≤ m) (hy : y.width ≤ m)
    (same : coords p m - coords q m = coords x m - coords y m) :
    p.state.val - q.state.val = x.state.val - y.state.val := by
  have coeff (j : ℤ) : p.c j - q.c j = x.c j - y.c j := by
    by_cases out : m < j.natAbs
    · rw [p.off j (by omega),q.off j (by omega),x.off j (by omega),y.off j (by omega)]
    have nz : turn j ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
    apply mul_left_cancel₀ nz
    rw [mul_sub,mul_sub]
    change raw p j - raw q j = raw x j - raw y j
    have a := congrFun same ⟨j.natAbs,by omega⟩
    simp only [Pi.sub_apply,coords,entry,if_pos (not_lt.mp out)] at a
    by_cases zero : j = 0
    · subst j
      simpa [seen] using a
    have b := congrFun same ⟨m+j.natAbs,by omega⟩
    simp only [Pi.sub_apply,coords,entry,if_neg (by omega : ¬ m+j.natAbs ≤ m),
      Nat.add_sub_cancel_left] at b
    rcases lt_or_gt_of_ne zero with lt|gt
    · rw [show -(j.natAbs : ℤ) = j by omega] at b
      exact b
    simp only [seen,if_neg (by omega : ¬ j.natAbs = 0),show (j.natAbs : ℤ) = j by omega] at a b
    linear_combination a - b
  have sub (a b : ℂ) : Z a - Z b = Z (a-b) := by
    ext i
    fin_cases i <;> simp [Z,Matrix.cons_val_two]
  funext k
  change p.launch.raw k - q.launch.raw k = x.launch.raw k - y.launch.raw k
  simp only [Launch.raw,Profile.launch]
  split_ifs <;> first | rfl | rw [sub,sub,coeff] | rw [sub,sub,← star_sub,← star_sub,coeff]

/-- The alternatives share every absolute record label by label and
every comparison at all dates. The same velocity increment relates them. -/
theorem coast_witness (h : ¬ DecidesCentre m N) :
    ∃ (f g : ℝ → Profile) (w : LaunchData m),
      coords (f 0) m 0 = 0 ∧ coords (g 0) m 0 ≠ 0 ∧
      Set.InjOn (fun r => table m (f r)) (Set.Ici 0) ∧
      (∀ r, (f r).width = m ∧ (g r).width = m ∧
        coords (g r) m = coords (f r) m + w ∧ record N (f r) = record N (g r)) ∧
      (∀ r s, (g r).state.val - (f r).state.val = (g s).state.val - (f s).state.val) ∧
      ∀ r s t : ℝ, 0 ≤ t →
        contact ((g r).coast t) t (-1) - contact ((g s).coast t) t (-1) =
        contact ((f r).coast t) t (-1) - contact ((f s).coast t) t (-1) := by
  obtain ⟨u,w,hu,hw,eq⟩ := witness h
  choose f fw fc fr using fun r : ℝ => actual N (member u w r)
  choose g gw gc gr using fun r : ℝ => actual N (member u w r + w)
  refine ⟨f,g,w,by simp [fc,member,hu],by simp [gc,member,hu,hw],?_,?_,?_,?_⟩
  · simp_rw [← gram_coords,fc]
    exact distinct u w hu hw
  · intro r
    exact ⟨fw r,gw r,by rw [gc,fc],by rw [fr,gr,eq]⟩
  · intro r s
    apply same_increment (gw r).le (fw r).le (gw s).le (fw s).le
    simp only [gc,fc,add_sub_cancel_left]
  · intro r s t ht
    apply contact_difference (gw r).le (gw s).le (fw r).le (fw s).le _ ht
    simp only [← gram_coords,gc,fc,pairwise]

end
end APulso.Interference.Cosine.Profile.Products.KickFamily
