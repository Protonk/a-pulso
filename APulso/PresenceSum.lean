import APulso.EffectList

/-! View the effects of keeping each pair from the receiving row. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Finset
open scoped InnerProductSpace
noncomputable section

theorem presence_inputs (u : State) (k q : Lattice) :
    bilinear (pairPart k u.val) u.val q + bilinear u.val (pairPart k u.val) q =
      incoming u q (q-k) + incoming u q (q+k) + (incoming u q k + incoming u q (-k)) := by
  by_cases hk : k = 0
  · subst k
    have z : pairPart 0 u.val = 0 := by
      funext p
      by_cases hp : p = 0 <;> simp [pairPart,Rows.pair,hp,u.property.1.1]
    simp [z,bilinear,incoming,advectTerm,u.property.1.1,projection]
  have ne : k ≠ -k := by
    intro h
    apply hk
    have hz : (2:ℕ) • k = 0 := by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp h
    exact (smul_eq_zero.mp hz).resolve_left (by decide)
  have l : (∑' p, advectTerm (pairPart k u.val) u.val q p) =
      advectTerm u.val u.val q k + advectTerm u.val u.val q (-k) := by
    rw [tsum_eq_sum (s := (Rows.pair k).keys) (fun p hp => by simp [advectTerm,pairPart,hp])]
    simp [Rows.pair,ne,advectTerm,pairPart]
    exact add_comm ..
  have r : (∑' p, advectTerm u.val (pairPart k u.val) q p) =
      advectTerm u.val u.val q (q-k) + advectTerm u.val u.val q (q- -k) := by
    rw [tsum_eq_sum (s := (Rows.pair k).keys.image (Equiv.subLeft q)) (by
      intro p hp
      have hn : q-p ∉ (Rows.pair k).keys := fun h =>
        hp (mem_image.mpr ⟨q-p,h,sub_sub_cancel q p⟩)
      simp [advectTerm,pairPart,hn])]
    rw [sum_image (Equiv.subLeft q).injective.injOn]
    simp [Rows.pair,ne,advectTerm,pairPart]
  have add (x y : CVec) : projection q (x+y) = projection q x + projection q y := by
    simp only [projection, inner_add_right, add_div, add_smul]
    abel
  simp only [bilinear,l,r,add,incoming,sub_sub_cancel,sub_neg_eq_add,
    show q-(q+k) = -k by abel]

theorem presence_terms (u : State) (k q : Lattice) :
    (inner ℂ (u.val q) (incoming u q (q-k))).re +
    (inner ℂ (u.val q) (incoming u q (q+k))).re +
    ((inner ℂ (u.val q) (incoming u q k)).re + (inner ℂ (u.val q) (incoming u q (-k))).re) =
      effect u k u.val q := by
  rw [← Complex.add_re, ← inner_add_right, ← Complex.add_re, ← inner_add_right,
    ← Complex.add_re, ← inner_add_right, ← presence_inputs]
  unfold effect
  split
  · rename_i hq
    simp only [Rows.pair,mem_insert,mem_singleton] at hq
    have eq : pairPart k u.val = pairPart q u.val := by
      rcases hq with rfl | rfl
      · rfl
      · funext p
        simp [pairPart, Rows.pair,or_comm]
    rw [eq, (input_unchanged u q u.property.1).1, (input_unchanged u q u.property.1).2]
    simp
  · rfl

/-- Each signed index moves both members in each of two slots. -/
theorem presence_sum (u : State) (q : Lattice) :
    HasSum (fun k => effect u k u.val q) (4 * rowWork u q) := by
  have hs := incoming_sum u q
  have a := (Equiv.subLeft q).hasSum_iff.mpr hs
  have b := (Equiv.addLeft q).hasSum_iff.mpr hs
  have c := (Equiv.neg Lattice).hasSum_iff.mpr hs
  have h := Complex.hasSum_re ((innerSL ℂ (u.val q)).hasSum ((a.add b).add (hs.add c)))
  rw [rowWork,show ∀ x : ℝ, 4*x = x+x+(x+x) by intro x; ring]
  simp only [innerSL_apply_apply,inner_add_right,Complex.add_re] at h
  refine h.congr_fun ?_
  intro k
  change _ = (inner ℂ (u.val q) (incoming u q (q-k))).re +
    (inner ℂ (u.val q) (incoming u q (q+k))).re +
    ((inner ℂ (u.val q) (incoming u q k)).re + (inner ℂ (u.val q) (incoming u q (-k))).re)
  exact (presence_terms u k q).symm

end
end APulso.Brocot
