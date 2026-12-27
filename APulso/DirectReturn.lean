import APulso.EffectList

/-! Suppress the observing pair only while computing the input at k.
The resulting error is summable over all possible observers. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Finset
open scoped InnerProductSpace
noncomputable section

theorem effect_sub (u : State) (k : Lattice) {f g : Coeffs} (hf : admissible f)
    (hg : admissible g) (q : Lattice) :
    effect u k (f-g) q = effect u k f q - effect u k g q := by
  let a := pairStep k hf
  let b := pairStep k hg
  have t : pairPart k (f-g) = a.val - b.val := by
    change _ = pairPart k f - pairPart k g
    funext p
    by_cases hp : p ∈ (Rows.pair k).keys <;> simp [pairPart,hp]
  have conv (x y : State) : converges x.val y.val :=
    convolution_converges (lower_order x.property.1.1 (by decide : 0 ≤ 5) x.property.2)
      (lower_order y.property.1.1 (by decide : 1 ≤ 5) y.property.2)
  have proj (x y : CVec) : projection q (x-y) = projection q x - projection q y := by
    simp only [projection,inner_sub_right,sub_div,sub_smul]; abel
  have l (p : Lattice) : advectTerm (a.val - b.val) u.val q p =
      advectTerm a.val u.val q p - advectTerm b.val u.val q p := by
    simp only [advectTerm,Pi.sub_apply,inner_sub_right,mul_sub,sub_smul]
  have r (p : Lattice) : advectTerm u.val (a.val - b.val) q p =
      advectTerm u.val a.val q p - advectTerm u.val b.val q p := by
    simp only [advectTerm,Pi.sub_apply,smul_sub]
  simp only [effect,t]
  split
  · rw [sub_zero]
  · simp only [bilinear,l,r,(conv a u q).tsum_sub (conv b u q),
      (conv u a q).tsum_sub (conv u b q),proj,inner_add_right,inner_sub_right,
      Complex.sub_re,Complex.add_re]
    unfold a b pairStep
    ring

/-- The contribution that could have come straight back from q via k. -/
def directReturn (u : State) (k q : Lattice) : ℝ :=
  let v := omitRows (Rows.pair q) u
  effect u k (bilinear u.val u.val - bilinear v.val v.val) q

theorem input_without (u : State) (k q : Lattice) :
    let v := omitRows (Rows.pair q) u
    effect u k (bilinear v.val v.val) q =
      effect u k (bilinear u.val u.val) q - directReturn u k q := by
  dsimp only [directReturn]
  rw [effect_sub u k (nonlinear_legal u) (nonlinear_legal _),sub_sub_cancel]

theorem motion_without (u : State) (k q : Lattice) :
    effect u k (vectorField 1 (omitRows (Rows.pair q) u).val) q =
      motionEffect u k q - directReturn u k q := by
  by_cases h : q ∈ (Rows.pair k).keys
  · simp [directReturn,motionEffect,effect,h]
  let v := omitRows (Rows.pair q) u
  have e : pairPart k (vectorField 1 u.val - vectorField 1 v.val) =
      pairPart k (bilinear u.val u.val - bilinear v.val v.val) := by
    funext p
    by_cases hp : p ∈ (Rows.pair k).keys
    · have away : p ∉ (Rows.pair q).keys := by
        simp only [Rows.pair,mem_insert,mem_singleton] at hp h ⊢
        rintro (e|e)
        · subst p; exact h hp
        · rw [e] at hp; exact h (by simpa only [neg_eq_iff_eq_neg,neg_neg,or_comm] using hp)
      have same : v.val p = u.val p := by simp [v,omitRows_apply,away]
      simp only [pairPart,if_pos hp,Pi.sub_apply,vectorField,PeriodicStability.laplacian,
        same,add_sub_add_left_eq_sub]
    · simp [pairPart,hp]
  have r : effect u k (vectorField 1 u.val - vectorField 1 v.val) q = directReturn u k q := by
    rw [effect,e]; rfl
  rw [effect_sub u k (field_legal u) (field_legal v)] at r
  rw [motionEffect,← r,sub_sub_cancel]

private def returnCost (u : State) (k q : Lattice) :=
  6 * (profile 1 u.val q ^ 2 * ‖u.val (k-q)‖ ^ 2) +
  2 * (profile 1 u.val (k-q) ^ 2 * ‖u.val q‖ ^ 2)

private theorem return_cost_sum (u : State) (k : Lattice) :
    HasSum (returnCost u k) (8 * inputSquares u k) := by
  have s := (input_pairs_sum u).summable.prod_factor k
  have t : HasSum (fun q => profile 1 u.val (k-q) ^ 2 * ‖u.val q‖ ^ 2) (inputSquares u k) := by
    simpa only [inputSquares,Function.comp_def,Equiv.subLeft_apply,sub_sub_cancel] using
      (Equiv.subLeft k).hasSum_iff.mpr s.hasSum
  rw [show 8 * inputSquares u k = 6 * inputSquares u k + 2 * inputSquares u k by ring]
  exact (s.hasSum.mul_left 6).add (t.mul_left 2)

private theorem split_cost (u : State) (k q : Lattice) :
    4 * length k * length q * ‖u.val q‖ ^ 2 * ‖u.val (k-q)‖ ^ 2 ≤ returnCost u k q := by
  have shift : length k ≤ length q + length (k-q) := by
    have e : vector k = vector q + vector (k-q) := by
      ext i; fin_cases i <;> simp [vector]
    unfold length
    rw [e]
    exact norm_add_le ..
  have cross : 4 * length k * length q ≤ 6 * length q ^ 2 + 2 * length (k-q) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right shift (show 0 ≤ length q from norm_nonneg _),
      sq_nonneg (length q - length (k-q))]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cross
    (sq_nonneg ‖u.val q‖)) (sq_nonneg _)).trans ?_
  simp only [returnCost,profile,pow_one]
  exact le_of_eq (by ring)

private theorem return_bound (u : State) (k q : Lattice) :
    |directReturn u k q| ≤ returnCost u k q + returnCost u (-k) q := by
  let v := omitRows (Rows.pair q) u
  have le := effect_bound u k
    (SuccessorStrong.admissible_sub (nonlinear_legal u) (nonlinear_legal v)) q
  have shift : ‖u.val (k - -q)‖ = ‖u.val (-k-q)‖ := by
    rw [show k - -q = -(-k-q) by abel,u.property.1.2.1]
    simp [conjVec,EuclideanSpace.norm_eq]
  have neg := mirror_norm u.property.1 q
  let x := ‖u.val (k-q)‖
  let y := ‖u.val (-k-q)‖
  have part : (∑ p ∈ (Rows.pair q).keys, ‖u.val p‖ * ‖u.val (k-p)‖) ≤
      ‖u.val q‖ * (x+y) := by
    change (∑ p ∈ ({q,-q} : Finset Lattice), _) ≤ _
    rw [mul_add]
    by_cases z : q = -q
    · rw [← z,pair_eq_singleton,sum_singleton]
      exact le_add_of_nonneg_right (by unfold y; positivity)
    · rw [sum_pair z,neg,shift]
  have c := (mixed_mode (Rows.pair q) u k).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left part (norm_nonneg _)) (by norm_num))
  rw [Pi.sub_apply,profile,pow_one] at le
  apply le.trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (by positivity)).trans
  apply le_trans _ (add_le_add (split_cost u k q) (split_cost u (-k) q))
  rw [MildState.length_neg]
  have d : (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x-y)]
  have h := mul_le_mul_of_nonneg_left d (show 0 ≤ 2*length k*length q*‖u.val q‖^2 from
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _))
      (sq_nonneg _))
  unfold x y at h
  unfold length at h ⊢
  linarith only [h]

theorem directReturn_bound (u : State) (k : Lattice) :
    Summable (fun q => |directReturn u k q|) ∧
    (∑' q, |directReturn u k q|) ≤ 16 * inputSquares u k := by
  have c := (return_cost_sum u k).add (return_cost_sum u (-k))
  rw [inputSquares_neg,show 8 * inputSquares u k + 8 * inputSquares u k =
    16 * inputSquares u k by ring] at c
  have s := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (return_bound u k) c.summable
  exact ⟨s,(s.tsum_le_tsum (return_bound u k) c.summable).trans_eq c.tsum_eq⟩

end
end APulso.Brocot
