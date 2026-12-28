import APulso.DecisionCoast

/-! Two outer rows vary within a fixed allowance. The entire central
velocity, the reduction in input length on erasure and the work given
by the left neighbour stay fixed. The derivative of its help changes sign. -/

namespace APulso.Interference.Cosine.Profile
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open Toromi.Lifetime APulso.Brocot Set Filter Topology
open Complex (I)
noncomputable section

def choice (x : ℝ) := (core 1).edit 2 ((x : ℂ) - 7)

variable (x : ℝ)

theorem choice_rows :
    (choice x).c (-2) = x + 2*I ∧ (choice x).c (-1) = -2 ∧
    (choice x).c 0 = 1 ∧ (choice x).c 1 = -2+I ∧ (choice x).c 2 = -x - 8*I := by
  norm_num [choice,edit,core]
  constructor <;> ring

theorem choice_global : 0 < observable (choice x).state := (choice x).global

theorem choice_film (t : ℝ) (ht : 0 ≤ t) :
    ((choice x).coast t).val (V 0) = ((core 1).coast t).val (V 0) :=
  (core 1).edit_film _ _ t ht

theorem choice_work :
    rowWork (choice x).state (V (-1)) = -4 ∧ rowWork (choice x).state (V 1) = 15 + x := by
  obtain ⟨a,b,c,d,e⟩ := choice_rows x
  norm_num [work,a,b,c,d,e,Complex.mul_re,Complex.mul_im]
  ring

theorem choice_gap : erasureGap (choice x).state (V (-1)) (V 0) = 12 := by
  obtain ⟨_,l,_,r,_⟩ := choice_rows x
  unfold erasureGap inputAt state
  rw [← Launch.masked,Launch.load_eq,Launch.load_eq,Launch.load_without,load,
    Z_norm,Z_norm,Complex.sq_norm,Complex.sq_norm]
  norm_num [Launch.term,launch,l,r,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]

private theorem core_agrees : (core 1).Agrees 1 := fun _ _ => rfl

theorem of_film {u : State}
    (film : ∀ t, 0 ≤ t → (PeriodicIVP.flow.value u t).val (V 0) =
      ((core 1).coast t).val (V 0)) : Recipient (trace u 0) := by
  have eq (n : ℕ) : EqOn (Slice.jet n (trace u 0)) (Slice.jet n ((core 1).z 0)) (Ici 0) := by
    induction n with
    | zero =>
      intro t ht
      simp only [Slice.jet,trace_eq,z]
      rw [film _ ht]
    | succ n ih =>
      intro t ht
      exact derivWithin_congr (ih.mono (Ici_subset_Ici.mpr ht)) (ih ht)
  have at0 (n : ℕ) : Slice.jet n (trace u 0) 0 = (core 1).layer n 0 0 0 :=
    (eq n self_mem_Ici).trans ((core 1).chain.jet_eq n 0 ⟨le_rfl,one_pos⟩)
  constructor
  · change Slice.jet 0 (trace u 0) 0 = _
    rw [at0,layer_zero,core_agrees.occupied]; norm_num
  · rw [at0,core_agrees.rates.1]; norm_num
  rw [at0,core_agrees.rates.2]; norm_num

theorem choice_recipient : Recipient ((choice x).z 0) := of_film (choice_film x)

theorem choice_orders : (choice x).order 0 0 = 0 ∧ (choice x).order 1 0 = 7 - x := by
  constructor
  · exact ((core 1).lower_orders 1 _ 0 (by decide)).trans core_agrees.quiet.1
  rw [choice,next_order _ 1,core_agrees.quiet.2,core_agrees.occupied]
  norm_num

theorem choice_balanced :
    gain (choice x).state (V 0) = 0 ∧
    effect (choice x).state (V (-1)) (choice x).state.val (V 0) = 0 := by
  have g := (core 1).edit_gain 2 ((x:ℂ)-7) 0 le_rfl
  have d := (choice x).reads_effect le_rfl
  rw [coast,coast,PeriodicIVP.flow.initial,PeriodicIVP.flow.initial] at g
  rw [coast,PeriodicIVP.flow.initial] at d
  exact ⟨g.trans core_agrees.balanced.1,d.symm.trans (choice_orders x).1⟩

theorem choice_norm (k : Lattice) : ‖(choice x).state.val k‖ = ‖(choice (-x)).state.val k‖ := by
  apply norm_at _ k
  intro j
  by_cases h : 2 < j.natAbs
  · rw [(choice x).off _ h,(choice (-x)).off _ h]
  obtain ⟨a,b,c,d,e⟩ := choice_rows x
  obtain ⟨f,g,i,l,r⟩ := choice_rows (-x)
  have lo : -2 ≤ j := by omega
  have hi : j ≤ 2 := by omega
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  interval_cases j <;> norm_num [a,b,c,d,e,f,g,i,l,r,Complex.sq_norm,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im]

theorem five_stock (p : Profile) (width : p.width = 2) (left : ‖p.c (-1)‖ = 2)
    (centre : p.c 0 = 1) :
    Stock p.c (20 * weight 2) ↔
    weight 2 * (‖p.c (-2)‖ + ‖p.c 2‖) + weight 1 * (2 + ‖p.c 1‖) + weight 0 ≤
      20 * weight 2 := by
  rw [stock_iff,size,width]
  norm_num only [Nat.cast_ofNat]
  rw [show Finset.Icc (-2:ℤ) 2 = {-2,-1,0,1,2} by decide]
  simp only [Finset.sum_insert (by decide : (-2:ℤ) ∉ ({-1,0,1,2} : Finset ℤ)),
    Finset.sum_insert (by decide : (-1:ℤ) ∉ ({0,1,2} : Finset ℤ)),
    Finset.sum_insert (by decide : (0:ℤ) ∉ ({1,2} : Finset ℤ)),
    Finset.sum_pair (by decide : (1:ℤ) ≠ 2),weight_neg,left,centre,norm_one,mul_one]
  ring_nf

private theorem inner_cost : 5 * weight 1 + weight 0 ≤ weight 2 := by
  have w : weight 0 ≤ weight 1 := by
    apply (sq_le_sq₀ (weight_pos _).le (weight_pos _).le).mp
    norm_num [weight_sq]
  have h : 6 * weight 1 ≤ weight 2 := by
    apply (sq_le_sq₀ (mul_nonneg (by norm_num) (weight_pos _).le) (weight_pos _).le).mp
    rw [mul_pow]
    norm_num [weight_sq]
  linarith only [w,h]

theorem choice_stock (hx : |x| ≤ 15/2) :
    Stock (choice x).c (20 * weight 2) := by
  obtain ⟨a,b,c,d,e⟩ := choice_rows x
  have sq : x^2 ≤ (15/2:ℝ)^2 := sq_le_sq.mpr (hx.trans (le_abs_self _))
  have left : ‖(choice x).c (-2)‖ ≤ 8 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [a,Complex.sq_norm]
    norm_num [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    nlinarith only [sq]
  have right : ‖(choice x).c 2‖ ≤ 11 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [e,Complex.sq_norm]
    norm_num [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    nlinarith only [sq]
  have one : ‖(choice x).c 1‖ ≤ 3 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [d,Complex.sq_norm]
    norm_num [Complex.normSq_apply]
  have width : (choice x).width = 2 := rfl
  rw [five_stock _ width (by rw [b]; norm_num) c]
  linarith only [inner_cost,mul_le_mul_of_nonneg_left left (weight_pos 2).le,
    mul_le_mul_of_nonneg_left right (weight_pos 2).le,
    mul_le_mul_of_nonneg_left one (weight_pos 1).le]

theorem choice_core : choice 7 = core 1 := by
  unfold choice edit
  congr 1
  funext j
  norm_num [core]

theorem choice_second : (choice 7).order 2 0 = -9 := by
  rw [choice_core,core_second]
  norm_num

theorem choice_sign :
    ∀ᶠ t in 𝓝[>] (0:ℝ), let D := contact ((choice x).coast t) t (-1)
      if x < 7 then 0 < D else D < 0 := by
  obtain ⟨start,rate⟩ := choice_orders x
  have z (l : ℕ) (hl : l < 1) : (choice x).order l 0 = 0 := by
    rw [show l = 0 by omega,start]
  rcases lt_trichotomy x 7 with lt|eq|gt
  · simp only [if_pos lt]
    exact (choice x).positive z (by rw [rate]; linarith)
  · subst x
    simp only [if_neg (lt_irrefl (7:ℝ))]
    apply (choice 7).negative _ (choice_second.trans_lt (by norm_num))
    intro l hl
    interval_cases l
    · exact start
    · simpa using rate
  simp only [if_neg gt.not_gt]
  exact (choice x).negative z (by rw [rate]; linarith)

theorem choice_opening (hx : |x| ≤ 15/2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), let u := (choice x).coast t
      0 < gain u (V 0) ∧ rowWork u (V (-1)) < 0 ∧ 0 < rowWork u (V 1) ∧
      ((choice x).HasDonor t ↔ x < 7) ∧
      (if x < 7 then 0 < effect u (V (-1)) u.val (V 0)
        else effect u (V (-1)) u.val (V 0) < 0) := by
  have left : rowWork (choice x).state (V (-1)) < 0 := by rw [(choice_work x).1]; norm_num
  have right : 0 < rowWork (choice x).state (V 1) := by
    rw [(choice_work x).2]
    linarith only [(abs_le.mp hx).1]
  filter_upwards [core_agrees.opening one_pos,(opening_work _ _).eventually_lt_const left,
    (opening_work _ _).eventually_const_lt right,choice_sign x,self_mem_nhdsWithin]
    with t o l r d ht
  have wind := (choice x).wind (le_of_lt ht)
  have g : 0 < gain ((choice x).coast t) (V 0) :=
    o.1.trans_eq ((core 1).edit_gain 2 ((x:ℂ)-7) t (le_of_lt ht)).symm
  refine ⟨g,l,r,?_,?_⟩
  · rw [HasDonor,wind.only_left l r.le]
    split at d
    · exact iff_of_true d ‹_›
    exact iff_of_false d.not_gt ‹_›
  · rw [wind.left]
    exact d

/-- The two outer coefficients can be kept arbitrarily close to the
same reference. The initial derivatives of help have opposite signs. -/
theorem choice_near {h : ℝ} (pos : 0 < h) (small : h ≤ 1/2) :
    let p := choice (7-h)
    let q := choice (7+h)
    Stock p.c (20 * weight 2) ∧ Stock q.c (20 * weight 2) ∧
    (∀ j, ‖p.c j - (core 1).c j‖ ≤ h ∧ ‖q.c j - (core 1).c j‖ ≤ h) ∧
    p.order 1 0 = h ∧ q.order 1 0 = -h ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), p.HasDonor t ∧ ¬q.HasDonor t := by
  have a : |7-h| ≤ 15/2 := abs_le.mpr (by constructor <;> linarith)
  have b : |7+h| ≤ 15/2 := abs_le.mpr (by constructor <;> linarith)
  have near (x : ℝ) (e : |x-7| = h) (j : ℤ) :
      ‖(choice x).c j - (core 1).c j‖ ≤ h := by
    have d : ‖(x:ℂ) - 7‖ = h := by exact_mod_cast e
    have cancel (u a b : ℂ) : u + a - b - u = a-b := by ring
    simp only [choice,edit,cancel]
    split_ifs <;> simp [d,pos.le,norm_sub_rev (7:ℂ) (x:ℂ)]
  refine ⟨choice_stock _ a,choice_stock _ b,fun j => ⟨near _ ?_ j,near _ ?_ j⟩,?_,?_,?_⟩
  · rw [show 7-h-7 = -h by ring,abs_neg,abs_of_pos pos]
  · rw [show 7+h-7 = h by ring,abs_of_pos pos]
  · rw [(choice_orders _).2]; ring
  · rw [(choice_orders _).2]; ring
  filter_upwards [choice_opening _ a,choice_opening _ b] with t l r
  exact ⟨l.2.2.2.1.mpr (by linarith),fun n => (by linarith : ¬7+h<7) (r.2.2.2.1.mp n)⟩

/-- Alternatively preserve every coefficient length, including both
outer rows, at the cost of a larger separation between the launches. -/
theorem choice_twins :
    let p := choice (-(15/2))
    let q := choice (15/2)
    Stock p.c (20 * weight 2) ∧ Stock q.c (20 * weight 2) ∧
    (∀ k, ‖p.state.val k‖ = ‖q.state.val k‖) ∧
    (∀ t, 0 ≤ t → (p.coast t).val (V 0) = (q.coast t).val (V 0)) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), p.HasDonor t ∧ ¬q.HasDonor t := by
  have a : |-(15/2:ℝ)| ≤ 15/2 := by norm_num
  have b : |(15/2:ℝ)| ≤ 15/2 := by norm_num
  refine ⟨choice_stock _ a,choice_stock _ b,fun k => (choice_norm _ k).symm,
    fun t ht => (choice_film _ t ht).trans (choice_film _ t ht).symm,?_⟩
  filter_upwards [choice_opening _ a,choice_opening _ b] with t l r
  exact ⟨l.2.2.2.1.mpr (by norm_num),fun n => (by norm_num : ¬(15:ℝ)/2<7) (r.2.2.2.1.mp n)⟩

/-- A larger allowance can hide the decision through the second
derivative without changing the central history or either work rate. -/
def delayed := (core 1).edit 3 (-9*I)

theorem delayed_same :
    delayed.Agrees 1 ∧
    (∀ t, 0 ≤ t → (delayed.coast t).val (V 0) = ((core 1).coast t).val (V 0)) :=
  ⟨core_agrees.edit (by decide : 2 < 3) _,(core 1).edit_film 3 _⟩

theorem delayed_orders :
    delayed.order 0 0 = 0 ∧ delayed.order 1 0 = 0 ∧ delayed.order 2 0 = 0 ∧
    delayed.order 3 0 = -67 := by
  refine ⟨delayed_same.1.quiet.1,delayed_same.1.quiet.2,?_,?_⟩
  · simpa [delayed,Complex.mul_im] using outer_pair 1 (-9*I)
  norm_num [order,terms_zero,terms_succ,layer_step,layer_zero,delayed,edit,core,
    Complex.mul_re,Complex.mul_im]

theorem delayed_stock : ¬ Stock delayed.c (20 * weight 2) := by
  intro paid
  have s := paid {-3}
  norm_num [delayed,edit,core,weight_neg] at s
  linarith [third_weight,weight_pos 2]

/-- Keep the allowance and reverse the sign of the erasure gap.
In this case two derivatives also fail to detect departure. -/
def longer_input := ((core 1).edit 1 4).edit 2 (-16 - 33/8*I)

theorem longer_film (t : ℝ) (ht : 0 ≤ t) :
    (longer_input.coast t).val (V 0) = ((core 1).coast t).val (V 0) :=
  (((core 1).edit 1 4).edit_film 2 _ t ht).trans ((core 1).edit_film 1 _ t ht)

theorem longer_rows :
    longer_input.c (-2) = -9 - 17/8*I ∧ longer_input.c (-1) = 2 ∧
    longer_input.c 0 = 1 ∧ longer_input.c 1 = -6+I ∧ longer_input.c 2 = 9 - 31/8*I := by
  norm_num [longer_input,edit,core]
  split_ands <;> ring

theorem longer_stock : Stock longer_input.c (20 * weight 2) := by
  obtain ⟨a,b,c,d,e⟩ := longer_rows
  rw [five_stock _ rfl (by rw [b]; norm_num) c]
  have left : ‖longer_input.c (-2)‖ ≤ 37/4 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [a,Complex.sq_norm]
    norm_num [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  have right : ‖longer_input.c 2‖ ≤ 49/5 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [e,Complex.sq_norm]
    norm_num [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  have one : ‖longer_input.c 1‖ ≤ 61/10 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [d,Complex.sq_norm]
    norm_num [Complex.normSq_apply]
  have w (i : ℤ) (k : ℝ) (hk : 0 < k) (cost : k^2 * (1+(i:ℝ)^2)^5 ≤ (1+(2:ℝ)^2)^5) :
      k * weight i ≤ weight 2 := by
    apply (sq_le_sq₀ (mul_nonneg hk.le (weight_pos _).le) (weight_pos _).le).mp
    rw [mul_pow,weight_sq,weight_sq]
    simpa using cost
  linarith only [weight_pos 2,w 0 50 (by norm_num) (by norm_num),w 1 9 (by norm_num) (by norm_num),
    mul_le_mul_of_nonneg_left (add_le_add left right) (weight_pos 2).le,
    mul_le_mul_of_nonneg_left one (weight_pos 1).le]

theorem longer_orders :
    rowWork longer_input.state (V (-1)) = -17/4 ∧
    erasureGap longer_input.state (V (-1)) (V 0) = -20 ∧
    longer_input.order 0 0 = 0 ∧ longer_input.order 1 0 = 0 ∧
    longer_input.order 2 0 = 0 ∧ longer_input.order 3 0 = -507/4 := by
  obtain ⟨a,b,c,d,e⟩ := longer_rows
  refine ⟨?_,?_,?_⟩
  · norm_num [work,a,b,c,Complex.mul_re,Complex.mul_im]
  · unfold erasureGap inputAt state
    rw [← Launch.masked,Launch.load_eq,Launch.load_eq,Launch.load_without,load,
      Z_norm,Z_norm,Complex.sq_norm,Complex.sq_norm]
    norm_num [Launch.term,launch,b,d,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  norm_num [order,terms_zero,terms_succ,layer_step,layer_zero,longer_input,edit,core,
    Complex.mul_re,Complex.mul_im]

end
end APulso.Interference.Cosine.Profile
