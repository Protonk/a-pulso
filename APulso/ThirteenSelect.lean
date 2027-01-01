import APulso.TallySelect
import APulso.TallyFloorSpectrum

/-! Choose rows on the parent interval before making room at the right
endpoint. Both the energy at a and the omission on [a,b] are charged
against parent loss, so they can be used at a later split. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open TerminalRows Set Real
noncomputable section

variable {u g : ℝ → State} {s r a t b T A h P Q U V D B C K κ σ δ : ℝ}

/-- The fixed costs can be paid once P is sufficiently large. -/
private theorem cutoff_mass (w : WorkScales u r T A h P Q U V D) :
    P ≤ Q*P^2 := by
  have pp := zero_lt_one.trans_le w.frequency
  have qp := (sqrt_pos.mpr w.time).trans_le w.scale
  have fit : √h*P ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,sq_sqrt w.time.le,one_pow]
    exact w.lengths
  calc
    _ ≤ P*(√h*P^2*Q) := le_mul_of_one_le_right pp.le w.loss_floor
    _ = √h*P*(Q*P^2) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) fit

/-- The work bound through δP spends a fraction proportional to δ,
even when the interval is six times the reference length. -/
private theorem cutoff_losses (run : Run u g s T) (hr : r ∈ Ico s T)
    (rt : r ≤ t) (tb : t < b) (bt : b < T) (short : b-t ≤ 6*h)
    (w : WorkScales u r T A h P Q U V D)
    (cap : FloorSpectrum u r T (1/P^2) (P*U) 1 B)
    (one : 1 ≤ δ*P) (small : δ ≤ 1) (price : 6*B*δ ≤ κ/4)
    (F : Finset Lattice) (low : ∀ p ∈ F, length p ≤ δ*P) :
    (∑ p ∈ F, loss u t b p) ≤ κ/4*Q := by
  have pp := zero_lt_one.trans_le w.frequency
  have qp := (sqrt_pos.mpr w.time).trans_le w.scale
  have bp := zero_lt_one.trans_le cap.one
  have up := zero_lt_one.trans_le w.band
  have rp := zero_lt_one.trans_le one
  have fit : 1/P^2*(δ*P)^2 ≤ 1^2 := by
    rw [one_pow,one_div,inv_mul_le_iff₀ (sq_pos_of_pos pp),mul_one]
    exact pow_le_pow_left₀ rp.le (mul_le_of_le_one_left pp.le small) 2
  have work := losses_le_work run (hr.1.trans rt) tb bt F fun y hy =>
    cap.work y ⟨rt.trans hy.1,hy.2.trans_lt bt⟩ (δ*P) one fit F fun p hp =>
      (low p hp).trans (by linarith only [one])
  calc
    _ ≤ B*(P*U)*√(P*U)*(δ*P)*(6*h) := work.trans (mul_le_mul_of_nonneg_left short (by positivity))
    _ = 6*B*δ*Q := by rw [← w.balance]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right price qp.le

/-- The slope at the parent split pays for losses above the upper
cutoff. Only rows which already paid for the force are tested. -/
private theorem upper_losses (hp : 0 < h) (qp : 0 < Q)
    (short : b-t ≤ 6*h) (slope : Brocot.slopeSize (u t) ≤ C*(Q/h))
    (ko : 1 ≤ K) (price : 12*C ≤ K^2*(κ/4))
    (F : Finset Lattice) (high : ∀ p ∈ F, K^2 ≤ length p^2*(b-t))
    (cap : ∀ p ∈ F, loss u t b p/2 ≤ ‖(u t).val p‖^2) :
    (∑ p ∈ F, loss u t b p) ≤ κ/4*Q := by
  have kp := zero_lt_one.trans_le ko
  have sq := Brocot.squares (u t) 1 (by decide)
  have total : (∑ p ∈ F, profile 1 (u t).val p ^ 2) ≤ Brocot.slopeSize (u t) :=
    (sq.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq sq.tsum_eq
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos kp)
  calc
    _ ≤ 2*(b-t)*(∑ p ∈ F, profile 1 (u t).val p ^ 2) := by
      rw [Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [profile,pow_one,mul_pow]
      linarith only [mul_le_mul_of_nonneg_left (cap p hp) (sq_nonneg K),
        mul_le_mul_of_nonneg_right (high p hp) (sq_nonneg ‖(u t).val p‖)]
    _ ≤ 2*(6*h)*(C*(Q/h)) := mul_le_mul (by gcongr) (total.trans slope)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = 12*C*Q := by field_simp; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right price qp.le).trans_eq (mul_assoc ..)

/-- Choose both cutoffs, the strip width and the budget before the
relative tolerance and forbidden names. The two middle deletions
together spend at most a quarter of the guaranteed loss. -/
theorem thirteen_select (run : Run u g s T) (hr : r ∈ Ico s T) {C B κ : ℝ}
    (co : 1 ≤ C) (bo : 1 ≤ B) (kp : 0 < κ) :
    ∃ K σ δ τ : ℝ, 1 ≤ K ∧ 0 < σ ∧ σ ≤ 1/4 ∧ 0 < δ ∧ 0 < τ ∧
      ∀ l : ℝ, 0 < l → ∀ H : Finset Lattice, ∃ R : ℝ,
      ∀ {A h P Q U V D a t b : ℝ} {X : Lattice → ℝ → ℝ},
      WorkScales u r T A h P Q U V D → FloorSpectrum u r T (1/P^2) (P*U) 1 B →
      R ≤ P → r ≤ a → a < t → t < b → b < T → h ≤ b-t → b-t ≤ 6*h →
      Brocot.slopeSize (u t) ≤ C*(Q/h) → κ*Q ≤ score u t b →
      Brocot.slopeSize (u a) ≤ τ*Q*P^2 →
      (∀ F : Finset Lattice, (∀ p ∈ F, δ*P ≤ length p) →
        (∑ p ∈ F, ∫ x in a..b, X p x) ≤ l/4*τ*Q) →
      ∃ F : Finset Lattice, Disjoint F H ∧
        (∀ p ∈ F, ReadyRow u g r a t b T σ p) ∧
        (∀ p ∈ F, length p^2*(b-t) ≤ K^2) ∧
        (∀ p ∈ F, δ*P ≤ length p) ∧
        (∀ p ∈ F, (∫ x in a..b, X p x) ≤ l*σ/8000*loss u t b p) ∧
        (∀ p ∈ F, ‖(u a).val p‖^2 ≤ σ/1000*loss u t b p) ∧
        κ/8*Q < ∑ p ∈ F, loss u t b p := by
  have bp := zero_lt_one.trans_le bo
  have cp := zero_lt_one.trans_le co
  let K := max 1 (√(12*C/(κ/4)))
  have ko : 1 ≤ K := le_max_left ..
  have upper : 12*C ≤ K^2*(κ/4) :=
    (div_le_iff₀ (by positivity)).mp ((sq_sqrt (by positivity)).symm.le.trans
      (pow_le_pow_left₀ (sqrt_nonneg _) (le_max_right ..) 2))
  let σ := exp (-2*K^2)/4
  have sp : 0 < σ := by unfold σ; positivity
  have small : σ ≤ 1/4 := div_le_div_of_nonneg_right
    (exp_le_one_iff.mpr (by linarith only [sq_nonneg K])) (by norm_num)
  let δ := min 1 (κ/4/(6*B))
  have dp : 0 < δ := by unfold δ; positivity
  have dim : δ ≤ 1 := min_le_left ..
  have lower : 6*B*δ ≤ κ/4 := (le_div_iff₀' (by positivity)).mp (min_le_right ..)
  let τ := δ^2*(σ/1000)*(κ/16)
  have tp : 0 < τ := by unfold τ; positivity
  obtain ⟨W,_,tail⟩ := selection_tail run hr
  refine ⟨K,σ,δ,τ,ko,sp,small,dp,tp,?_⟩
  intro l lp H
  let M := 1 + ∑ p ∈ H, length p
  have mo : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨max (M/δ) (W/τ),?_⟩
  intro A h P Q U V D a t b X w cap reach ra at' tb bt _long short slope large low bill
  have qp := (sqrt_pos.mpr w.time).trans_le w.scale
  have far : M ≤ δ*P := (div_le_iff₀' dp).mp ((le_max_left ..).trans reach)
  have one := mo.trans far
  have fixed : W ≤ τ*Q*P^2 := by
    rw [mul_assoc]
    exact (div_le_iff₀' tp).mp (((le_max_right ..).trans reach).trans (cutoff_mass w))
  have rt := ra.trans at'.le
  have st := hr.1.trans rt
  have near : 7*κ/8*Q < score u t b := by
    refine lt_of_lt_of_le ?_ large
    linarith only [mul_pos kp qp]
  obtain ⟨S,big⟩ := ((attained_losses run st tb bt).eventually_const_lt near).exists
  obtain ⟨E,_,above,first⟩ := retain_rows S (loss u t b) (fun p => δ*P ≤ length p)
    (κ/4*Q) (fun G _ bad => cutoff_losses run hr rt tb bt short w cap one dim lower G
      fun p hp => le_of_not_ge (bad p hp))
  have unpaid (G : Finset Lattice) (sub : G ⊆ E)
      (bad : ∀ p ∈ G, ¬ selectionCost u g r a T p < σ/1000*loss u t b p) :
      (∑ p ∈ G, loss u t b p) ≤ κ/8*Q := by
    have rp := zero_lt_one.trans_le one
    apply le_of_mul_le_mul_left _ (by positivity : 0 < σ/1000)
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos rp)
    calc
      _ ≤ (δ*P)^2 * (∑ p ∈ G, selectionCost u g r a T p) := by
        rw [Finset.mul_sum (s := G) (a := σ/1000)]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun p hp => le_of_not_gt (bad p hp)) (sq_nonneg _)
      _ ≤ W + Brocot.slopeSize (u a) := tail a _ one G fun p hp => above p (sub hp)
      _ ≤ τ*Q*P^2 + τ*Q*P^2 := add_le_add fixed low
      _ = _ := by unfold τ; ring
  obtain ⟨G,sub,cheap,second⟩ := retain_rows E (loss u t b) _ (κ/8*Q) unpaid
  have paid (p) (hp : p ∈ G) := paid_row run hr rt tb bt sp small (cheap p hp)
  obtain ⟨J,part,cut,third⟩ := retain_rows G (loss u t b) (fun p => length p^2*(b-t) ≤ K^2)
    (κ/4*Q) (fun F hf bad => upper_losses w.time qp short slope ko upper F
      (fun p hp => le_of_not_ge (bad p hp)) (fun p hp => (paid p (hf hp)).2.2.1))
  have costly (F : Finset Lattice) (sub' : F ⊆ J)
      (bad : ∀ p ∈ F, ¬ (∫ x in a..b, X p x) ≤ l*σ/8000*loss u t b p) :
      (∑ p ∈ F, loss u t b p) ≤ κ/8*Q := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < l*σ/8000)
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun p hp => (lt_of_not_ge (bad p hp)).le).trans ?_
    refine (bill F (fun p hp => above p (sub (part (sub' hp))))).trans ?_
    calc
      _ = δ^2*(l*σ/8000*(κ/8*Q)) := by unfold τ; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ dp.le dim)
  obtain ⟨F,fj,safe,last⟩ := retain_rows J (loss u t b) _ (κ/8*Q) costly
  have high (p) (hp : p ∈ F) := above p (sub (part (fj hp)))
  have size (p) (hp : p ∈ F) := cut p (fj hp)
  refine ⟨F,Finset.disjoint_left.mpr ?_,?_,size,high,safe,?_,?_⟩
  · intro p hp mem
    have le : length p ≤ ∑ q ∈ H, length q :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) mem
    exact (le.trans_lt (lt_add_of_pos_left _ zero_lt_one)).not_ge (far.trans (high p hp))
  · intro p hp
    obtain ⟨lost,tiny,_,early⟩ := paid p (part (fj hp))
    refine ⟨one.trans (high p hp),?_,lost,tiny,early⟩
    rw [show 4*σ = exp (-2*K^2) by unfold σ; ring]
    exact exp_le_exp.mpr (by linarith only [size p hp])
  · intro p hp
    have nn := add_nonneg (sq_nonneg ‖(u r).val p‖) (rowError_nn u g hr.2.le p)
    exact (le_add_of_nonneg_left nn).trans (cheap p (part (fj hp))).le
  linarith only [big,first,second,third,last]

end
end APulso.CutFlow
