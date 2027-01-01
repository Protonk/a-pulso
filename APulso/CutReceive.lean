import APulso.CutRight

/-! At a late date t, keep a fixed list of rows. Measure their earlier
climbs in strips set by their own energy at t. An upper bound on the
speed of each climb gives a lower bound on how many overlap. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open TerminalRows Filter Set
open scoped Topology InnerProductSpace
noncomputable section

private def strip (E x : ℝ) : ℝ := min (E/2) (max (E/4) x)

/-- A positive step of the clipped function costs at most the positive
part of the original step. Outside the closed strip it costs zero locally. -/
private theorem strip_slope {f : ℝ → ℝ} {x v : ℝ}
    (d : HasDerivWithinAt f v (Ici x) x) (E : ℝ) :
    ∀ᶠ y in 𝓝[>] x, slope (fun z => strip E (f z)) x y ≤
      if f x ∈ Icc (E/4) (E/2) then max (slope f x y) 0 else 0 := by
  have c := d.Ioi_of_Ici.continuousWithinAt.tendsto
  by_cases inside : f x ∈ Icc (E/4) (E/2)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have pos := sub_pos.mpr (mem_Ioi.mp hy)
    rw [if_pos inside,slope_def_field,slope_def_field]
    dsimp only [strip]
    rw [max_eq_right inside.1,min_eq_right inside.2]
    by_cases step : f x ≤ f y
    · rw [max_eq_right (inside.1.trans step)]
      exact (div_le_div_of_nonneg_right
        (sub_le_sub (min_le_right _ _) le_rfl) pos.le).trans (le_max_left _ _)
    · exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        ((min_le_right ..).trans (max_le inside.1 (le_of_not_ge step)))) pos.le).trans
        (le_max_right _ _)
  simp only [mem_Icc, not_and_or,not_le] at inside
  rcases inside with low | high
  · filter_upwards [c.eventually (gt_mem_nhds low)] with y hy
    simp [slope_def_field,strip,max_eq_left low.le,max_eq_left hy.le,low.not_ge]
  · filter_upwards [c.eventually (lt_mem_nhds high)] with y hy
    simp [slope_def_field,strip,min_eq_left (high.le.trans (le_max_right _ _)),
      min_eq_left (hy.le.trans (le_max_right _ _)),high.not_ge]

variable {u g : ℝ → State} {s T a t : ℝ}

/-- Every key uses its own later height. The initial cost is charged
only in total, so individual rows can already be high at a. -/
theorem common_growth (h : Run u g s T) (ha : s ≤ a) (hat : a < t) (ht : t < T)
    (F : Finset Lattice) {M : ℝ}
    (rise : M * (t-a) < ∑ p ∈ F, (‖(u t).val p‖^2 / 4 - ‖(u a).val p‖^2)) :
    ∃ y ∈ Ico a t, M < ∑ p ∈ F, if ‖(u y).val p‖^2 ∈
      Icc (‖(u t).val p‖^2/4) (‖(u t).val p‖^2/2) then max (rowRate u g y p) 0 else 0 := by
  let e (p : Lattice) (y : ℝ) := ‖(u y).val p‖^2
  let Q (y : ℝ) := ∑ p ∈ F, strip (e p t) (e p y)
  have c : ContinuousOn Q (Icc a t) := by
    apply continuousOn_finsetSum
    intro p _
    have ce : ContinuousOn (e p) (Icc a t) :=
      ((OutputMass.row_cont (h.arc t ⟨ha.trans hat.le,ht⟩).regular p).norm.pow 2).mono
        (Icc_subset_Icc_left ha)
    exact continuousOn_const.inf (continuousOn_const.sup ce)
  by_contra! small
  have cmp : Q t ≤ Q a + M * (t-a) := by
    apply image_le_of_liminf_slope_right_le_deriv_boundary c
      (B := fun y => Q a + M * (y-a)) (B' := fun _ => M)
      (by simp) (by fun_prop) _ _ (right_mem_Icc.mpr hat.le)
    · intro y _
      simpa using ((((hasDerivAt_id' y).sub_const a).const_mul M).const_add (Q a)).hasDerivWithinAt
        (s := Ici y)
    intro y hy r hr
    have d (p : Lattice) : HasDerivWithinAt (e p) (rowRate u g y p) (Ici y) y :=
      rowRate_deriv h ⟨ha.trans hy.1,hy.2.trans ht⟩ p
    let cost (p : Lattice) (v : ℝ) :=
      if e p y ∈ Icc (e p t/4) (e p t/2) then max v 0 else 0
    have lim : Tendsto (fun z => ∑ p ∈ F, cost p (slope (e p) y z))
        (𝓝[>] y) (𝓝 (∑ p ∈ F, cost p (rowRate u g y p))) := by
      apply tendsto_finsetSum
      intro p _
      unfold cost
      split
      · exact ((hasDerivWithinAt_iff_tendsto_slope' (show y ∉ Ioi y from lt_irrefl y)).mp
          (d p).Ioi_of_Ici).max tendsto_const_nhds
      · exact tendsto_const_nhds
    have each : ∀ᶠ z in 𝓝[>] y, ∀ p ∈ F,
        slope (fun w => strip (e p t) (e p w)) y z ≤ cost p (slope (e p) y z) :=
      (eventually_all_finset F).mpr fun p _ => strip_slope (d p) (e p t)
    apply Eventually.frequently
    filter_upwards [each,lim.eventually (gt_mem_nhds ((small y hy).trans_lt hr))] with z hz sum
    refine lt_of_le_of_lt ?_ sum
    simp only [slope_def_field,Q, ← Finset.sum_sub_distrib,Finset.sum_div]
    exact Finset.sum_le_sum fun p hp => by simpa only [slope_def_field] using hz p hp
  apply rise.not_ge
  refine le_trans ?_ (sub_le_iff_le_add'.mpr cmp)
  unfold Q
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro p _
  change e p t / 4 - e p a ≤ strip (e p t) (e p t) - strip (e p t) (e p a)
  have nn : 0 ≤ e p t := sq_nonneg _
  have n : 0 ≤ e p a := sq_nonneg _
  unfold strip
  rw [max_eq_right (by linarith : e p t/4 ≤ e p t),min_eq_left (by linarith : e p t/2 ≤ e p t)]
  have low : min (e p t/2) (max (e p t/4) (e p a)) ≤ e p t/4 + e p a :=
    (min_le_right ..).trans (max_le (by linarith) (by linarith))
  linarith

/-- Choose N and the rate margin δ before finding the common date.
If the list at t consists of matched givers, every member of G is
one of those same givers. Only positive forcing work needs a cap. -/
theorem receive_together (h : Run u g s T) (ha : s ≤ a) (hat : a < t) (ht : t < T)
    (F : Finset Lattice) {δ K N : ℝ} (hd : 0 < δ) (hk : 0 ≤ K)
    (cap : ∀ y ∈ Ico a t, ∀ p ∈ F, rowRate u g y p ≤ K)
    (force : ∀ y ∈ Ico a t, ∀ p ∈ F, 2 * inner ℝ ((u y).val p) ((g y).val p) ≤ δ)
    (rise : (F.card * (2*δ) + N*K) * (t-a) <
      ∑ p ∈ F, (‖(u t).val p‖^2 / 4 - ‖(u a).val p‖^2)) :
    ∃ y ∈ Ico a t, ∃ G ⊆ F, N < (G.card : ℝ) ∧ ∀ p ∈ G,
      ‖(u y).val p‖^2 ∈ Icc (‖(u t).val p‖^2/4) (‖(u t).val p‖^2/2) ∧
      2*δ < rowRate u g y p ∧ δ < LineWork.work (u y) p := by
  obtain ⟨y,hy,total⟩ := common_growth h ha hat ht F rise
  let counted (p : Lattice) := ‖(u y).val p‖^2 ∈ Icc (‖(u t).val p‖^2/4) (‖(u t).val p‖^2/2)
  let fast (p : Lattice) := counted p ∧ 2*δ < rowRate u g y p
  classical
  let G := F.filter fast
  refine ⟨y,hy,G,Finset.filter_subset _ _,?_,?_⟩
  · by_contra! few
    apply total.not_ge
    calc
      _ ≤ ∑ p ∈ F, (2*δ + if fast p then K else 0) := by
        apply Finset.sum_le_sum
        intro p hp
        by_cases big : fast p
        · rw [if_pos big,if_pos big.1]
          exact (max_le (cap y hy p hp) hk).trans (le_add_of_nonneg_left (by positivity))
        rw [if_neg big,add_zero]
        split
        · rename_i inside
          exact max_le (le_of_not_gt fun lt => big ⟨inside,lt⟩) (by positivity)
        · positivity
      _ = F.card * (2*δ) + G.card * K := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
          nsmul_eq_mul,nsmul_eq_mul]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right few hk)
  · intro p hp
    obtain ⟨mem,inside,grow⟩ := Finset.mem_filter.mp hp
    refine ⟨inside,grow,?_⟩
    simp only [rowRate,vectorField,one_smul,PeriodicStability.laplacian,inner_add_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq] at grow
    unfold LineWork.work
    linarith only [grow,force y hy p mem,
      mul_nonneg (sq_nonneg (length p)) (sq_nonneg ‖(u y).val p‖)]

/-- The modulus is needed only for the chosen rows, through t+d.
Opposite signs force separation even if the starting dates were
chosen without a lower bound on the time between them. -/
theorem receive_give_intervals (h : Run u g s T) (ha : s ≤ a) (hat : a < t)
    (F : Finset Lattice) {δ K N d r : ℝ} (hd : 0 < δ) (hk : 0 ≤ K) (hn : 0 ≤ N)
    (pos : 0 < d) (last : t+d < T)
    (cap : ∀ y ∈ Ico a t, ∀ p ∈ F, rowRate u g y p ≤ K)
    (force : ∀ y ∈ Ico a t, ∀ p ∈ F, 2 * inner ℝ ((u y).val p) ((g y).val p) ≤ δ)
    (rise : (F.card * (2*δ) + N*K) * (t-a) <
      ∑ p ∈ F, (‖(u t).val p‖^2 / 4 - ‖(u a).val p‖^2))
    (loss : ∀ p ∈ F, δ ≤ matched u g r t p)
    (change : ∀ p ∈ F, ∀ y ∈ Icc a t, ∀ z ∈ Icc y (y+d),
      |rowRate u g z p - rowRate u g y p| ≤ δ/2 ∧
      |LineWork.work (u z) p - LineWork.work (u y) p| ≤ δ/2) :
    ∃ y ∈ Ico a t, y+d < t ∧ ∃ G ⊆ F, N < (G.card : ℝ) ∧ ∀ p ∈ G,
      (∀ z ∈ Icc y (y+d), δ/2 ≤ rowRate u g z p ∧ δ/2 ≤ LineWork.work (u z) p) ∧
      (∀ z ∈ Icc t (t+d), δ/2 ≤ -rowRate u g z p ∧ δ/2 ≤ -LineWork.work (u z) p) := by
  obtain ⟨y,hy,G,sub,many,grow⟩ := receive_together h ha hat (by linarith) F hd hk cap force rise
  have both (p) (hp : p ∈ G) :
      (∀ z ∈ Icc y (y+d), δ/2 ≤ rowRate u g z p ∧ δ/2 ≤ LineWork.work (u z) p) ∧
      (∀ z ∈ Icc t (t+d), δ/2 ≤ -rowRate u g z p ∧ δ/2 ≤ -LineWork.work (u z) p) := by
    constructor
    · intro z hz
      obtain ⟨_,rate,work⟩ := grow p hp
      obtain ⟨dr,dw⟩ := change p (sub hp) y (Ico_subset_Icc_self hy) z hz
      exact ⟨by linarith [(abs_le.mp dr).1],by linarith [(abs_le.mp dw).1]⟩
    · intro z hz
      have hit := loss p (sub hp)
      unfold matched at hit
      split at hit
      · obtain ⟨work,rate⟩ := le_min_iff.mp ((le_max_iff.mp hit).resolve_right hd.not_ge)
        obtain ⟨dr,dw⟩ := change p (sub hp) t (right_mem_Icc.mpr hat.le) z hz
        exact ⟨by linarith [(abs_le.mp dr).2],by linarith [(abs_le.mp dw).2]⟩
      · exact False.elim (hd.not_ge hit)
  refine ⟨y,hy,?_,G,sub,many,both⟩
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (Nat.cast_pos.mp (hn.trans_lt many))
  by_contra! overlap
  linarith only [hd,((both p hp).1 t ⟨hy.2.le,overlap⟩).1,
    ((both p hp).2 t ⟨le_rfl,by linarith⟩).1]

end
end APulso.CutFlow
