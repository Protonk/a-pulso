import APulso.CompanyShare

/-! On a compact interval one finite exterior list pays throughout.
The larger of the two integrated shares need not be larger at each date. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set Filter
open scoped Topology InnerProductSpace
noncomputable section

variable {u g : ℝ → State} {s T a b d c q x y : ℝ} {F H W : Finset Lattice}

/-- Use a finite subcover of strict inequalities and take the union
of the corresponding lists. Only nonnegative terms may be added. -/
private theorem common_list {I : Set ℝ} {f : ℝ → ℝ} {h : Lattice → ℝ → ℝ}
    (compact : IsCompact I) (fc : ContinuousOn f I) (hc : ∀ p, ContinuousOn (h p) I)
    (nn : ∀ p x, 0 ≤ h p x)
    (paid : ∀ x ∈ I, ∃ W : Finset Lattice, Disjoint W H ∧ f x < ∑ p ∈ W, h p x) :
    ∃ W : Finset Lattice, Disjoint W H ∧ ∀ x ∈ I, f x < ∑ p ∈ W, h p x := by
  classical
  choose! w off enough using paid
  let U (x : ℝ) := {y | f y < ∑ p ∈ w x, h p y}
  have near (x) (hx : x ∈ I) : U x ∈ 𝓝[I] x := by
    have cont := continuousOn_finsetSum (w x) fun p _ => hc p
    exact (fc x hx).tendsto.eventually_lt (cont x hx).tendsto (enough x hx)
  obtain ⟨J,inside,cover⟩ := compact.elim_nhdsWithin_subcover U near
  refine ⟨J.biUnion w,Finset.disjoint_left.mpr ?_,?_⟩
  · intro p hp
    obtain ⟨x,hx,mem⟩ := Finset.mem_biUnion.mp hp
    exact Finset.disjoint_left.mp (off x (inside x hx)) mem
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (cover hx)
  exact lt_of_lt_of_le (show f x < ∑ p ∈ w y, h p x from hxy)
    (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => Finset.mem_biUnion.mpr ⟨y,hy,hp⟩)
      fun p _ _ => nn p x)

theorem exteriorWork_cont (run : Run u g s T) (sx : s ≤ x) (xy : x ≤ y) (yt : y < T)
    (F : Finset Lattice) (d : ℝ) (p : Lattice) :
    ContinuousOn (fun q => exteriorWork (u q) F d p) (Icc x y) := by
  have arc := (run.arc y ⟨sx.trans xy,yt⟩).restrict sx le_rfl
  by_cases hp : p ∈ F
  · simp only [exteriorWork,if_pos hp]
    exact continuousOn_const
  simp only [exteriorWork,if_neg hp]
  refine ContinuousOn.const_mul (continuousOn_finsetSum F ?_) d
  intro i _
  exact ((OutputMass.row_cont arc.regular i).inner (𝕜 := ℝ)
    (FourierProducts.incoming_cont arc i p)).const_mul 2

theorem shares_continuous (run : Run u g s T) (sa : s ≤ a) (ab : a ≤ b)
    (bt : b < T) (F : Finset Lattice) (d : ℝ) :
    ContinuousOn (fun x => signedCut (u x) F d) (Icc a b) ∧
    ∀ p, ContinuousOn (fun x => lossShare (u x) F d p) (Icc a b) ∧
      ContinuousOn (fun x => relayShare (u x) F d p) (Icc a b) := by
  have arc := (run.arc b ⟨sa.trans ab,bt⟩).restrict sa le_rfl
  have work (p) : ContinuousOn (fun x => LineWork.work (u x) p) (Icc a b) :=
    ((OutputMass.row_cont arc.regular p).inner (𝕜 := ℝ)
      (PairDuhamel.nonlinear_cont arc p)).const_mul 2
  refine ⟨(continuousOn_finsetSum F fun p _ => work p).const_mul d,?_⟩
  intro p
  have ext := exteriorWork_cont run sa ab bt F d p
  have net := (work p).const_mul d |>.neg.sup (continuousOn_const (c := (0 : ℝ)))
  exact ⟨(ext.sup continuousOn_const).inf net,(ext.sub net).sup continuousOn_const⟩

/-- The fixed list W exceeds a fraction c of the signed net at each
date. One part alone exceeds half that fraction after integration. -/
structure ShareInterval (u : ℝ → State) (a b : ℝ) (F W : Finset Lattice) (d c : ℝ) : Prop where
  covers : ∀ x ∈ Icc a b, c * signedCut (u x) F d <
    (∑ p ∈ W, lossShare (u x) F d p) + ∑ p ∈ W, relayShare (u x) F d p
  integrated : c/2 * (∫ x in a..b, signedCut (u x) F d) <
      (∫ x in a..b, ∑ p ∈ W, lossShare (u x) F d p) ∨
    c/2 * (∫ x in a..b, signedCut (u x) F d) <
      (∫ x in a..b, ∑ p ∈ W, relayShare (u x) F d p)

private theorem share_of_cover (run : Run u g s T) (sa : s ≤ a) (ab : a < b) (bt : b < T)
    (cover : ∀ x ∈ Icc a b, c * signedCut (u x) F d <
      (∑ p ∈ W, lossShare (u x) F d p) + ∑ p ∈ W, relayShare (u x) F d p) :
    ShareInterval u a b F W d c := by
  obtain ⟨net,each⟩ := shares_continuous run sa ab.le bt F d
  have loss := continuousOn_finsetSum W fun p _ => (each p).1
  have relay := continuousOn_finsetSum W fun p _ => (each p).2
  have big := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    ab (net.const_mul c) (loss.add relay)
    (fun x hx => (cover x (Ioc_subset_Icc_self hx)).le)
    ⟨a,left_mem_Icc.mpr ab.le,cover a (left_mem_Icc.mpr ab.le)⟩
  simp only [Pi.add_apply] at big
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (loss.intervalIntegrable_of_Icc ab.le) (relay.intervalIntegrable_of_Icc ab.le)] at big
  refine ⟨cover,?_⟩
  by_contra! none
  linarith only [none.1,none.2,big]

/-- Shorten the interval or enlarge its list. The winning part of
the integrated alternative may change. -/
theorem ShareInterval.restrict {x y : ℝ} {V : Finset Lattice}
    (h : ShareInterval u a b F W d c) (run : Run u g s T)
    (sx : s ≤ x) (xy : x < y) (yt : y < T)
    (sub : Icc x y ⊆ Icc a b) (more : W ⊆ V) : ShareInterval u x y F V d c := by
  refine share_of_cover run sx xy yt fun t ht => (h.covers t (sub ht)).trans_le ?_
  simp only [← Finset.sum_add_distrib,share_split]
  exact Finset.sum_le_sum_of_subset_of_nonneg more fun _ _ _ => le_max_right ..

/-- If named exterior classes remain below a fraction q of the net,
one finite list of other outsiders pays throughout the interval. -/
theorem share_interval (run : Run u g s T) (sa : s ≤ a) (ab : a < b) (bt : b < T)
    (small : ∀ x ∈ Icc a b, (∑ p ∈ withReflections H, |exteriorWork (u x) F d p|) <
      q * signedCut (u x) F d) :
    ∃ W : Finset Lattice, Disjoint W (F ∪ withReflections H) ∧ ShareInterval u a b F W d (1-q) := by
  obtain ⟨net,each⟩ := shares_continuous run sa ab.le bt F d
  let h := fun p x => lossShare (u x) F d p + relayShare (u x) F d p
  have hc (p) : ContinuousOn (h p) (Icc a b) := (each p).1.add (each p).2
  have nn (p x) : 0 ≤ h p x := by
    unfold h
    rw [share_split]
    exact le_max_right ..
  have pay (x) (hx : x ∈ Icc a b) : ∃ W : Finset Lattice, Disjoint W (F ∪ withReflections H) ∧
      (1-q) * signedCut (u x) F d < ∑ p ∈ W, h p x := by
    simp only [h,Finset.sum_add_distrib,sub_mul,one_mul]
    exact exterior_after (u x) F d _ (small x hx)
  obtain ⟨W,off,cover⟩ := common_list isCompact_Icc (net.const_mul (1-q)) hc nn pay
  refine ⟨W,off,share_of_cover run sa ab bt ?_⟩
  simpa only [h,Finset.sum_add_distrib] using cover

/-- At the stated budget a single exterior list supplies more than
half the signed net at each date. One part supplies more than a
quarter after integration on the entire interval. -/
theorem ShareBound.half_interval {n : ℝ → ℝ} (run : Run u g s T)
    (sa : s ≤ a) (ab : a < b) (bt : b < T)
    (read : ∀ x ∈ Icc a b, ShareBound (u x) F d (1/100) 21200 (n x))
    (size : (H.image fun p => ({p,-p} : Finset Lattice)).card ≤ 26500000) :
    ∃ W : Finset Lattice, Disjoint W (F ∪ withReflections H) ∧ ShareInterval u a b F W d (1/2) := by
  rw [show (1:ℝ)/2 = 1-1/2 by norm_num]
  apply share_interval run sa ab bt
  intro x hx
  have low : (∑ p ∈ withReflections H, |exteriorWork (u x) F d p|) < n x/2 :=
    lt_of_not_ge fun hit => ((read x hx).half_transported hit).not_ge size
  linarith only [low,(read x hx).net]

/-- Choose a closed interval inside each protected side. A single
list works for receipt and giving, with a separate integrated
alternative on each side. -/
theorem CompanyReading.share_intervals {r t L δ M A : ℝ} {C E : Lattice → ℝ}
    {z : ℝ × ℝ} {S : Finset Lattice}
    (read : CompanyReading u g r a t b L δ M E
      (fun i x => historyCost C A 21200 (u x) i) (1/100) z S)
    (run : Run u g s T) (sa : s ≤ a) (bt : b ≤ T) (allow : Allowance C)
    (factor : 1 ≤ A) (ne : S.Nonempty) :
    ∃ e f e' f', z.1 ∈ Ioo e f ∧ z.2 ∈ Ioo e' f' ∧
      Ioo e f ⊆ Ioo a t ∧ Ioo e' f' ⊆ Ioo t b ∧
      ∀ {x y x' y' : ℝ}, x < y → x' < y' → Icc x y ⊆ Ioo e f → Icc x' y' ⊆ Ioo e' f' →
      ∀ H : Finset Lattice, (H.image fun p => ({p,-p} : Finset Lattice)).card ≤ 26500000 →
        ∃ W : Finset Lattice, Disjoint W (withReflections S ∪ withReflections H) ∧
          ShareInterval u x y (withReflections S) W 1 (1/2) ∧
          ShareInterval u x' y' (withReflections S) W (-1) (1/2) := by
  obtain ⟨e,f,e',f',hx,hy,left,right,pair⟩ := read.shares allow factor (by norm_num) (by decide)
  refine ⟨e,f,e',f',hx,hy,left,right,?_⟩
  intro x y x' y' xy xy' before after H size
  have sx := sa.trans (left (before (left_mem_Icc.mpr xy.le))).1.le
  have yt := (left (before (right_mem_Icc.mpr xy.le))).2.trans (read.late.1.trans read.late.2)
    |>.trans_le bt
  have sx' := sa.trans (read.early.1.trans read.early.2).le
    |>.trans (right (after (left_mem_Icc.mpr xy'.le))).1.le
  have yt' := (right (after (right_mem_Icc.mpr xy'.le))).2.trans_le bt
  have both (p) (hp : p ∈ Ioo e f) (q) (hq : q ∈ Ioo e' f') :=
    pair p hp q hq _ (withReflections_nonempty ne) (Finset.Subset.refl _)
  obtain ⟨V,voff,v⟩ := ShareBound.half_interval run sx xy yt
    (fun p hp => (both p (before hp) _ hy).1) size
  obtain ⟨W,woff,w⟩ := ShareBound.half_interval run sx' xy' yt'
    (fun q hq => (both _ hx q (after hq)).2) size
  exact ⟨V ∪ W,Finset.disjoint_union_left.mpr ⟨voff,woff⟩,
    v.restrict run sx xy yt (Set.Subset.refl _) Finset.subset_union_left,
    w.restrict run sx' xy' yt' (Set.Subset.refl _) Finset.subset_union_right⟩

end
end APulso.CutFlow
