import APulso.CompanyRead
import APulso.CompanyRelay
import APulso.HistoryMix
import APulso.HistoryTransfer

/-! Charge any finite list of ordered terms against the protected
reading. Compare the same reading to the net across the cut after
including both signs of each row. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Real Finset
open scoped InnerProductSpace
noncomputable section

variable {u g : ℝ → State} {v : State} {C E : Lattice → ℝ} {i : Lattice}
  {F S W H : Finset Lattice} {r a t b L δ M A d l n : ℝ} {k m : ℕ} {z : ℝ × ℝ}

/-- The budget k fixes the scale. The observed list can be longer. -/
theorem edge_list_share (kp : 0 < k) (mp : 0 < m)
    (gate : 2*‖v.val i‖*√(k * Brocot.inputSquares v i) < l*n) (size : W.card ≤ m) :
    ∑ p ∈ W, |edge v p i| < l*√((m:ℝ)/k)*n := by
  have ke : (k:ℝ) ≠ 0 := by positivity
  have eq : √((m:ℝ)/k) * √(k * Brocot.inputSquares v i) = √(m * Brocot.inputSquares v i) := by
    rw [← Real.sqrt_mul (by positivity),← mul_assoc,div_mul_cancel₀ _ ke]
  refine (edge_list_cost size v i).trans_lt ?_
  rw [← eq,← mul_assoc,mul_right_comm,mul_comm l,mul_assoc √((m:ℝ)/k),mul_comm _ √((m:ℝ)/k)]
  exact mul_lt_mul_of_pos_left gate (by positivity)

/-- For earlier receipts the reference amount can be the signed work
at the output itself. -/
theorem input_list_share (allow : Allowance C) (factor : 1 ≤ A) (kp : 0 < k) (mp : 0 < m)
    (gate : inputCost C A k v i < l*n) (size : W.card ≤ m) :
    ∑ p ∈ W, |edge v p i| < l*√((m:ℝ)/k)*n := by
  have an := zero_le_one.trans factor
  have nn : 0 ≤ length i := norm_nonneg _
  have cost := mixCost_nn allow v i
  apply edge_list_share kp mp _ size
  unfold inputCost at gate
  exact (le_add_of_nonneg_left (by positivity)).trans_lt gate

theorem history_list_share (allow : Allowance C) (factor : 1 ≤ A) (kp : 0 < k) (mp : 0 < m)
    (gate : historyCost C A k v i < l*n) (size : W.card ≤ m) :
    ∑ p ∈ W, |edge v p i| < l*√((m:ℝ)/k)*n := by
  have an := zero_le_one.trans factor
  have nn : 0 ≤ length i := norm_nonneg _
  have cn := allow.nn i
  have here := selfMixCost_nn v i
  apply input_list_share allow factor kp mp _ size
  unfold historyCost at gate
  exact (le_add_of_nonneg_right (by positivity)).trans_lt gate

/-- Covering a fraction requires strictly more than the indicated
number of slots per output. -/
theorem share_count {α w : ℝ} (kp : 0 < k) (lp : 0 < l) (np : 0 < n) (ap : 0 ≤ α)
    (budget : w < l*√((m:ℝ)/k)*n) (hit : α*n ≤ w) : (k:ℝ)*α^2/l^2 < m := by
  have small := lt_of_mul_lt_mul_right (hit.trans_lt budget) np.le
  have lt := (div_lt_iff₀' lp).mpr small
  have sq := (Real.lt_sqrt (div_nonneg ap lp.le)).mp lt
  have kr : 0 < (k:ℝ) := by positivity
  exact lt_of_eq_of_lt (by rw [div_pow,mul_div_assoc]) ((lt_div_iff₀' kr).mp sq)

def withReflections (S : Finset Lattice) := S ∪ S.image (fun i => -i)

theorem mem_withReflections : i ∈ withReflections S ↔ i ∈ S ∨ -i ∈ S := by
  simp [withReflections,neg_eq_iff_eq_neg]

theorem withReflections_nonempty (ne : S.Nonempty) : (withReflections S).Nonempty :=
  ne.mono subset_union_left

/-- Count a class only once even if both signs were named. -/
theorem withReflections_card (H : Finset Lattice) :
    (withReflections H).card ≤ 2 * (H.image fun p => ({p,-p} : Finset Lattice)).card := by
  let D := H.image fun p => ({p,-p} : Finset Lattice)
  have sub : withReflections H ⊆ D.biUnion id := by
    intro p hp
    rcases mem_withReflections.mp hp with h|h
    · exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ h,mem_insert_self ..⟩
    · exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ h,by simp⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  have small : ∀ c ∈ D, (id c).card ≤ 2 := by
    intro c hc
    obtain ⟨p,_,rfl⟩ := mem_image.mp hc
    simpa using card_insert_le p ({-p} : Finset Lattice)
  exact (sum_le_sum small).trans_eq (by simp [D,mul_comm])

/-- The denominator n is the matched reading on the specified set.
The net is computed on exactly the same set with orientation d. -/
structure ShareBound (v : State) (F : Finset Lattice) (d l : ℝ) (k : ℕ) (n : ℝ) : Prop where
  direction : |d| = 1
  fraction : 0 < l
  capacity : 0 < k
  pos : 0 < n
  net : n ≤ signedCut v F d
  lists : ∀ {m : ℕ}, 0 < m → ∀ W : Lattice → Finset Lattice, (∀ i ∈ F, (W i).card ≤ m) →
    (∑ i ∈ F, ∑ p ∈ W i, |edge v p i|) < l*√((m:ℝ)/k)*n

theorem ShareBound.cut_pos (h : ShareBound v F d l k n) : 0 < signedCut v F d :=
  h.pos.trans_le h.net

theorem historyCost_neg (allow : Allowance C) (A : ℝ) (k : ℕ) (v : State) (i : Lattice) :
    historyCost C A k v (-i) = historyCost C A k v i := by
  have self : Allowance (fun p => ‖v.val p‖) := by
    refine ⟨by simp [v.property.1.1],fun _ => norm_nonneg _,Brocot.mirror_norm v.property.1,?_⟩
    simpa only [profile,pow_one] using (Brocot.squares v 1 (by decide)).summable
  simp only [historyCost,inputCost,MildState.length_neg,Brocot.mirror_norm v.property.1,
    allow.even,mixCost_neg allow,mixCost_neg self,Brocot.inputSquares_neg]

private theorem work_mirror (v : State) (i : Lattice) :
    LineWork.work v (-i) = LineWork.work v i := by
  rw [work_eq,work_eq,Brocot.rowWork_neg]

private theorem rate_mirror (u g : ℝ → State) (x : ℝ) (i : Lattice) :
    rowRate u g x (-i) = rowRate u g x i := by
  have same : inner ℝ ((u x).val (-i)) ((g x).val (-i)) =
      inner ℝ ((u x).val i) ((g x).val i) := by
    change (inner ℂ ((u x).val (-i)) ((g x).val (-i))).re =
      (inner ℂ ((u x).val i) ((g x).val i)).re
    rw [(u x).property.1.2.1,(g x).property.1.2.1]
    simp [PiLp.inner_apply,conjVec,Fin.sum_univ_three,RCLike.inner_apply,mul_comm]
  rw [rowRate_eq,rowRate_eq,MildState.length_neg,Brocot.mirror_norm (u x).property.1,
    work_mirror,same]

theorem receiving_neg (u g : ℝ → State) (r x : ℝ) (i : Lattice) :
    receiving u g r x (-i) = receiving u g r x i := by
  simp only [receiving,gain,out,sum_singleton,work_mirror,rate_mirror,
    Brocot.mirror_norm (u x).property.1,Brocot.mirror_norm (u r).property.1]

theorem matched_neg (u g : ℝ → State) (r x : ℝ) (i : Lattice) :
    matched u g r x (-i) = matched u g r x i := by
  simp only [matched,gain,out,sum_singleton,work_mirror,rate_mirror,
    Brocot.mirror_norm (u x).property.1,Brocot.mirror_norm (u r).property.1]

private theorem share_of_guards {N : Lattice → ℝ} (allow : Allowance C) (factor : 1 ≤ A)
    (lp : 0 < l) (kp : 0 < k) (unit : |d| = 1) (ne : F.Nonempty)
    (guard : ∀ i ∈ F, historyCost C A k v i < l * N i)
    (bound : ∀ i, 0 < N i → N i ≤ d * LineWork.work v i) :
    ShareBound v F d l k (∑ i ∈ F, N i) := by
  have pos (i) (hi : i ∈ F) : 0 < N i :=
    pos_of_mul_pos_right ((historyCost_nn allow factor k v i).trans_lt (guard i hi)) lp.le
  refine ⟨unit,lp,kp,sum_pos pos ne,?_,?_⟩
  · rw [signedCut,mul_sum]
    exact sum_le_sum fun i hi => bound i (pos i hi)
  intro m mp W size
  rw [mul_sum]
  exact sum_lt_sum_of_nonempty ne fun i hi =>
    history_list_share allow factor kp mp (guard i hi) (size i hi)

private theorem share_pair {x y : ℝ} (allow : Allowance C) (factor : 1 ≤ A)
    (lp : 0 < l) (kp : 0 < k)
    (guards : ∀ i ∈ S, historyCost C A k (u x) i < l * receiving u g r x i ∧
      historyCost C A k (u y) i < l * matched u g r y i)
    (ne : F.Nonempty) (sub : F ⊆ withReflections S) :
    ShareBound (u x) F 1 l k (∑ i ∈ F, receiving u g r x i) ∧
    ShareBound (u y) F (-1) l k (∑ i ∈ F, matched u g r y i) := by
  have both (i) (hi : i ∈ F) : historyCost C A k (u x) i < l * receiving u g r x i ∧
      historyCost C A k (u y) i < l * matched u g r y i := by
    rcases mem_withReflections.mp (sub hi) with h|h
    · exact guards i h
    simpa only [historyCost_neg allow,receiving_neg,matched_neg] using guards (-i) h
  refine ⟨share_of_guards allow factor lp kp (by norm_num) ne (fun i hi => (both i hi).1) ?_,
    share_of_guards allow factor lp kp (by norm_num) ne (fun i hi => (both i hi).2) ?_⟩
  · exact fun _ pos => receiving_le_import pos
  · exact fun _ pos => matched_le_export pos

/-- The list estimates hold throughout both common open intervals.
One may take the original company, its reflection closure or any
nonempty subset of that closure. -/
theorem CompanyReading.shares (read : CompanyReading u g r a t b L δ M E
    (fun i x => historyCost C A k (u x) i) l z S)
    (allow : Allowance C) (factor : 1 ≤ A) (lp : 0 < l) (kp : 0 < k) :
    ∃ e f e' f', z.1 ∈ Set.Ioo e f ∧ z.2 ∈ Set.Ioo e' f' ∧
      Set.Ioo e f ⊆ Set.Ioo a t ∧ Set.Ioo e' f' ⊆ Set.Ioo t b ∧
      ∀ x ∈ Set.Ioo e f, ∀ y ∈ Set.Ioo e' f', ∀ F : Finset Lattice,
        F.Nonempty → F ⊆ withReflections S →
        ShareBound (u x) F 1 l k (∑ i ∈ F, receiving u g r x i) ∧
        ShareBound (u y) F (-1) l k (∑ i ∈ F, matched u g r y i) := by
  obtain ⟨e,f,e',f',hx,hy,left,right,guards⟩ := read.shared
  refine ⟨e,f,e',f',hx,hy,left,right,?_⟩
  intro x xx y yy F ne sub
  exact share_pair allow factor lp kp (fun i hi =>
    let both := guards i hi x xx y yy
    ⟨both.1,both.2.1⟩) ne sub

/-- A cut through whole reflection classes at the two observations. -/
theorem CompanyReading.reflected_shares (read : CompanyReading u g r a t b L δ M E
    (fun i x => historyCost C A k (u x) i) l z S)
    (allow : Allowance C) (factor : 1 ≤ A) (lp : 0 < l) (kp : 0 < k) (ne : S.Nonempty) :
    ShareBound (u z.1) (withReflections S) 1 l k (∑ i ∈ withReflections S, receiving u g r z.1 i) ∧
    ShareBound (u z.2) (withReflections S) (-1) l k (∑ i ∈ withReflections S, matched u g r z.2 i) := by
  obtain ⟨_,_,_,_,hx,hy,_,_,pair⟩ := read.shares allow factor lp kp
  exact pair z.1 hx z.2 hy _ (withReflections_nonempty ne) (Finset.Subset.refl _)

/-- At output i count each crossing order once, even if both input
slots name classes in H. The reverse order has its output outside F. -/
def crossingInputs (F H : Finset Lattice) (i : Lattice) :=
  let D := withReflections H
  (D ∪ D.image (fun p => i-p)) \ F

theorem mem_crossingInputs {p : Lattice} : p ∈ crossingInputs F H i ↔
    (p ∈ withReflections H ∨ i-p ∈ withReflections H) ∧ p ∉ F := by
  have swap (q : Lattice) : i-q = p ↔ q = i-p := by
    constructor
    · intro eq
      rw [← eq,sub_sub_cancel]
    · intro eq
      rw [eq,sub_sub_cancel]
  simp only [crossingInputs,mem_sdiff,mem_union,mem_image,swap,exists_eq_right]

theorem crossingInputs_card (F H : Finset Lattice) (i : Lattice) :
    (crossingInputs F H i).card ≤ 4 * (H.image fun p => ({p,-p} : Finset Lattice)).card := by
  refine ((card_le_card sdiff_subset).trans (card_union_le ..)).trans ?_
  have size := withReflections_card H
  exact (Nat.add_le_add size (card_image_le.trans size)).trans_eq (by omega)

namespace ShareBound

/-- First sum across the cut for each exterior key. Internal orders
have already cancelled in `exterior_sum`. -/
theorem exterior_le (h : ShareBound v F d l k n) (H : Finset Lattice) :
    (∑ p ∈ H, |exteriorWork v F d p|) ≤ ∑ i ∈ F, ∑ p ∈ H \ F, |edge v p i| := by
  rw [sum_comm (s := F)]
  simp only [exteriorWork,Finset.sdiff_eq_filter,sum_filter]
  refine sum_le_sum fun p _ => ?_
  by_cases hp : p ∈ F
  · simp [hp]
  simp only [hp,if_false,not_false_eq_true,if_true,abs_mul,h.direction,one_mul]
  exact abs_sum_le_sum_abs ..

theorem exterior (h : ShareBound v F d l k n) (mp : 0 < m) (size : H.card ≤ m) :
    (∑ p ∈ H, |exteriorWork v F d p|) < l*√((m:ℝ)/k)*n :=
  (h.exterior_le H).trans_lt (h.lists mp (fun _ => H \ F) fun _ _ =>
    (card_le_card sdiff_subset).trans size)

/-- The named transported classes can carry only this share of the
oriented net, even when the budget is exceeded. -/
theorem named (h : ShareBound v F d l k n) (ne : H.Nonempty) :
    (∑ p ∈ withReflections H, |exteriorWork v F d p|) <
      l*√((2 * ((H.image fun p => ({p,-p} : Finset Lattice)).card : ℝ))/k)*signedCut v F d := by
  have pos := card_pos.mpr (withReflections_nonempty ne)
  have bound := h.exterior (pos.trans_le (withReflections_card H)) (withReflections_card H)
  rw [Nat.cast_mul,Nat.cast_ofNat] at bound
  have lp := h.fraction
  exact bound.trans_le (mul_le_mul_of_nonneg_left h.net (by positivity))

/-- Outside the named classes, either net loss or relay covers at
least half of the remaining lower bound. -/
theorem outside (h : ShareBound v F d l k n) (ne : H.Nonempty) :
    let q := l*√((2 * ((H.image fun p => ({p,-p} : Finset Lattice)).card : ℝ))/k)
    ∃ W : Finset Lattice, Disjoint W (F ∪ withReflections H) ∧
      ((1-q)*signedCut v F d/2 < ∑ p ∈ W, lossShare v F d p ∨
       (1-q)*signedCut v F d/2 < ∑ p ∈ W, relayShare v F d p) := by
  dsimp only
  rw [sub_mul,one_mul]
  exact loss_or_relay v F d _ (h.named ne)

/-- At the stated budget, naming a class in either slot allows four
terms per output. Half the reading needs more than 13,250,000 classes. -/
theorem half_inputs (h : ShareBound v F d (1/100) 21200 n)
    (hit : n/2 ≤ ∑ i ∈ F, ∑ p ∈ crossingInputs F H i, |edge v p i|) :
    13250000 < (H.image fun p => ({p,-p} : Finset Lattice)).card := by
  by_contra! small
  have size (i) (_ : i ∈ F) : (crossingInputs F H i).card ≤ 53000000 :=
    (crossingInputs_card F H i).trans (by omega)
  have bound := h.lists (by decide) _ size
  norm_num only [Nat.cast_ofNat] at bound
  linarith only [bound,hit]

/-- Through the transported slot alone, more than 26,500,000
classes are needed even for half of the matched reading. -/
theorem half_crossing (h : ShareBound v F d (1/100) 21200 n)
    (hit : n/2 ≤ ∑ i ∈ F, ∑ p ∈ withReflections H \ F, |edge v p i|) :
    26500000 < (H.image fun p => ({p,-p} : Finset Lattice)).card := by
  by_contra! small
  have size : (withReflections H \ F).card ≤ 53000000 :=
    ((card_le_card sdiff_subset).trans (withReflections_card H)).trans (by omega)
  have bound := h.lists (by decide) (fun _ => withReflections H \ F) fun _ _ => size
  norm_num only [Nat.cast_ofNat] at bound
  linarith only [bound,hit]

theorem half_transported (h : ShareBound v F d (1/100) 21200 n)
    (hit : n/2 ≤ ∑ p ∈ withReflections H, |exteriorWork v F d p|) :
    26500000 < (H.image fun p => ({p,-p} : Finset Lattice)).card :=
  h.half_crossing (hit.trans (h.exterior_le _))

/-- After excluding up to 26,500,000 classes one part alone still
exceeds a quarter of the oriented net. The list of witnesses and the
choice of part can depend on the date. -/
theorem quarter (h : ShareBound v F d (1/100) 21200 n)
    (size : (H.image fun p => ({p,-p} : Finset Lattice)).card ≤ 26500000) :
    ∃ W : Finset Lattice, Disjoint W (F ∪ withReflections H) ∧
      (signedCut v F d/4 < ∑ p ∈ W, lossShare v F d p ∨
       signedCut v F d/4 < ∑ p ∈ W, relayShare v F d p) := by
  have low : (∑ p ∈ withReflections H, |exteriorWork v F d p|) < n/2 :=
    lt_of_not_ge (fun hit => (h.half_transported hit).not_ge size)
  have bound := low.trans_le (div_le_div_of_nonneg_right h.net zero_le_two)
  have part := loss_or_relay v F d _ bound
  rwa [show (signedCut v F d - signedCut v F d / 2)/2 = signedCut v F d/4 by ring] at part

end ShareBound

end
end APulso.CutFlow
