import APulso.CompanyCount

/-! A signed observation, earlier receipts for its three participants,
then earlier receipts for all nine participants of those orders. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Finset
open Set (Ioo Icc)
noncomputable section

variable {ι : Type*} {u g : ℝ → State} {V B C E : Lattice → ℝ} {s b₀ T r A l ε : ℝ}
    {k : ℕ} {J : Finset ι} {H D : Finset Lattice} {i p : ι → Lattice}
    {x : ι → ℝ} {receive : ι → Bool}

def branches (J : Finset ι) := J ×ˢ (univ : Finset (Fin 3))

theorem branches_card (J : Finset ι) : (branches J).card = J.card * 3 := by
  simp [branches]

/-- Ask separately about the output, the transported key and its transporter. -/
def branchKey (i p : ι → Lattice) (j : ι × Fin 3) : Lattice :=
  ![i j.1,p j.1,i j.1-p j.1] j.2

/-- Choose one positive order for each participant before its own deadline. -/
theorem earlier_three (J : Finset ι) (H : Finset Lattice) (i p : ι → Lattice) (x : ι → ℝ)
    (budget : 4*(H.card + 6*J.card) ≤ k)
    (prior : ∀ j ∈ J, EarlierOrder u g s b₀ (x j) B A l ε k (i j) ∧
      EarlierOrder u g s b₀ (x j) B A l ε k (p j) ∧
      EarlierOrder u g s b₀ (x j) B A l ε k (i j-p j)) :
    ∃ w q, (∀ j ∈ branches J, w j ∈ Ioo b₀ (x j.1) ∧
      ∀ a ∈ Icc s b₀, 0 < receiving u g a (w j) (branchKey i p j)) ∧
      FreshOrders u B A (branches J) H (branchKey i p) w (fun _ => true) q := by
  refine earlier_inputs (l := l) (ε := ε) (k := k) (branches J) H (branchKey i p)
    (fun j => x j.1) (by rw [branches_card]; omega) ?_
  rintro ⟨j,n⟩ hj
  obtain ⟨out,key,other⟩ := prior j (mem_product.mp hj).1
  fin_cases n
  · exact out
  · exact key
  · exact other

/-- All three generations can use different allowances. The inputs
recorded here belong to these same choices of orders and dates. -/
def ThirteenUsing (u g : ℝ → State) (s b₀ A : ℝ) (V B C : Lattice → ℝ)
    (J : Finset ι) (H : Finset Lattice) (i : ι → Lattice) (x : ι → ℝ) (receive : ι → Bool)
    (inputs : Finset Lattice) : Prop :=
  ∃ p w q y d,
    FreshOrders u C A J H i x receive p ∧
    (∀ j ∈ branches J, w j ∈ Ioo b₀ (x j.1) ∧
      ∀ a ∈ Icc s b₀, 0 < receiving u g a (w j) (branchKey i p j)) ∧
    FreshOrders u B A (branches J) (H ∪ usedInputs J i p) (branchKey i p) w (fun _ => true) q ∧
    (∀ j ∈ branches (branches J), y j ∈ Ioo b₀ (w j.1) ∧
      ∀ a ∈ Icc s b₀, 0 < receiving u g a (y j) (branchKey (branchKey i p) q j)) ∧
    FreshOrders u V A (branches (branches J))
      (H ∪ usedInputs J i p ∪ usedInputs (branches J) (branchKey i p) q)
      (branchKey (branchKey i p) q) y (fun _ => true) d ∧
    inputs = usedInputs J i p ∪ usedInputs (branches J) (branchKey i p) q ∪
      usedInputs (branches (branches J)) (branchKey (branchKey i p) q) d

theorem ThirteenUsing.count (h : ThirteenUsing u g s b₀ A V B C J H i x receive D) :
    (D.image fun p => ({p,-p} : Finset Lattice)).card = 26 * J.card ∧
    Disjoint (D.image fun p => ({p,-p} : Finset Lattice))
      (H.image fun p => ({p,-p} : Finset Lattice)) := by
  obtain ⟨p,w,q,y,d,hp,_,hq,_,hd,used⟩ := h
  obtain ⟨pcount,poff⟩ := hp.count
  obtain ⟨qcount,qoff⟩ := hq.count
  obtain ⟨dcount,doff⟩ := hd.count
  rw [image_union,Finset.disjoint_union_right] at qoff
  rw [image_union,image_union,Finset.disjoint_union_right,Finset.disjoint_union_right] at doff
  have last := (Finset.disjoint_union_right.mpr ⟨doff.1.2,doff.2⟩).symm
  rw [used,image_union,image_union]
  constructor
  · rw [card_union_of_disjoint last,card_union_of_disjoint qoff.2.symm,pcount,qcount,dcount,
      branches_card,branches_card,branches_card]
    omega
  · exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨poff,qoff.1⟩,doff.1.1⟩

/-- Start with any fresh signed assignment for which the three earlier
receipts are available. Retire all inputs after each generation. -/
theorem FreshOrders.thirteen (principal : FreshOrders u C A J H i x receive p)
    (orders : Orders u g s b₀ T V B A l ε k)
    (budget : 4*(H.card + 26*J.card) ≤ k) (live : ∀ j ∈ J, x j < T)
    (prior : ∀ j ∈ J, EarlierOrder u g s b₀ (x j) B A l ε k (i j) ∧
      EarlierOrder u g s b₀ (x j) B A l ε k (p j) ∧
      EarlierOrder u g s b₀ (x j) B A l ε k (i j-p j)) :
    ∃ D, ThirteenUsing u g s b₀ A V B C J H i x receive D := by
  have c₁ := card_union_le H (usedInputs J i p)
  have c₂ := usedInputs_card J i p
  obtain ⟨w,q,hw,hq⟩ := earlier_three J (H ∪ usedInputs J i p) i p x (by omega) prior
  have c₃ := card_union_le (H ∪ usedInputs J i p) (usedInputs (branches J) (branchKey i p) q)
  have c₄ := usedInputs_card (branches J) (branchKey i p) q
  have c₅ := branches_card J
  obtain ⟨y,d,hy,hd⟩ := earlier_three (u := u) (g := g) (s := s) (b₀ := b₀) (B := V)
    (A := A) (l := l) (ε := ε) (k := k) (branches J)
    (H ∪ usedInputs J i p ∪ usedInputs (branches J) (branchKey i p) q)
    (branchKey i p) q w (by omega) fun j hj =>
      orders.participants ⟨(hw j hj).1.1,(hw j hj).1.2.trans (live _ (mem_product.mp hj).1)⟩
        (hq.present j hj)
  exact ⟨_,p,w,q,y,d,principal,hw,hq,hy,hd,rfl⟩

/-- Only the principal observations use the allowance C. Its implication
need hold only inside this window. Each sampled row costs 52 input
classes across the two dates, plus one retired output. -/
theorem CompanyReading.thirteen {a t b L δ M : ℝ} {z : ℝ × ℝ} {S : Finset Lattice}
    (read : CompanyReading u g r a t b L δ M E (fun i z => historyCost C A k (u z) i) l z S)
    (orders : Orders u g s b₀ T V B A l ε k)
    (top : Orders u g s b₀ T V C A l ε k)
    (prior : ∀ {i x}, x ∈ Ioo a b → Above C A (u x) i → EarlierOrder u g s b₀ x B A l ε k i)
    (stop : b ≤ T) (H F : Finset Lattice) (sub : F ⊆ S)
    (budget : 4*(H.card + 53*F.card) ≤ k) :
    ∃ D, ThirteenUsing u g s b₀ A V B C (F ×ˢ (univ : Finset Bool)) (H ∪ F) Prod.fst
        (fun j => if j.2 then z.1 else z.2) Prod.snd D ∧
      (D.image fun p => ({p,-p} : Finset Lattice)).card = 52 * F.card ∧
      Disjoint (D.image fun p => ({p,-p} : Finset Lattice))
        ((H ∪ F).image fun p => ({p,-p} : Finset Lattice)) := by
  obtain ⟨_,_,_,_,hx,hy,_,_,shared⟩ := read.shared
  obtain ⟨p,hp⟩ := top.fresh_pair (r := r) (z := z.1) (y := z.2) H F (by omega) fun i hi =>
    ⟨(shared i (sub hi) _ hx _ hy).1,(shared i (sub hi) _ hx _ hy).2.1⟩
  have live (j : Lattice × Bool) : (if j.2 then z.1 else z.2) ∈ Ioo a b := by
    have xy := read.early.2.trans read.late.1
    split
    · exact ⟨read.early.1,xy.trans read.late.2⟩
    · exact ⟨read.early.1.trans xy,read.late.2⟩
  have room : 4*((H ∪ F).card + 26*(F ×ˢ (univ : Finset Bool)).card) ≤ k := by
    rw [card_product,card_univ,Fintype.card_bool]
    have := card_union_le H F
    omega
  obtain ⟨D,hD⟩ := hp.thirteen orders room (fun j _ => (live j).2.trans_le stop) fun j hj =>
    let hit := hp.present j hj
    ⟨prior (live j) hit.1,prior (live j) hit.2.1,prior (live j) hit.2.2⟩
  obtain ⟨size,free⟩ := hD.count
  rw [card_product,card_univ,Fintype.card_bool] at size
  exact ⟨D,hD,by omega,free⟩

/-- A single implication on the whole remaining run works on each window. -/
theorem CompanyReading.thirteen_global {a t b L δ M : ℝ} {z : ℝ × ℝ} {S : Finset Lattice}
    (read : CompanyReading u g r a t b L δ M E (fun i z => historyCost C A k (u z) i) l z S)
    (orders : Orders u g s b₀ T V B A l ε k) (top : Orders u g s b₀ T V C A l ε k)
    (prior : ∀ {i x}, x ∈ Ioo b₀ T → Above C A (u x) i → EarlierOrder u g s b₀ x B A l ε k i)
    (start : b₀ ≤ a) (stop : b ≤ T) (H F : Finset Lattice) (sub : F ⊆ S)
    (budget : 4*(H.card + 53*F.card) ≤ k) :
    ∃ D, ThirteenUsing u g s b₀ A V B C (F ×ˢ (univ : Finset Bool)) (H ∪ F) Prod.fst
        (fun j => if j.2 then z.1 else z.2) Prod.snd D ∧
      (D.image fun p => ({p,-p} : Finset Lattice)).card = 52 * F.card ∧
      Disjoint (D.image fun p => ({p,-p} : Finset Lattice))
        ((H ∪ F).image fun p => ({p,-p} : Finset Lattice)) :=
  read.thirteen orders top (fun hx => prior (Set.Ioo_subset_Ioo start stop hx)) stop H F sub budget

/-- Forget the signs only after bounding the number of actual keys. -/
theorem ThirteenUsing.size (h : ThirteenUsing u g s b₀ A V B C J H i x receive D) :
    D.card ≤ 26 * J.card := by
  obtain ⟨p,w,q,y,d,_,_,_,_,_,used⟩ := h
  rw [used]
  have bound := (card_union_le (usedInputs J i p ∪ usedInputs (branches J) (branchKey i p) q)
    (usedInputs (branches (branches J)) (branchKey (branchKey i p) q) d)).trans
    (Nat.add_le_add ((card_union_le ..).trans
      (Nat.add_le_add (usedInputs_card ..) (usedInputs_card ..))) (usedInputs_card ..))
  simp only [branches_card] at bound
  omega

/-- At a common output, collect every order using a named key in
either input slot and in either sign. Their absolute works together
cost less than the prescribed fraction of each matched reading.
The same set of ordered terms works at both observations. -/
theorem CompanyReading.named_inputs {a t b L δ M : ℝ} {z : ℝ × ℝ}
    {S F : Finset Lattice}
    (read : CompanyReading u g r a t b L δ M E (fun i z => historyCost C A k (u z) i) l z S)
    (top : Orders u g s b₀ T V C A l ε k)
    (used : ThirteenUsing u g s b₀ A V B C (F ×ˢ (univ : Finset Bool)) (H ∪ F) Prod.fst
      (fun j => if j.2 then z.1 else z.2) Prod.snd D)
    (budget : 4*(H.card + 53*F.card) ≤ k) :
    ∀ i ∈ S, ∃ W : Finset Lattice, W.card ≤ k ∧
      (∀ p ∉ W, FreshInputs (orderInputs i p) (H ∪ F ∪ D)) ∧
      (∑ p ∈ W, |edge (u z.1) p i|) < l * receiving u g r z.1 i ∧
      (∑ p ∈ W, |edge (u z.2) p i|) < l * matched u g r z.2 i := by
  intro i hi
  obtain ⟨W,size,off⟩ := forbid_inputs i (H ∪ F ∪ D)
  have small : W.card ≤ k := by
    have n := used.size
    rw [card_product,card_univ,Fintype.card_bool] at n
    have all := card_union_le (H ∪ F) D
    have base := card_union_le H F
    omega
  have cheap (v : State) : (∑ p ∈ W, |edge v p i|) ≤ historyCost C A k v i := by
    have an := zero_le_one.trans top.factor
    have nn : 0 ≤ length i := norm_nonneg _
    have cn := top.allowance.nn i
    have cost := mixCost_nn top.allowance v i
    have here := selfMixCost_nn v i
    unfold historyCost inputCost
    exact (edge_list_cost small v i).trans
      ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  obtain ⟨_,_,_,_,hx,hy,_,_,share⟩ := read.shared
  obtain ⟨left,right,_⟩ := share i hi _ hx _ hy
  exact ⟨W,small,off,(cheap _).trans_lt left,(cheap _).trans_lt right⟩

end
end APulso.CutFlow
