import APulso.CompanyInputs

/-! Count the input classes of the seven orders chosen for each request. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Finset
open Set (Ioo Icc)
noncomputable section

variable {u g : ℝ → State} {s b₀ A : ℝ} {V B : Lattice → ℝ}
    {ι : Type*} {J : Finset ι} {H F D : Finset Lattice} {i p : ι → Lattice}
    {x : ι → ℝ} {receive : ι → Bool}

/-- A fresh history with the exact set of inputs used by its witnesses. -/
def HistoryUsing (u g : ℝ → State) (s b₀ A : ℝ) (V B : Lattice → ℝ)
    (J : Finset ι) (H : Finset Lattice) (i : ι → Lattice) (x : ι → ℝ) (receive : ι → Bool)
    (inputs : Finset Lattice) : Prop :=
  ∃ p w q y d,
    FreshOrders u B A J H i x receive p ∧
    (∀ j ∈ J, w j ∈ Ioo b₀ (x j) ∧ ∀ a ∈ Icc s b₀, 0 < receiving u g a (w j) (i j)) ∧
    FreshOrders u B A J (H ∪ usedInputs J i p) i w (fun _ => true) q ∧
    (∀ j ∈ J ×ˢ (univ : Finset (Fin 5)), y j ∈ Ioo b₀ (dueDates x w j) ∧
      ∀ a ∈ Icc s b₀, 0 < receiving u g a (y j) (obligations i p q j)) ∧
    FreshOrders u V A (J ×ˢ (univ : Finset (Fin 5))) (H ∪ usedInputs J i p ∪ usedInputs J i q)
      (obligations i p q) y (fun _ => true) d ∧
    inputs = usedInputs J i p ∪ usedInputs J i q ∪
      usedInputs (J ×ˢ (univ : Finset (Fin 5))) (obligations i p q) d

theorem HistoryUsing.fresh (h : HistoryUsing u g s b₀ A V B J H i x receive D) :
    FreshHistory u g s b₀ A V B J H i x receive := by
  obtain ⟨p,w,q,y,d,hp,hw,hq,hy,hd,_⟩ := h
  exact ⟨p,w,q,y,d,hp,hw,hq,hy,hd⟩

private def keyClass (p : Lattice) : Finset Lattice := {p,-p}

private theorem same_class {q p : Lattice} (eq : keyClass p = keyClass q) : p = q ∨ p = -q := by
  have mem : p ∈ keyClass q := eq ▸ (show p ∈ keyClass p from mem_insert_self ..)
  simpa only [keyClass,mem_insert,mem_singleton] using mem

private theorem separate_classes (h : FreshInputs F H) :
    Disjoint (F.image keyClass) (H.image keyClass) := by
  refine Finset.disjoint_left.mpr ?_
  intro c hc hd
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hd
  rcases same_class eq with rfl|rfl
  · exact (h _ hz).1 hq
  · exact (h _ hz).2 hq

private theorem input_count (h : FreshOrders u B A J H i x receive p) :
    ((usedInputs J i p).image keyClass).card = 2 * J.card ∧
    Disjoint ((usedInputs J i p).image keyClass) (H.image keyClass) := by
  let names (j : ι) := (orderInputs (i j) (p j)).image keyClass
  have apart : (J : Set ι).PairwiseDisjoint names := fun j hj m hm ne =>
    separate_classes (h.apart j hj m hm ne)
  have size (j) (hj : j ∈ J) : (names j).card = 2 := by
    rw [show names j = (orderInputs (i j) (p j)).image keyClass from rfl,orderInputs,
      image_insert,image_singleton]
    apply card_pair
    intro eq
    exact (same_class eq.symm).elim (h.distinct hj).1 (h.distinct hj).2
  constructor
  · have eq : (usedInputs J i p).image keyClass = J.biUnion names := Finset.biUnion_image
    rw [eq,card_biUnion apart,Finset.sum_congr rfl size]
    simp [Nat.mul_comm]
  · apply separate_classes
    intro q hq
    obtain ⟨j,hj,m⟩ := mem_biUnion.mp hq
    exact h.outside j hj q m

/-- Each signed order uses two input classes, both outside the retired list. -/
theorem FreshOrders.count (h : FreshOrders u B A J H i x receive p) :
    ((usedInputs J i p).image fun q => ({q,-q} : Finset Lattice)).card = 2 * J.card ∧
    Disjoint ((usedInputs J i p).image fun q => ({q,-q} : Finset Lattice))
      (H.image fun q => ({q,-q} : Finset Lattice)) :=
  input_count h

theorem HistoryUsing.count (h : HistoryUsing u g s b₀ A V B J H i x receive D) :
    (D.image fun p => ({p,-p} : Finset Lattice)).card = 14 * J.card ∧
    Disjoint (D.image fun p => ({p,-p} : Finset Lattice))
      (H.image fun p => ({p,-p} : Finset Lattice)) := by
  obtain ⟨p,w,q,y,d,hp,_,hq,_,hd,used⟩ := h
  change (D.image keyClass).card = 14 * J.card ∧ Disjoint (D.image keyClass) (H.image keyClass)
  obtain ⟨pcount,poff⟩ := input_count hp
  obtain ⟨qcount,qoff⟩ := input_count hq
  obtain ⟨dcount,doff⟩ := input_count hd
  rw [image_union,Finset.disjoint_union_right] at qoff
  rw [image_union,image_union,Finset.disjoint_union_right,Finset.disjoint_union_right] at doff
  have last := (Finset.disjoint_union_right.mpr ⟨doff.1.2,doff.2⟩).symm
  rw [used,image_union,image_union]
  constructor
  · rw [card_union_of_disjoint last,card_union_of_disjoint qoff.2.symm,pcount,qcount,dcount,
      card_product,card_univ,Fintype.card_fin]
    omega
  · exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨poff,qoff.1⟩,doff.1.1⟩

theorem FreshHistory.count (h : FreshHistory u g s b₀ A V B J H i x receive) :
    ∃ D, HistoryUsing u g s b₀ A V B J H i x receive D ∧
      (D.image fun p => ({p,-p} : Finset Lattice)).card = 14 * J.card ∧
      Disjoint (D.image fun p => ({p,-p} : Finset Lattice))
        (H.image fun p => ({p,-p} : Finset Lattice)) := by
  obtain ⟨p,w,q,y,d,hp,hw,hq,hy,hd⟩ := h
  let D := usedInputs J i p ∪ usedInputs J i q ∪
    usedInputs (J ×ˢ (univ : Finset (Fin 5))) (obligations i p q) d
  have same : HistoryUsing u g s b₀ A V B J H i x receive D :=
    ⟨p,w,q,y,d,hp,hw,hq,hy,hd,rfl⟩
  exact ⟨D,same,same.count⟩

end
end APulso.CutFlow
