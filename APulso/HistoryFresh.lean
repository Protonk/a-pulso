import APulso.HistoryOrders
import APulso.ParallelRows

/-! Choose one signed transfer per request. Both input keys and both
reflections are unavailable to all other requests. Requests can name
the same output or date more than once. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open TerminalRows Finset Filter
open scoped Topology
noncomputable section

variable {ι : Type*} {u g : ℝ → State} {V B : Lattice → ℝ} {s b₀ T r A l ε : ℝ}
    {k : ℕ} {requests : Finset ι} {H : Finset Lattice} {i p : ι → Lattice}
    {x : ι → ℝ} {receive : ι → Bool}

/-- The transported key and its transporter at a specified output. -/
def orderInputs (i p : Lattice) : Finset Lattice := {p,i-p}

/-- No key of F, in either sign, belongs to H. -/
def FreshInputs (F H : Finset Lattice) : Prop :=
  ∀ p ∈ F, p ∉ H ∧ -p ∉ H

theorem FreshInputs.symm {F : Finset Lattice} (h : FreshInputs F H) : FreshInputs H F := by
  intro q hq
  refine ⟨fun mem => (h q mem).1 hq,fun mem => (h (-q) mem).2 ?_⟩
  rwa [neg_neg]

theorem FreshInputs.mono {F G : Finset Lattice} (h : FreshInputs F H) (sub : G ⊆ H) :
    FreshInputs F G :=
  fun p hp => ⟨fun mem => (h p hp).1 (sub mem),fun mem => (h p hp).2 (sub mem)⟩

/-- An order with nonzero work has nonparallel inputs by incompressibility. -/
theorem edge_nonparallel {v : State} {p i : Lattice} (hit : edge v p i ≠ 0) :
    ThinPlane.cross p (i-p) ≠ 0 := by
  intro same
  apply hit
  by_cases hp : p = 0
  · simp [hp,edge,Brocot.incoming,projection,advectTerm,v.property.1.1]
  have zero := ParallelRows.transverse (j := p) (p := i-p) (q := p) hp v
    ((CyclicSheets.mem_parallel ..).mpr same)
    (by simp [CyclicSheets.mem_parallel,ThinPlane.cross,mul_comm])
  simp [edge,Brocot.incoming,projection,advectTerm,zero]

/-- The Boolean is true for a receipt and false for a gift. -/
structure FreshOrders (u : ℝ → State) (B : Lattice → ℝ) (A : ℝ)
    (requests : Finset ι) (H : Finset Lattice) (i : ι → Lattice) (x : ι → ℝ)
    (receive : ι → Bool) (p : ι → Lattice) : Prop where
  present : ∀ j ∈ requests, Present B A (u (x j)) (p j) (i j)
  sign : ∀ j ∈ requests, if receive j then 0 < edge (u (x j)) (p j) (i j)
    else edge (u (x j)) (p j) (i j) < 0
  outside : ∀ j ∈ requests, FreshInputs (orderInputs (i j) (p j)) H
  apart : ∀ j ∈ requests, ∀ m ∈ requests, j ≠ m →
    FreshInputs (orderInputs (i j) (p j)) (orderInputs (i m) (p m))

theorem FreshOrders.nonparallel (h : FreshOrders u B A requests H i x receive p)
    {j : ι} (hj : j ∈ requests) : ThinPlane.cross (p j) (i j-p j) ≠ 0 := by
  apply edge_nonparallel (v := u (x j))
  have sign := h.sign j hj
  split at sign
  · exact sign.ne'
  · exact sign.ne

theorem FreshOrders.distinct (h : FreshOrders u B A requests H i x receive p)
    {j : ι} (hj : j ∈ requests) : i j-p j ≠ p j ∧ i j-p j ≠ -(p j) := by
  have ne := h.nonparallel hj
  constructor <;> intro eq <;> apply ne <;> rw [eq] <;>
    simp [ThinPlane.cross,mul_comm]

/-- Block each forbidden key in either sign, in either input slot.
The resulting deletion list uses transported keys only. -/
theorem forbid_inputs (i : Lattice) (H : Finset Lattice) :
    ∃ S : Finset Lattice, S.card ≤ 4*H.card ∧ ∀ p ∉ S, FreshInputs (orderInputs i p) H := by
  let D := H ∪ H.image (fun q => -q)
  have hd : D.card ≤ 2*H.card :=
    (card_union_le ..).trans ((Nat.add_le_add_left card_image_le _).trans_eq (two_mul _).symm)
  refine ⟨D ∪ D.image (fun q => i-q),?_,?_⟩
  · refine (card_union_le ..).trans ((Nat.add_le_add hd (card_image_le.trans hd)).trans ?_)
    omega
  intro p hp q hq
  have free : q ∉ D := by
    rcases mem_insert.mp hq with rfl|other
    · exact fun mem => hp (mem_union_left _ mem)
    rw [mem_singleton.mp other]
    exact fun mem => hp (mem_union_right _ (mem_image.mpr ⟨_,mem,sub_sub_cancel i p⟩))
  exact ⟨fun mem => free (mem_union_left _ mem),
    fun mem => free (mem_union_right _ (mem_image.mpr ⟨_,mem,neg_neg q⟩))⟩

/-- Add a chosen order to an assignment that already avoided its inputs. -/
private theorem FreshOrders.insert [DecidableEq ι] {j : ι} {a : Lattice}
    (h : FreshOrders u B A requests (H ∪ orderInputs (i j) a) i x receive p)
    (off : j ∉ requests) (present : Present B A (u (x j)) a (i j))
    (sign : if receive j then 0 < edge (u (x j)) a (i j) else edge (u (x j)) a (i j) < 0)
    (free : FreshInputs (orderInputs (i j) a) H) :
    FreshOrders u B A (insert j requests) H i x receive (Function.update p j a) := by
  have away (m) (hm : m ∈ requests) : Function.update p j a m = p m :=
    Function.update_of_ne (fun eq : m = j => off (eq ▸ hm)) _ _
  constructor
  · intro m hm
    rcases mem_insert.mp hm with rfl|old
    · rwa [Function.update_self]
    rw [away m old]
    exact h.present m old
  · intro m hm
    rcases mem_insert.mp hm with rfl|old
    · rwa [Function.update_self]
    rw [away m old]
    exact h.sign m old
  · intro m hm
    rcases mem_insert.mp hm with rfl|old
    · rwa [Function.update_self]
    rw [away m old]
    exact (h.outside m old).mono subset_union_left
  intro m hm n hn ne
  rcases mem_insert.mp hm with rfl|om
  · have on := (mem_insert.mp hn).resolve_left ne.symm
    rw [Function.update_self,away n on]
    exact ((h.outside n on).mono subset_union_right).symm
  rcases mem_insert.mp hn with rfl|on
  · rw [away m om,Function.update_self]
    exact (h.outside m om).mono subset_union_right
  rw [away m om,away n on]
  exact h.apart m om n on ne

/-- For each request, a signed order must still be available after
any allowed list of deletions. The request dates are already fixed. -/
theorem fresh_orders_of_choices (requests : Finset ι) (H : Finset Lattice)
    (i : ι → Lattice) (x : ι → ℝ) (receive : ι → Bool) (budget : 4*(H.card + 2*requests.card) ≤ k)
    (guard : ∀ j ∈ requests, ∀ S : Finset Lattice, S.card ≤ k →
      ∃ a, Present B A (u (x j)) a (i j) ∧ a ∉ S ∧
        (if receive j then 0 < edge (u (x j)) a (i j) else edge (u (x j)) a (i j) < 0)) :
    ∃ p, FreshOrders u B A requests H i x receive p := by
  classical
  induction requests using Finset.induction_on generalizing H with
  | empty => exact ⟨fun _ => 0,by constructor <;> simp⟩
  | @insert j R off ih =>
    rw [card_insert_of_notMem off] at budget
    obtain ⟨S,size,free⟩ := forbid_inputs (i j) H
    have sk : S.card ≤ k := by omega
    obtain ⟨a,above,mem,sign⟩ := guard j (mem_insert_self ..) S sk
    have count : (orderInputs (i j) a).card ≤ 2 :=
      (card_insert_le ..).trans (by rw [card_singleton])
    have room : 4*((H ∪ orderInputs (i j) a).card + 2*R.card) ≤ k := by
      have := card_union_le H (orderInputs (i j) a)
      omega
    obtain ⟨p,prior⟩ := ih _ room fun m hm => guard m (mem_insert_of_mem hm)
    exact ⟨_,prior.insert off above sign (free a mem)⟩

/-- The requests can name arbitrary outputs and dates, with either
sign at each. After a choice, retire both inputs for all remaining
requests. No uniform bound on the size of a single edge is needed. -/
theorem Orders.fresh_orders (h : Orders u g s b₀ T V B A l ε k)
    (requests : Finset ι) (H : Finset Lattice) (i : ι → Lattice) (x : ι → ℝ)
    (receive : ι → Bool) (budget : 4*(H.card + 2*requests.card) ≤ k)
    (guard : ∀ j ∈ requests, historyCost B A k (u (x j)) (i j) <
      l * (if receive j then receiving u g r (x j) (i j) else matched u g r (x j) (i j))) :
    ∃ p, FreshOrders u B A requests H i x receive p := by
  refine fresh_orders_of_choices requests H i x receive budget ?_
  intro j hj S sk
  have read := guard j hj
  by_cases yes : receive j = true
  · simp only [if_pos yes] at read ⊢
    exact (h.receiving_order read sk).2.2
  simp only [if_neg yes] at read ⊢
  exact (h.matched_order read sk).2.2

/-- Ask for a receipt and a gift at each selected output. Block the
outputs themselves in both input slots, along with the retired list H. -/
theorem Orders.fresh_pair (h : Orders u g s b₀ T V B A l ε k) {z y : ℝ}
    (H F : Finset Lattice) (budget : 4*(H.card + 5*F.card) ≤ k)
    (guard : ∀ q ∈ F, historyCost B A k (u z) q < l * receiving u g r z q ∧
      historyCost B A k (u y) q < l * matched u g r y q) :
    ∃ p, FreshOrders u B A (F ×ˢ (univ : Finset Bool)) (H ∪ F) Prod.fst
      (fun j => if j.2 then z else y) Prod.snd p := by
  refine h.fresh_orders (r := r) _ _ _ _ _ ?_ ?_
  · rw [card_product,card_univ,Fintype.card_bool]
    have := card_union_le H F
    omega
  rintro ⟨q,side⟩ hq
  have both := guard q (mem_product.mp hq).1
  cases side
  · exact both.2
  · exact both.1

/-- Keep this assignment while the requested dates move independently
in a neighborhood of the original dates. -/
theorem FreshOrders.near (h : FreshOrders u B A requests H i x receive p)
    (run : Run u g s T) (live : ∀ j ∈ requests, x j ∈ Set.Ioo s T) :
    ∀ᶠ y in 𝓝 x, FreshOrders u B A requests H i y receive p := by
  have each (j) (hj : j ∈ requests) : ∀ᶠ z in 𝓝 (x j),
      Present B A (u z) (p j) (i j) ∧
        (if receive j then 0 < edge (u z) (p j) (i j) else edge (u z) (p j) (i j) < 0) := by
    obtain ⟨sx,xt⟩ := live j hj
    have high (q) (hit : Above B A (u (x j)) q) : ∀ᶠ z in 𝓝 (x j), Above B A (u z) q :=
      ((run.lipschitz q).continuousOn.norm.continuousAt
        (Ico_mem_nhds sx xt)).tendsto.eventually_const_lt hit
    have work := ((continuous run (p j) (i j)).continuousAt (Ioo_mem_nhds sx xt)).tendsto
    obtain ⟨a,b,c⟩ := h.present j hj
    refine ((high _ a).and ((high _ b).and (high _ c))).and ?_
    have sign := h.sign j hj
    by_cases yes : receive j = true
    · simp only [if_pos yes] at sign ⊢
      exact work.eventually_const_lt sign
    simp only [if_neg yes] at sign ⊢
    exact work.eventually_lt_const sign
  have all : ∀ᶠ y in 𝓝 x, ∀ j ∈ requests, Present B A (u (y j)) (p j) (i j) ∧
      (if receive j then 0 < edge (u (y j)) (p j) (i j) else edge (u (y j)) (p j) (i j) < 0) :=
    (eventually_all_finset requests).mpr fun j hj =>
      (continuous_apply j).continuousAt.tendsto.eventually (each j hj)
  exact all.mono fun _ hy => ⟨fun j hj => (hy j hj).1,fun j hj => (hy j hj).2,h.outside,h.apart⟩

/-- When the two signs share two observation dates, the same inputs
work throughout two common open intervals inside the original block. -/
theorem FreshOrders.intervals {a t b z y : ℝ}
    (h : FreshOrders u B A requests H i (fun j => if receive j then z else y) receive p)
    (run : Run u g s T) (sa : s ≤ a) (bt : b ≤ T)
    (hz : z ∈ Set.Ioo a t) (hy : y ∈ Set.Ioo t b) :
    ∃ c d c' d', z ∈ Set.Ioo c d ∧ y ∈ Set.Ioo c' d' ∧
      Set.Ioo c d ⊆ Set.Ioo a t ∧ Set.Ioo c' d' ⊆ Set.Ioo t b ∧
      ∀ z' ∈ Set.Ioo c d, ∀ y' ∈ Set.Ioo c' d',
        FreshOrders u B A requests H i (fun j => if receive j then z' else y') receive p := by
  let f (q : ℝ × ℝ) (j : ι) := if receive j then q.1 else q.2
  have cf : Continuous f := by
    refine continuous_pi fun j => ?_
    unfold f
    by_cases hit : receive j = true
    · simp only [if_pos hit]
      exact continuous_fst
    simp only [if_neg hit]
    exact continuous_snd
  have live (j : ι) (_ : j ∈ requests) : f (z,y) j ∈ Set.Ioo s T := by
    have zy := hz.2.trans hy.1
    have sz := sa.trans_lt hz.1
    have yt := hy.2.trans_le bt
    unfold f
    split
    · exact ⟨sz,zy.trans yt⟩
    · exact ⟨sz.trans zy,yt⟩
  have near : ∀ᶠ q in 𝓝 (z,y), FreshOrders u B A requests H i (f q) receive p :=
    (cf.continuousAt (x := (z,y))).tendsto.eventually
      (p := fun x => FreshOrders u B A requests H i x receive p) (h.near run live)
  obtain ⟨U,hu,W,hw,sub⟩ := mem_nhds_prod_iff.mp near
  obtain ⟨c,d,lc,left⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem (Ioo_mem_nhds hz.1 hz.2) hu)
  obtain ⟨c',d',rc,right⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem (Ioo_mem_nhds hy.1 hy.2) hw)
  exact ⟨c,d,c',d',lc,rc,fun _ hx => (left hx).1,fun _ hx => (right hx).1,
    fun z' hz' y' hy' => sub (a := (z',y')) ⟨(left hz').2,(right hy').2⟩⟩

end
end APulso.CutFlow
