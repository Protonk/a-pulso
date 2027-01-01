import APulso.CompanyChain

/-! Choose input names without repetition across the two earlier
generations as well as across the principal observations. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

open Finset

variable {ι : Type*} {u g : ℝ → State} {V B E : Lattice → ℝ} {s b₀ T r A l ε : ℝ}
    {k : ℕ} {J : Finset ι} {H : Finset Lattice} {i : ι → Lattice} {x : ι → ℝ}
    {receive : ι → Bool}

/-- Earlier dates can vary between requests. At each of them keep
a positive order outside the retired names and every other input. -/
theorem earlier_inputs (J : Finset ι) (H : Finset Lattice) (i : ι → Lattice)
    (x : ι → ℝ) (budget : 4*(H.card + 2*J.card) ≤ k)
    (prior : ∀ j ∈ J, EarlierOrder u g s b₀ (x j) B A l ε k (i j)) :
    ∃ w p, (∀ j ∈ J, w j ∈ Ioo b₀ (x j) ∧ ∀ a ∈ Icc s b₀, 0 < receiving u g a (w j) (i j)) ∧
      FreshOrders u B A J H i w (fun _ => true) p := by
  have ready (j) (hj : j ∈ J) : ∃ w ∈ Ioo b₀ (x j),
      (∀ a ∈ Icc s b₀, 0 < receiving u g a w (i j)) ∧
      ∀ D : Finset Lattice, D.card ≤ k →
        ∃ p, Present B A (u w) p (i j) ∧ p ∉ D ∧ 0 < edge (u w) p (i j) := by
    obtain ⟨τ,ht,_,_,w,hw,_,_,paid,good⟩ := prior j hj
    exact ⟨w,⟨ht.1.trans_lt hw.1,hw.2⟩,paid,fun D size => (good D size).2⟩
  choose! w time paid free using ready
  obtain ⟨p,hp⟩ := fresh_orders_of_choices (u := u) (B := B) (A := A)
    J H i w (fun _ => true) budget free
  exact ⟨w,p,fun j hj => ⟨time j hj,paid j hj⟩,hp⟩

def usedInputs (J : Finset ι) (i p : ι → Lattice) :=
  J.biUnion (fun j => orderInputs (i j) (p j))

theorem usedInputs_card (J : Finset ι) (i p : ι → Lattice) :
    (usedInputs J i p).card ≤ 2 * J.card := by
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum (fun j (_ : j ∈ J) => show (orderInputs (i j) (p j)).card ≤ 2 from
    (card_insert_le ..).trans (by rw [Finset.card_singleton]))).trans_eq ?_
  simp [Nat.mul_comm]

/-- Two inputs at the observation, then all three participants in the
earlier receipt of its output. -/
def obligations (i p q : ι → Lattice) (j : ι × Fin 5) : Lattice :=
  ![p j.1, i j.1-p j.1, i j.1, q j.1, i j.1-q j.1] j.2

def dueDates (x w : ι → ℝ) (j : ι × Fin 5) : ℝ :=
  if j.2 < 2 then x j.1 else w j.1

/-- Each request has seven orders with fourteen new input classes.
The line of descent through an input need not use the same dates as
the one through the output. -/
def FreshHistory (u g : ℝ → State) (s b₀ A : ℝ) (V B : Lattice → ℝ)
    (J : Finset ι) (H : Finset Lattice) (i : ι → Lattice) (x : ι → ℝ) (receive : ι → Bool) : Prop :=
  ∃ p w q y d,
    FreshOrders u B A J H i x receive p ∧
    (∀ j ∈ J, w j ∈ Ioo b₀ (x j) ∧ ∀ a ∈ Icc s b₀, 0 < receiving u g a (w j) (i j)) ∧
    FreshOrders u B A J (H ∪ usedInputs J i p) i w (fun _ => true) q ∧
    (∀ j ∈ J ×ˢ (univ : Finset (Fin 5)), y j ∈ Ioo b₀ (dueDates x w j) ∧
      ∀ a ∈ Icc s b₀, 0 < receiving u g a (y j) (obligations i p q j)) ∧
    FreshOrders u V A (J ×ˢ (univ : Finset (Fin 5))) (H ∪ usedInputs J i p ∪ usedInputs J i q)
      (obligations i p q) y (fun _ => true) d

theorem Orders.fresh_history (orders : Orders u g s b₀ T V B A l ε k)
    (J : Finset ι) (H : Finset Lattice) (i : ι → Lattice) (x : ι → ℝ)
    (receive : ι → Bool) (budget : 4*(H.card+14*J.card) ≤ k)
    (live : ∀ j ∈ J, x j ∈ Ioo b₀ T)
    (prior : ∀ j ∈ J, EarlierOrder u g s b₀ (x j) B A l ε k (i j))
    (guard : ∀ j ∈ J, historyCost B A k (u (x j)) (i j) <
      l*(if receive j then receiving u g r (x j) (i j) else matched u g r (x j) (i j))) :
    FreshHistory u g s b₀ A V B J H i x receive := by
  obtain ⟨p,hp⟩ := orders.fresh_orders J H i x receive (by omega) guard
  have c₁ := card_union_le H (usedInputs J i p)
  have c₂ := usedInputs_card J i p
  obtain ⟨w,q,hw,hq⟩ := earlier_inputs J (H ∪ usedInputs J i p) i x (by omega) prior
  have c₃ := card_union_le (H ∪ usedInputs J i p) (usedInputs J i q)
  have c₄ := usedInputs_card J i q
  let D := J ×ˢ (univ : Finset (Fin 5))
  have size : D.card = J.card * 5 := by simp [D]
  have next (j : ι × Fin 5) (hj : j ∈ D) :
      EarlierOrder u g s b₀ (dueDates x w j) V A l ε k (obligations i p q j) := by
    rcases j with ⟨j,n⟩
    have mem := (mem_product.mp hj).1
    have atX := orders.participants (live j mem) (hp.present j mem)
    have ws := (hw j mem).1
    have atW := orders.participants ⟨ws.1,ws.2.trans (live j mem).2⟩ (hq.present j mem)
    fin_cases n
    · exact atX.2.1
    · exact atX.2.2
    · exact atW.1
    · exact atW.2.1
    · exact atW.2.2
  obtain ⟨y,d,hy,hd⟩ := earlier_inputs D (H ∪ usedInputs J i p ∪ usedInputs J i q)
    (obligations i p q) (dueDates x w) (by omega) next
  exact ⟨p,w,q,y,d,hp,hw,hq,hy,hd⟩

/-- Sample any F from the simultaneous company. At each of its two
dates the seven transfers for each row have fresh input names, even
against the other date. Exclude the sample and H from the inputs. -/
theorem CompanyReading.fresh_history {a t b L δ M : ℝ} {z : ℝ × ℝ} {S : Finset Lattice}
    (read : CompanyReading u g r a t b L δ M E (fun i z => historyCost B A k (u z) i) l z S)
    (orders : Orders u g s b₀ T V B A l ε k)
    (prior : ∀ {i x}, x ∈ Ioo b₀ T → E i < ‖(u x).val i‖^2 → EarlierOrder u g s b₀ x B A l ε k i)
    (start : b₀ ≤ a) (stop : b ≤ T) (H F : Finset Lattice) (sub : F ⊆ S)
    (budget : 4*(H.card + 29*F.card) ≤ k) :
    FreshHistory u g s b₀ A V B (F ×ˢ (univ : Finset Bool)) (H ∪ F) Prod.fst
      (fun j => if j.2 then z.1 else z.2) Prod.snd := by
  obtain ⟨_,_,_,_,hx,hy,_,_,atDates⟩ := read.histories orders prior start stop
  have bx := start.trans_lt read.early.1
  have xy := read.early.2.trans read.late.1
  have yt := read.late.2.trans_le stop
  refine orders.fresh_history (r := r) _ _ _ _ _ ?_ ?_ ?_ ?_
  · rw [card_product,card_univ,Fintype.card_bool]
    have := card_union_le H F
    omega
  · rintro ⟨i,yes⟩ _
    cases yes
    · exact ⟨bx.trans xy,yt⟩
    exact ⟨bx,xy.trans yt⟩
  · rintro ⟨i,yes⟩ hi
    obtain ⟨_,_,first,second⟩ := atDates i (sub (mem_product.mp hi).1) _ hx _ hy
    cases yes
    · exact second.1
    exact first.1
  · rintro ⟨i,yes⟩ hi
    obtain ⟨first,second,_⟩ := atDates i (sub (mem_product.mp hi).1) _ hx _ hy
    cases yes
    · exact second
    exact first

/-- Choose one representative of each of j classes up to reflection. -/
theorem sample_classes {S : Finset Lattice} {j : ℕ}
    (many : j < (S.image fun p => ({p,-p} : Finset Lattice)).card) :
    ∃ F ⊆ S, F.card = j ∧ (F.image fun p => ({p,-p} : Finset Lattice)).card = j := by
  let c (p : Lattice) := ({p,-p} : Finset Lattice)
  obtain ⟨G,sub,size⟩ := exists_subset_card_eq many.le
  have pick (k) (hk : k ∈ G) : ∃ p ∈ S, c p = k := mem_image.mp (sub hk)
  choose! f inside right using pick
  have image : (G.image f).image c = G := by
    rw [Finset.image_image]
    exact (Finset.image_congr (g := id) right).trans (Finset.image_id ..)
  have inj : Set.InjOn f G := by
    intro k hk m hm eq
    exact (right k hk).symm.trans ((congrArg c eq).trans (right m hm))
  exact ⟨_,image_subset_iff.mpr inside,(card_image_of_injOn inj).trans size,
    (congrArg Finset.card image).trans size⟩

/-- Choose one representative in each of j classes in the company.
At both dates all the sampled orders and their earlier witnesses
avoid H, the sample and the input classes already used. The rate
bounds belong to the entire company S. -/
theorem missed_fresh_histories (run : Run u g s T) (hr : r ∈ Ico s T) (miss : ¬ Joins u g s T)
    (hb : b₀ ∈ Ico s T) (ha : 1 ≤ A) (hl : l ∈ Ioo (0:ℝ) 1) (he : ε ∈ Ioo (0:ℝ) 1)
    (H : Finset Lattice) (j : ℕ) (M : ℝ) :
    let k := 4*(H.card + 29*j)
    ∃ V B E, Orders u g s b₀ T V B A l ε k ∧
      ∃ a t b L δ, max r b₀ < a ∧ a < t ∧ t < b ∧ b < T ∧ 0 < δ ∧
      ∃ z S, CompanyReading u g r a t b L δ M E (fun i z => historyCost B A k (u z) i) l z S ∧
        Disjoint S (H ∪ H.image (fun p => -p)) ∧
        ∃ F ⊆ S, F.card = j ∧ (F.image fun p => ({p,-p} : Finset Lattice)).card = j ∧
          FreshHistory u g s b₀ A V B (F ×ˢ (univ : Finset Bool)) (H ∪ F) Prod.fst
            (fun q => if q.2 then z.1 else z.2) Prod.snd := by
  obtain ⟨_,_,δ,_,_,_,_,dp,_,_,next⟩ := missed_orders run hr miss
  obtain ⟨V,B,E,orders,prior,choose⟩ := next b₀ hb A ha l hl ε he (4*(H.card+29*j))
  obtain ⟨a,t,b,aa,at',tb,bt,G,free,block⟩ := choose r ⟨le_rfl,hr.2⟩ H j M
  obtain ⟨L,_,z,S,sg,many,read,_⟩ := block.read
  obtain ⟨F,sub,size,distinct⟩ := sample_classes many
  exact ⟨V,B,E,orders,a,t,b,L,δ,aa,at',tb,bt,dp,z,S,read,free.mono_left sg,F,sub,size,distinct,
    read.fresh_history orders prior (le_trans (le_max_right ..) aa.le) bt.le H F sub (by rw [size])⟩

end
end APulso.CutFlow
