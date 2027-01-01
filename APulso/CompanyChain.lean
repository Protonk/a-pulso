import APulso.CompanyFinal
import APulso.HistoryFresh

/-! Read two successive earlier orders from a common row. The three
participants in an earlier order can have different dates for their
own receipts. Each date precedes the order it certifies. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

variable {u g : ℝ → State} {s r b₀ a t b T A l ε L δ M x : ℝ}
    {V B E : Lattice → ℝ} {i : Lattice} {k : ℕ} {S : Finset Lattice} {z : ℝ × ℝ}

/-- First choose an earlier date w. After crossing out any k orders
there, choose an incoming order. All three keys in that order have
receipts on intervals ending at w, with positive contributions before w. -/
def TwoEarlier (u g : ℝ → State) (s b₀ x : ℝ) (V B : Lattice → ℝ)
    (A l ε : ℝ) (k : ℕ) (i : Lattice) : Prop :=
  EarlierOrder u g s b₀ x B A l ε k i ∧
  ∃ w ∈ Ioo b₀ x, (∀ r ∈ Icc s b₀, 0 < receiving u g r w i) ∧
    ∀ H : Finset Lattice, H.card ≤ k →
      ∃ p, Present B A (u w) p i ∧ p ∉ H ∧ 0 < edge (u w) p i ∧
        EarlierOrder u g s b₀ w V A l ε k i ∧
        EarlierOrder u g s b₀ w V A l ε k p ∧
        EarlierOrder u g s b₀ w V A l ε k (i-p)

theorem Orders.branch (orders : Orders u g s b₀ T V B A l ε k) (xt : x < T)
    (first : EarlierOrder u g s b₀ x B A l ε k i) :
    TwoEarlier u g s b₀ x V B A l ε k i := by
  refine ⟨first,?_⟩
  obtain ⟨τ,ht,_,_,w,hw,_,_,gain,kept⟩ := first
  have bw := ht.1.trans_lt hw.1
  refine ⟨w,⟨bw,hw.2⟩,gain,?_⟩
  intro H size
  obtain ⟨_,p,hit,free,pos⟩ := kept H size
  exact ⟨p,hit,free,pos,orders.participants ⟨bw,hw.2.trans xt⟩ hit⟩

theorem CompanyReading.histories
    (read : CompanyReading u g r a t b L δ M E (fun i z => historyCost B A k (u z) i) l z S)
    (orders : Orders u g s b₀ T V B A l ε k)
    (prior : ∀ {i x}, x ∈ Ioo b₀ T → E i < ‖(u x).val i‖^2 → EarlierOrder u g s b₀ x B A l ε k i)
    (start : b₀ ≤ a) (stop : b ≤ T) :
    ∃ d e d' e', z.1 ∈ Ioo d e ∧ z.2 ∈ Ioo d' e' ∧
      Ioo d e ⊆ Ioo a t ∧ Ioo d' e' ⊆ Ioo t b ∧
      ∀ i ∈ S, ∀ x ∈ Ioo d e, ∀ y ∈ Ioo d' e',
        historyCost B A k (u x) i < l * receiving u g r x i ∧
        historyCost B A k (u y) i < l * matched u g r y i ∧
        TwoEarlier u g s b₀ x V B A l ε k i ∧ TwoEarlier u g s b₀ y V B A l ε k i := by
  obtain ⟨d,e,d',e',left,right,lo,hi,shared⟩ := read.shared
  refine ⟨d,e,d',e',left,right,lo,hi,?_⟩
  intro i mem x hx y hy
  obtain ⟨rx,ry,paid,_,growth,_⟩ := shared i mem x hx y hy
  have bx := start.trans_lt (lo hx).1
  have xy := (lo hx).2.trans (hi hy).1
  have yt := (hi hy).2.trans_le stop
  have xt := xy.trans yt
  exact ⟨rx,ry,orders.branch xt (prior ⟨bx,xt⟩ paid),
    orders.branch yt (prior ⟨bx.trans xy,yt⟩ (paid.trans (sub_pos.mp growth)))⟩

end
end APulso.CutFlow
