import APulso.TradeMiss

/-! Recover the supplier counts and overlap alternative by
forgetting the fixed list. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows TerminalJoin Set
noncomputable section

variable {u g : ℝ → State} {s T b₀ : ℝ}

/-- Keep both signs of each sampled company member. The two supplier
tests can use different lists. The second has already deducted each
supplier's full credit from the two intervals. -/
theorem missed_suppliers (run : Run u g s T) (miss : ¬ Joins u g s T)
    (old : b₀ ∈ Ico s T) (H : Finset Lattice) (j : ℕ) (jp : 0 < j) (M : ℝ) :
    ∃ a t b L δ : ℝ, b₀ < a ∧ b < T ∧ 0 < δ ∧
    ∃ z : ℝ × ℝ, ∃ S G : Finset Lattice, Disjoint S (withReflections H) ∧
      G ⊆ S ∧ G.card = j ∧ (G.image fun p => ({p,-p} : Finset Lattice)).card = j ∧
      ∃ C : Lattice → ℝ, ∃ k : ℕ,
      CompanyReading u g b₀ a t b L δ M 0 (fun i x => historyCost C 1000000 k (u x) i)
        (1/100) z S ∧
      ∃ e f e' f', z.1 ∈ Ioo e f ∧ z.2 ∈ Ioo e' f' ∧
        Ioo e f ⊆ Ioo a t ∧ Ioo e' f' ⊆ Ioo t b ∧
        ∀ {x y x' y' : ℝ}, x < y → x' < y' → Icc x y ⊆ Ioo e f → Icc x' y' ⊆ Ioo e' f' →
        ∃ I : Trade u s T (withReflections G) 1, ∃ J : Trade u s T (withReflections G) (-1),
          I.a = x ∧ I.b = y ∧ J.a = x' ∧ J.b = y' ∧
          I.Suppliers b₀ (99/100) 103890600 H 0 ∧
            (1/2 ≤ I.overlap J ∨ I.Suppliers b₀ (49/100) 25450600 H (I.credit J)) := by
  obtain ⟨a,t,b,L,δ,start,stop,dp,z,S,G,free,part,count,classes,C,k,read,
      _,e,f,e',f',hx,hy,left,right,_,_,both⟩ :=
    missed_fixed_suppliers run miss old H j jp M 1 zero_lt_one
  exact ⟨a,t,b,L,δ,start,stop,dp,z,S,G,free,part,count,classes,C,k,read,
    e,f,e',f',hx,hy,left,right,both⟩

end
end APulso.CutFlow
