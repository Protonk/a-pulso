import APulso.Thirteen
import APulso.CompanySequence

/-! Retire the inputs of thirteen orders per signed observation.
At the next step all their dates are part of the old record. -/

namespace APulso.CutFlow
open Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows TerminalJoin Real Set
noncomputable section

/-- At both dates of the same reading, retain the thirteen orders
for each sampled row. The window allowance C covers B. Each participant
passing C on the window has a prior receipt using B. The list D is
exactly the set of input names of the chosen orders. The terms
using these names or the sample as inputs are jointly small. -/
def ThirteenSample (u g : ℝ → State) (s r b₀ T η μ δ κ χ : ℝ)
    (req : CompanyRequest) (H : Finset Lattice) (f : ReadingBlock) (D : Finset Lattice) : Prop :=
  let A := req.multiple
  let l := req.tolerance
  let ε := req.error
  let k := req.erase
  let cls := fun p => ({p,-p} : Finset Lattice)
  ∃ V B C, Orders u g s b₀ T V B A l ε k ∧ Orders u g s b₀ T V C A l ε k ∧
    (∀ i, B i ≤ C i) ∧
    (∀ {i x}, x ∈ Ioo f.a f.b → Above C A (u x) i → EarlierOrder u g s b₀ x B A l ε k i) ∧
    CompanyBlock u g r f.a f.t f.b T η μ δ κ χ req.rate 0
      (fun i x => historyCost C A k (u x) i) l f.rows req.classes ∧
    ∃ L, 1 ≤ L ∧ ∃ z, ∃ S ⊆ f.rows, req.classes < (S.image cls).card ∧
      CompanyReading u g r f.a f.t f.b L δ req.rate 0 (fun i x => historyCost C A k (u x) i) l z S ∧
      μ < √(f.t-f.a) * (∑ i ∈ f.rows, receiving u g r z.1 i) ∧
      μ < √(f.b-f.t) * (∑ i ∈ f.rows, matched u g r z.2 i) ∧
      κ*(L*√(f.b-f.t)) ≤ score u f.t f.b ∧
      χ*(∑ i ∈ f.rows, receiving u g r z.1 i) ≤ L^3*(∑ i ∈ S, receiving u g r z.1 i) ∧
      χ*(∑ i ∈ f.rows, matched u g r z.2 i) ≤ L^3*(∑ i ∈ S, matched u g r z.2 i) ∧
      ∃ F ⊆ S, F.card = req.classes ∧ (F.image cls).card = req.classes ∧
        ThirteenUsing u g s b₀ A V B C (F ×ˢ (Finset.univ : Finset Bool)) (H ∪ F) Prod.fst
          (fun j => if j.2 then z.1 else z.2) Prod.snd D ∧
        (∀ i ∈ S, ∃ W : Finset Lattice, W.card ≤ k ∧
          (∀ p ∉ W, FreshInputs (orderInputs i p) (H ∪ F ∪ D)) ∧
          (∑ p ∈ W, |edge (u z.1) p i|) < l * receiving u g r z.1 i ∧
          (∑ p ∈ W, |edge (u z.2) p i|) < l * matched u g r z.2 i) ∧
        (D.image cls).card = 52 * req.classes ∧ Disjoint (D.image cls) ((H ∪ F).image cls)

variable {u g : ℝ → State} {s r b₀ T η μ δ κ χ : ℝ}

/-- Each sampled class adds one output and 52 inputs up to reflection. -/
theorem ThirteenSample.new_classes {req : CompanyRequest} {H D : Finset Lattice} {f : ReadingBlock}
    (h : ThirteenSample u g s r b₀ T η μ δ κ χ req H f D)
    (free : Disjoint f.rows (H ∪ H.image (fun p => -p))) :
    let cls := fun p => ({p,-p} : Finset Lattice)
    (H.image cls).card + 53*req.classes ≤ ((H ∪ f.rows ∪ D).image cls).card := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,S,sub,_,_,_,_,_,_,_,F,chosen,_,size,_,_,count,apart⟩ := h
  exact ReadingBlock.new_classes free (chosen.trans sub) size count apart

/-- Keep the prices fixed while the requests can change with the
retired list. Each step retires all rows and the actual inputs used
at both sampled dates and in their two generations of receipts. -/
theorem missed_thirteen_retirements
    (run : Run u g s T) (hr : r ∈ Ico s T) (miss : ¬ Joins u g s T) :
    ∃ η μ δ κ χ : ℝ, 0 < η ∧ 0 < μ ∧ 0 < δ ∧ 0 < κ ∧ 0 < χ ∧
      ∀ H : Finset Lattice, ∀ c : ℕ → ℝ, (∀ n, c n < T) →
      ∀ ask : ℕ → Finset Lattice → CompanyRequest,
      (∀ n G, 4*(G.card + 53*(ask n G).classes) ≤ (ask n G).erase) →
      ∃ inputs : ℕ → Finset Lattice, ∃ f : ℕ → ReadingBlock,
      ∃ retired : ℕ → Finset Lattice, ∃ old : ℕ → ℝ,
        retired 0 = H ∧ ∀ n,
          retired (n+1) = retired n ∪ (f n).rows ∪ inputs n ∧
          (f n).b ≤ old (n+1) ∧ r ≤ old n ∧ c n ≤ old n ∧ old n < (f n).a ∧
          (f n).a < (f n).t ∧ (f n).t < (f n).b ∧ (f n).b < T ∧
          Disjoint (f n).rows (retired n ∪ (retired n).image (fun p => -p)) ∧
          ThirteenSample u g s r (old n) T η μ δ κ χ (ask n (retired n)) (retired n) (f n) (inputs n) := by
  obtain ⟨η,μ,δ,κ,χ,ep,mp,dp,kp,xp,next⟩ := missed_thirteen run hr miss
  refine ⟨η,μ,δ,κ,χ,ep,mp,dp,kp,xp,fun H c hc ask budget =>
    retirements_with hr.2 H c hc (fun n G b₀ => ThirteenSample u g s r b₀ T η μ δ κ χ (ask n G) G) ?_⟩
  intro n G b₀ ready
  let req := ask n G
  obtain ⟨V,B,orders,choose⟩ := next b₀ ⟨hr.1.trans ready.1,ready.2⟩
    _ req.large _ req.relative _ req.accuracy req.erase
  obtain ⟨a,t,b,late,at',tb,bt,R,fresh,C,top,covers,prior,pay,sample⟩ :=
    choose b₀ ready G req.classes req.rate
  obtain ⟨L,lo,z,S,sub,many,read,left,right,paid,first,second,F,chosen,size,distinct,pick⟩ := sample
  obtain ⟨D,used,count,apart⟩ := pick G (budget n G)
  exact ⟨⟨a,t,b,R⟩,D,(max_lt_iff.mp late).1,at',tb,bt,fresh,V,B,C,orders,top,covers,prior,pay,
    L,lo,z,S,sub,many,read,left,right,paid,first,second,F,chosen,size,distinct,used,
    read.named_inputs top used (by rw [size]; exact budget n G),count,apart⟩

end
end APulso.CutFlow
