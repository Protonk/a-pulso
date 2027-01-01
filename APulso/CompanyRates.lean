import APulso.HistoryRectangle

/-! The witnesses for common rates use part of each of the two
passages. Every charge for a row uses its height v at the split. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

open Real

def companyMeasure (a t b : ℝ) :=
  (volume.restrict (Ioo a t)).prod (volume.restrict (Ioo t b))

def company (F : Finset Lattice) (A G : Lattice → ℝ → ℝ) (z : ℝ × ℝ) :=
  F.filter fun p => 0 < A p z.1 ∧ 0 < G p z.2

/-- A and G measure protected rates, with the weight on the first.
The smaller P and Q measure unweighted rates, using only the rows in J. -/
structure CompanyRates (J F : Finset Lattice) (A G P Q : Lattice → ℝ → ℝ)
    (U v W : Lattice → ℝ) (w : ℝ → ℝ) (a t b σ L C N Z D B M : ℝ) : Prop where
  sub : J ⊆ F
  early : RectRates F A U a t
  late : RectRates F G U t b
  up : ∀ p ∈ F, 0 < U p
  vp : ∀ p ∈ J, 0 < v p
  mass : Z/8 ≤ ∑ p ∈ J, W p
  ratio : ∀ p ∈ J, W p ≤ 32*(D/Z)*v p
  floor : ∀ p ∈ J, Z ≤ 128000*(D/Z)*N^3*v p
  norm : ∀ p ∈ J, U p ≤ M*v p
  pn : ∀ p ∈ J, ∀ x, 0 ≤ P p x
  qn : ∀ p ∈ J, ∀ y, 0 ≤ Q p y
  pl : ∀ p ∈ J, ∀ x, P p x ≤ w x * A p x
  ql : ∀ p ∈ J, ∀ y, Q p y ≤ G p y
  cap : ∀ p ∈ J, ∀ y, Q p y ≤ B*v p
  pi : ∀ p ∈ J, IntervalIntegrable (P p) volume a t
  qi : ∀ p ∈ J, IntervalIntegrable (Q p) volume t b
  left : ∀ p ∈ J, (∫ x in a..t, P p x) = σ/10*v p
  right : ∀ p ∈ J, (∫ y in t..b, Q p y) = σ/4*W p
  costA : (∑ p ∈ J, (∫ x in a..t, (A p x)^2) / v p) ≤ 4*C^2*L^2*N
  costG : (∑ p ∈ J, (∫ y in t..b, (G p y)^2) / v p) ≤ (b-t)*(4*C*L^2*N^3)
  weight : ∀ x, 1 ≤ w x
  wi : IntervalIntegrable (fun x => w x ^ 2) volume a t
  wc : (∫ x in a..t, w x ^ 2) ≤ (1+C)*(t-a)

end
end APulso.CutFlow
