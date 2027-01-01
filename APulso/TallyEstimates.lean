import APulso.CutLowEnergy

/-! Bounds on a closed prefix. C is fixed for a run and a start r.
Only L and the closing date vary with the chosen clock. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

/-- The clock controls both ends of the spectrum and the integrated slope. -/
structure ClockEnergy (u : ℝ → State) (r b L C : ℝ) : Prop where
  one : 1 ≤ C
  scale : 1 ≤ L
  tail : ∀ y ∈ Icc r b, ∀ R : ℝ, 1 ≤ R → ∀ F : Finset Lattice,
    (∀ p ∈ F, R ≤ length p) → R * (∑ p ∈ F, ‖(u y).val p‖^2) ≤ C*L
  diss : ∀ x y, r ≤ x → x < y → y ≤ b →
    (∫ z in x..y, Brocot.slopeSize (u z)) ≤ C*L*Real.sqrt (y-x)

/-- Two costs for the same outputs, used at different dates. -/
structure BandBounds (u : ℝ → State) (r b L C : ℝ) : Prop extends ClockEnergy u r b L C where
  work : ∀ y ∈ Icc r b, ∀ R : ℝ, 1 ≤ R → ∀ F : Finset Lattice,
    (∀ p ∈ F, length p ≤ R) →
      (∑ p ∈ F, |LineWork.work (u y) p|) ≤ C*L*Real.sqrt L*R
  clock : ∀ y ∈ Icc r b, ∀ N : ℝ, 1 ≤ N → ∀ F : Finset Lattice,
    (∀ p ∈ F, length p ≤ 2*N) →
      (∑ p ∈ F, ‖bilinear (u y).val (u y).val p‖^2) ≤ C*L^2*N^3
  slope : ∀ y ∈ Icc r b, ∀ N : ℝ, 1 ≤ N → ∀ F : Finset Lattice,
    (∀ p ∈ F, length p ≤ 2*N) →
      (∑ p ∈ F, ‖bilinear (u y).val (u y).val p‖^2) ≤ C*N*Brocot.slopeSize (u y)^2

/-- After selection we need only one early integral and estimates for
the actual finite list on its two intervals. No information on the
dissipation of a shorter interval enters here. -/
structure WindowBounds (u : ℝ → State) (a t b L C N : ℝ) (F : Finset Lattice) : Prop where
  one : 1 ≤ C
  scale : 1 ≤ L
  diss : (∫ z in a..t, Brocot.slopeSize (u z)) ≤ C*L*Real.sqrt (t-a)
  slope : ∀ x ∈ Icc a t, (∑ p ∈ F, ‖bilinear (u x).val (u x).val p‖^2) ≤
    C*N*Brocot.slopeSize (u x)^2
  clock : ∀ y ∈ Icc t b, (∑ p ∈ F, ‖bilinear (u y).val (u y).val p‖^2) ≤ C*L^2*N^3
  work : ∀ y ∈ Icc a b, (∑ p ∈ F, |LineWork.work (u y) p|) ≤ C*L*Real.sqrt L*(2*N)

theorem BandBounds.window {u : ℝ → State} {r a t b L C N : ℝ} {F : Finset Lattice}
    (cap : BandBounds u r b L C) (ra : r ≤ a) (early : a < t) (tb : t ≤ b)
    (np : 1 ≤ N) (high : ∀ p ∈ F, length p ≤ 2*N) :
    WindowBounds u a t b L C N F :=
  ⟨cap.one,cap.scale,cap.diss a t ra early tb,
    fun x hx => cap.slope x ⟨ra.trans hx.1,hx.2.trans tb⟩ N np F high,
    fun y hy => cap.clock y ⟨ra.trans (early.le.trans hy.1),hy.2⟩ N np F high,
    fun y hy => cap.work y ⟨ra.trans hy.1,hy.2⟩ (2*N) (by linarith only [np]) F high⟩

end
end APulso.CutFlow
