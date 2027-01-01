import APulso.CompanyShareInterval
import APulso.ShearWork

/-! Integrate each outsider's contribution first. Normalize all
entries by the net trade over the same interval, in one orientation.
An outsider can appear on either side of zero within an interval. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set MeasureTheory
noncomputable section

/-- A closed interval of positive oriented net trade. -/
structure Trade (u : ℝ → State) (s T : ℝ) (F : Finset Lattice) (d : ℝ) where
  a : ℝ
  b : ℝ
  start : s ≤ a
  span : a < b
  stop : b < T
  pos : 0 < ∫ q in a..b, signedCut (u q) F d

variable {u g : ℝ → State} {s T a b d : ℝ} {F : Finset Lattice}

theorem trade_pos (run : Run u g s T) (sa : s ≤ a) (ab : a < b) (bt : b < T)
    (pos : ∀ q ∈ Icc a b, 0 < signedCut (u q) F d) :
    0 < ∫ q in a..b, signedCut (u q) F d :=
  intervalIntegral.integral_pos ab (shares_continuous run sa ab.le bt F d).1
    (fun q hq => (pos q (Ioc_subset_Icc_self hq)).le)
    ⟨a,left_mem_Icc.mpr ab.le,pos a (left_mem_Icc.mpr ab.le)⟩

namespace Trade

variable (I : Trade u s T F d)

def total := ∫ q in I.a..I.b, signedCut (u q) F d

def read (f : State → ℝ) := (∫ q in I.a..I.b, f (u q)) / I.total

def net (p : Lattice) := I.read (fun v => exteriorWork v F d p)
def paid (p : Lattice) := I.read (fun v => max (exteriorWork v F d p) 0)
def loss (p : Lattice) := I.read (fun v => lossShare v F d p)
def relay (p : Lattice) := I.read (fun v => relayShare v F d p)

theorem loss_nn (p : Lattice) : 0 ≤ I.loss p :=
  div_nonneg (intervalIntegral.integral_nonneg I.span.le
    fun _ _ => le_min (le_max_right ..) (le_max_right ..)) I.pos.le

theorem relay_nn (p : Lattice) : 0 ≤ I.relay p :=
  div_nonneg (intervalIntegral.integral_nonneg I.span.le fun _ _ => le_max_right ..) I.pos.le

theorem paid_nn (p : Lattice) : 0 ≤ I.paid p :=
  div_nonneg (intervalIntegral.integral_nonneg I.span.le fun _ _ => le_max_right ..) I.pos.le

theorem split (run : Run u g s T) (p : Lattice) : I.loss p + I.relay p = I.paid p := by
  have cs := (shares_continuous run I.start I.span.le I.stop F d).2 p
  unfold loss relay paid read
  rw [← add_div,← intervalIntegral.integral_add (cs.1.intervalIntegrable_of_Icc I.span.le)
    (cs.2.intervalIntegrable_of_Icc I.span.le)]
  simp only [share_split]

theorem continuous (run : Run u g s T) (p : Lattice) :
    ContinuousOn (fun q => exteriorWork (u q) F d p) (Icc I.a I.b) :=
  exteriorWork_cont run I.start I.span.le I.stop F d p

theorem net_le_paid (run : Run u g s T) (p : Lattice) : I.net p ≤ I.paid p := by
  have c := I.continuous run p
  exact div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on I.span.le
    (c.intervalIntegrable_of_Icc I.span.le)
    ((c.sup continuousOn_const).intervalIntegrable_of_Icc I.span.le)
    (fun _ _ => le_max_left ..)) I.pos.le

theorem paid_inside {p : Lattice} (hp : p ∈ F) : I.paid p = 0 := by
  simp [paid,read,exteriorWork,hp]

theorem net_inside {p : Lattice} (hp : p ∈ F) : I.net p = 0 := by
  simp [net,read,exteriorWork,hp]

end Trade

end
end APulso.CutFlow
