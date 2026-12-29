import APulso.ResidueMotion
import APulso.SquareWindow

/-! A single missed-horizon application. The start for the receipts
is fixed late enough for all subsequent heat estimates. The graph
precedes the date, the deletion and the packing. -/

namespace APulso.ResidueWindow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set
open RelayRoots RelayMarks RelayInterval RelayOrders RelayPositive SquarePacking
open RelayMotion (Mask received)
open scoped Classical
noncomputable section
open RelayLate
open RelayDeletion (without signed)
open ResidueMotion

variable {x : State} {g : ℝ → State} {s H α τ : ℝ}

/-- The original conclusions on every date are retained. For every
packing, choose the present branches among edges whose shorter keys
have the earlier signed contributions. The second clause charges the
additional price for the stronger earlier threshold. -/
def Window (x : State) (g : ℝ → State) (s H t θ η M A L α ρ N T τ δ ε : ℝ)
    (d D : ℕ) (B : Finset ℕ) (n : ℕ) : Prop :=
  ∃ r e u R l h, t ≤ r ∧ Prefix x g s H r u ∧ r < e ∧ Prefix x g s H e u ∧
    l < h ∧ Ioo l h ⊆ Ioo r e ∧ ∀ y ∈ Ioo l h,
      SquareWindow.OnDate u g y H r θ η M A L α ρ N T τ d D R ∧
      ∀ F, Allowed (u y) A F →
        let G := without R (signed F)
        ∀ p : Packing G D,
          Both B n 1 u r y θ η M d δ ρ ε G p.covered ∧
          (52 * extra B n u r y ≤ (δ * θ * ε * α)^2 →
            Both B n 2 u r y θ η M d δ ρ ε G p.covered)

/-- Prescribe the bases and the required number of levels after
fixing the radius multiplier and the range of marking tolerances. -/
theorem application (hs : 0 ≤ s)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H))
    (miss : forcedEndpoint g s H x = none) (hp : α ∈ Ioo (0 : ℝ) 1) (ht : 0 < τ) :
    ∃ T : ℝ, 2 ≤ T ∧ ∃ η₀ ∈ Ioo (0 : ℝ) 1,
      ∀ {B : Finset ℕ}, (∀ b ∈ B, 2 ≤ b) → ∀ (n : ℕ) {ε : ℝ}, 0 < ε →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ {t θ η M A L ρ N δ : ℝ} {d D : ℕ} {v : ℝ → State},
      Prefix x g s H t v → θ ∈ Ioo (0 : ℝ) 1 → 0 ≤ M → 0 < d → 0 ≤ A →
      ρ ∈ Ioo (0 : ℝ) 1 → Squares.scale D α ρ ^ 4 ≤ L → 0 ≤ N → η ∈ Ioo (0 : ℝ) η₀ →
      L₀ ≤ L → 0 < δ →
      Window x g s H t θ η M A L α ρ N T τ δ ε d D B n := by
  obtain ⟨T,hT,η₀,hη₀,at_start⟩ := SquareWindow.application_at hs cg miss hp ht
  refine ⟨T,hT,η₀,hη₀,?_⟩
  intro B hb n ε he
  obtain ⟨L₀,hL₀,now⟩ := ResidueNow.threshold hb n hp.1 he
  refine ⟨L₀,hL₀,?_⟩
  intro t θ η M A L ρ N δ d D v base hθ hm hd ha hr hl hn hη hL hδ
  have B₁ := constant x ((Primitive.continuous3 cg).mono (Icc_subset_Icc_left hs))
    (ResidueBases.cost_pos hb 1 n).le
  have pos : 0 < (δ * θ * ε * α)^2 / (52 * 16) := by
    have := hθ.1
    have := hp.1
    positivity
  obtain ⟨r,w,tr,pr,late⟩ := B₁.late base pos
  obtain ⟨e,u,R,l,h,pr',re,pe,lh,inside,all⟩ := at_start pr hθ hm hd ha hr hl hn hη
  refine ⟨r,e,u,R,l,h,tr,pr',re,pe,lh,inside,?_⟩
  intro y hy
  have date := inside hy
  have py := pe.restrict ⟨pr.date.1.trans date.1.le, date.2.le⟩
  have cost := (lt_div_iff₀' (by norm_num : (0:ℝ) < 52 * 16)).mp (late y u py date.1.le)
  rw [mul_assoc] at cost
  refine ⟨all y hy, ?_⟩
  intro F allow G p
  have ret := (all y hy F allow).2.2.2 p
  exact on_arc hb (py.arc.restrict pr.date.1 le_rfl) date.1.le ret.kept p.covered_sub
    ret.share hd hθ.1 hδ hp.1 he hm (fun _ hj => now hL ret.kept hj) cost.le

end
end APulso.ResidueWindow
