import APulso.SquareParameters
import APulso.SquarePriceInterval
import APulso.SquareScreen
import APulso.SquareVariation
import APulso.Squares

/-! On a missed horizon one radius multiplier works after every
attained prefix. Deleting names still leaves the large marked share.
At each surviving split the finite part fixes the contributions, bounds
the range of rates and prices any arrival under the same force. -/

namespace APulso.SquareWindow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set
open RelayRoots RelayMarks RelayLate RelayInterval RelayOrders RelayPositive
open RelayDeletion (without signed)
open SquarePacking
open scoped Classical
noncomputable section

variable {x : State} {g : ℝ → State} {s H α ε : ℝ}

/-- A single graph is chosen before the date in the interval, the
list of names and the maximal packing. The cap for a competitor is
measured using just the graph left after deletion. -/
def Window (x : State) (g : ℝ → State) (s H t θ M A L α ρ N T ε : ℝ) (d D : ℕ) : Prop :=
  ∃ r e u η R l h, t ≤ r ∧ Prefix x g s H r u ∧ r < e ∧ Prefix x g s H e u ∧
    η ∈ Ioo (0 : ℝ) 1 ∧ l < h ∧ Ioo l h ⊆ Ioo r e ∧ ∀ y ∈ Ioo l h,
      ∀ F, Allowed (u y) A F →
        let G := without R (signed F)
        SquarePrice.Applies g u y H R G N T α ε ∧
        SquareFlip.Diameter (u y) R T α (∑ f ∈ G, c (u y) f) ε ∧
        SquareFlip.Variation (u y) R T ε ∧
        ∀ p : Packing G D, Squares.Return u g y (marked u r θ η M d y) G L α ρ D p

private theorem empty (a : State) {A : ℝ} (ha : 0 ≤ A) : Allowed a A ∅ := by
  refine ⟨by simp,fun F h => ?_⟩
  have eq : F = ∅ := by simpa using h
  rw [eq,Finset.sum_empty]
  exact mul_nonneg ha (add_nonneg zero_le_one (X_nn _))

/-- The multiplier T depends only on the data, the required share α
and the rate tolerance ε. It can be fixed even before the attained
prefix, lower length bound N and mark threshold D are specified. -/
theorem application (hs : 0 ≤ s)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H))
    (miss : forcedEndpoint g s H x = none) (hp : α ∈ Ioo (0 : ℝ) 1) (he : 0 < ε) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ {t θ M A L ρ N : ℝ} {d D : ℕ} {v : ℝ → State},
      Prefix x g s H t v → θ ∈ Ioo (0 : ℝ) 1 → 0 ≤ M → 0 < d → 0 ≤ A →
      ρ ∈ Ioo (0 : ℝ) 1 → Squares.scale D α ρ ^ 4 ≤ L → 0 ≤ N →
      Window x g s H t θ M A L α ρ N T ε d D := by
  let E := max (reserve x g s H) 0
  obtain ⟨α₀,β,δ,a,b,T,U⟩ := SquareParameters.choose (show 0 ≤ E from le_max_right _ _)
    hp.1 hp.2 he
  refine ⟨T,U.ht,?_⟩
  intro t θ M A L ρ N d D v base ht hm hd ha hr hl hn
  have nl : 0 ≤ L := le_trans (by positivity) hl
  obtain ⟨K,hk,large,reserve',budget⟩ := U.later A L N ha nl hn
  have h0 := hp.1.trans U.rise
  obtain ⟨r,e,u,η,G,l,h,sr,pr,re,pe,hη,lh,inside,all⟩ :=
    RelayApplication.switching base hs cg miss ht ha (show 0 ≤ 10*K by positivity)
      ⟨h0,U.upper⟩ hr.1 hm hd
  obtain ⟨z,zl,zh⟩ := exists_between lh
  have hit : z ∈ Ioo l h := ⟨zl,zh⟩
  have date := inside hit
  have cap : energy (u z) ≤ E := by
    have at_z := pe.restrict ⟨pr.date.1.trans date.1.le,date.2.le⟩
    exact (at_z.energy_le ((Primitive.continuous3 cg).mono (Icc_subset_Icc_left hs))).trans
      (le_max_left _ _)
  have orig := ((all z hit).2 ∅ (empty _ ha)).1
  have arc := pe.arc.restrict pr.date.1 le_rfl
  have nκ : 0 ≤ 64/α/T^3 := by
    have := hp.1
    have := U.ht
    positivity
  obtain ⟨R,_,_,_,i,j,zij,inner,works⟩ :=
    SquareScreen.interval arc date hm orig h0 hn U.ha.le U.hb cap nκ he
      budget U.room U.share ha nl large reserve'
  refine ⟨r,e,u,η,R,i,j,sr,pr,re,pe,hη,zij.1.trans zij.2,inner,?_⟩
  intro y hy F allow J
  obtain ⟨before,tests,small,after⟩ := works y hy
  have dy : y ∈ Ioo s e := ⟨pr.date.1.trans_lt (inner hy).1,(inner hy).2⟩
  have diam := SquareFlip.diameter before U.ht hp.1 (small J RelayDeletion.subset).le tests
  exact ⟨SquarePrice.at_date pe hs cg miss dy U.ha.le hp.1 U.ht U.cover U.large
    before tests small RelayDeletion.subset (after F allow),
    diam,diam.variation before U.ht (after F allow).big.le,
    fun p => Squares.on_arc pe.arc ⟨dy.1.le,dy.2⟩ (after F allow) hp.1 hr hl p⟩

end
end APulso.SquareWindow
