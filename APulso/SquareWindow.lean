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

/-- The cap for a competitor uses just the graph left after deletion. -/
def OnDate (u g : ℝ → State) (y H r θ η M A L α ρ N T ε : ℝ) (d D : ℕ)
    (R : Finset Order) : Prop :=
  ∀ F, Allowed (u y) A F →
    let G := without R (signed F)
    SquarePrice.Applies g u y H R G N T α ε ∧
    SquareFlip.Diameter (u y) R T α (∑ f ∈ G, c (u y) f) ε ∧
    SquareFlip.Variation (u y) R T ε ∧
    ∀ p : Packing G D, Squares.Return u g y (marked u r θ η M d y) G L α ρ D p

/-- Fix the starting date and marking tolerance as well as all the
window parameters. The graph still precedes every choice of date in
the interval, list of names and maximal packing. -/
def WindowAt (x : State) (g : ℝ → State) (s H t θ η M A L α ρ N T ε : ℝ) (d D : ℕ) : Prop :=
  ∃ e u R l h, Prefix x g s H t u ∧ t < e ∧ Prefix x g s H e u ∧
    l < h ∧ Ioo l h ⊆ Ioo t e ∧ ∀ y ∈ Ioo l h,
      OnDate u g y H t θ η M A L α ρ N T ε d D R

/-- A window allowing the start r to follow the given prefix at t. -/
def Window (x : State) (g : ℝ → State) (s H t θ M A L α ρ N T ε : ℝ) (d D : ℕ) : Prop :=
  ∃ r e u η R l h, t ≤ r ∧ Prefix x g s H r u ∧ r < e ∧ Prefix x g s H e u ∧
    η ∈ Ioo (0 : ℝ) 1 ∧ l < h ∧ Ioo l h ⊆ Ioo r e ∧ ∀ y ∈ Ioo l h,
      OnDate u g y H r θ η M A L α ρ N T ε d D R

private theorem empty (a : State) {A : ℝ} (ha : 0 ≤ A) : Allowed a A ∅ := by
  refine ⟨by simp,fun F h => ?_⟩
  have eq : F = ∅ := by simpa using h
  rw [eq,Finset.sum_empty]
  exact mul_nonneg ha (add_nonneg zero_le_one (X_nn _))

/-- A common multiplier T and a nonempty range of marking tolerances.
At every attained t one may prescribe any η in this range and start the
marking there. Only the excess at that exact start is needed. -/
theorem application_at (hs : 0 ≤ s)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H))
    (miss : forcedEndpoint g s H x = none) (hp : α ∈ Ioo (0 : ℝ) 1) (he : 0 < ε) :
    ∃ T : ℝ, 2 ≤ T ∧ ∃ η₀ ∈ Ioo (0 : ℝ) 1,
      ∀ {t θ M A L ρ N η : ℝ} {d D : ℕ} {v : ℝ → State},
      Prefix x g s H t v → θ ∈ Ioo (0 : ℝ) 1 → 0 ≤ M → 0 < d → 0 ≤ A →
      ρ ∈ Ioo (0 : ℝ) 1 → Squares.scale D α ρ ^ 4 ≤ L → 0 ≤ N → η ∈ Ioo (0 : ℝ) η₀ →
      WindowAt x g s H t θ η M A L α ρ N T ε d D := by
  let E := max (reserve x g s H) 0
  obtain ⟨α₀,β,δ,a,b,T,U⟩ := SquareParameters.choose (show 0 ≤ E from le_max_right _ _)
    hp.1 hp.2 he
  have h0 := hp.1.trans U.rise
  refine ⟨T,U.ht,1-α₀,⟨sub_pos.mpr U.upper,sub_lt_self _ h0⟩,?_⟩
  intro t θ M A L ρ N η d D v base ht hm _ ha hr hl hn hη
  have nl : 0 ≤ L := le_trans (by positivity) hl
  obtain ⟨K,hk,large,reserve',budget⟩ := U.later A L N ha nl hn
  have largeK : 0 ≤ 10*K := by positivity
  obtain ⟨p,rfl⟩ := parameters_at ha largeK ⟨h0,U.upper⟩ hr.1 1 hη
  have cg' := (Primitive.continuous3 cg).mono (Icc_subset_Icc_left hs)
  have excess := RelayApplication.excess base hs cg miss ht.2 p.eta.1 hm d p.beta
  obtain ⟨e,u,pe,z,date,high⟩ := excess.obtain_date base.date.1 cg' p.hd.le p.gap
  have re := date.1.trans date.2
  have pr := pe.restrict ⟨base.date.1,re.le⟩
  have arc := pe.arc.restrict base.date.1 le_rfl
  obtain ⟨G,_,_,hit,_,all⟩ := interval p arc date ha largeK zero_le_one hr.1 hm high
  have orig := (all z hit).1 ∅ (empty _ ha)
  have cap : energy (u z) ≤ E := by
    have at_z := pe.restrict ⟨pr.date.1.trans date.1.le,date.2.le⟩
    exact (at_z.energy_le cg').trans (le_max_left _ _)
  have nκ : 0 ≤ 64/α/T^3 := by
    have := hp.1
    have := U.ht
    positivity
  obtain ⟨R,_,_,_,i,j,zij,inner,works⟩ :=
    SquareScreen.interval arc date hm orig h0 hn U.ha.le U.hb cap nκ he
      budget U.room U.share ha nl large reserve'
  refine ⟨e,u,R,i,j,pr,re,pe,zij.1.trans zij.2,inner,?_⟩
  intro y hy F allow J
  obtain ⟨before,tests,small,after⟩ := works y hy
  have dy : y ∈ Ioo s e := ⟨pr.date.1.trans_lt (inner hy).1,(inner hy).2⟩
  have diam := SquareFlip.diameter before U.ht hp.1 (small J RelayDeletion.subset).le tests
  exact ⟨SquarePrice.at_date pe hs cg miss dy U.ha.le hp.1 U.ht U.cover U.large
    before tests small RelayDeletion.subset (after F allow),
    diam,diam.variation before U.ht (after F allow).big.le,
    fun p => Squares.on_arc pe.arc ⟨dy.1.le,dy.2⟩ (after F allow) hp.1 hr hl p⟩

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
  obtain ⟨T,hT,η₀,h₀,at_start⟩ := application_at hs cg miss hp he
  obtain ⟨η,hη⟩ := exists_between h₀.1
  refine ⟨T,hT,?_⟩
  intro t θ M A L ρ N d D v base ht hm hd ha hr hl hn
  obtain ⟨e,u,R,l,h,pr,re,pe,lh,sub,all⟩ :=
    at_start base ht hm hd ha hr hl hn (show η ∈ Ioo (0 : ℝ) η₀ from hη)
  exact ⟨t,e,u,η,R,l,h,le_rfl,pr,re,pe,⟨hη.1,hη.2.trans h₀.2⟩,lh,sub,all⟩

end
end APulso.SquareWindow
