import APulso.ResidueDirect
import APulso.ResidueItinerary

/-! On the forced motion a sufficiently large threshold in (41)
allows the choices to be renewed at every active stage. The two
thresholds are independent of the prescribed depth and attained start. -/

namespace APulso.ResidueReturns
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set
open RelayRoots RelayMarks RelayInterval RelayOrders RelayPositive SquarePacking
open scoped Classical
noncomputable section
open RelayLate
open RelayDeletion (without signed)

variable {x : State} {g : ℝ → State} {s H α τ : ℝ}

/-- All the marked keys have the earlier property. Count current
children in the entire packing, with no prior deletion for history. -/
def Window (x : State) (g : ℝ → State) (s H t θ η M A L α ρ N T τ δ ε : ℝ)
    (d D : ℕ) (B : Finset ℕ) (n : ℕ) : Prop :=
  ∃ e u R l h, Prefix x g s H t u ∧ t < e ∧ Prefix x g s H e u ∧
    l < h ∧ Ioo l h ⊆ Ioo t e ∧ ∀ y ∈ Ioo l h,
      SquareWindow.OnDate u g y H t θ η M A L α ρ N T τ d D R ∧
      (∀ k ∈ marked u t θ η M d y,
        (1-η-δ) * receipt u t θ η M d y k ≤
          ResidueEarlier.contribution B 1 n u t θ η M d y k ∧
        ResidueHistory.Trail B n u t θ η M d (RelayRank.cap (length k)) y k ∧
        ∀ b ∈ B, ResidueItinerary.Choices B b n u t θ η M d d (RelayRank.cap (length k)) y k) ∧
      ∀ F, Allowed (u y) A F →
        let G := without R (signed F)
        ∀ p : Packing G D, (1-ρ-ε) * (∑ e ∈ G, c (u y) e) <
          ∑ e ∈ p.covered with ResidueNow.Branches B n p.covered e, c (u y) e

/-- One value of M suffices at every stage and depth. -/
theorem threshold {B : Finset ℕ} (hb : ∀ b ∈ B, 2 ≤ b) (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M ≥ M₀, 16 * ResidueBases.cost B 1 n ≤ (δ*M)^2 := by
  have hc := ResidueBases.cost_pos hb 1 n
  refine ⟨Real.sqrt (16 * ResidueBases.cost B 1 n) / δ, by positivity, fun M hm => ?_⟩
  have le := (div_le_iff₀' hd).mp hm
  exact (Real.sq_sqrt (by positivity : 0 ≤ 16 * ResidueBases.cost B 1 n)).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) le 2)

/-- All the alternatives occur in the input pairs of this same
motion. Different nodes may use different passing dates and levels. -/
theorem application (hs : 0 ≤ s)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H))
    (miss : forcedEndpoint g s H x = none) (hp : α ∈ Ioo (0 : ℝ) 1) (ht : 0 < τ) :
    ∃ T : ℝ, 2 ≤ T ∧ ∃ η₀ ∈ Ioo (0 : ℝ) 1,
      ∀ {B : Finset ℕ}, (∀ b ∈ B, 2 ≤ b) → ∀ (n : ℕ) {ε δ : ℝ}, 0 < ε → 0 < δ →
      ∃ L₀ M₀ : ℝ, 0 < L₀ ∧ 0 < M₀ ∧ ∀ {t θ η M A L ρ N : ℝ} {d D : ℕ} {v : ℝ → State},
      Prefix x g s H t v → θ ∈ Ioo (0 : ℝ) 1 → M₀ ≤ M → 0 < d → 0 ≤ A →
      ρ ∈ Ioo (0 : ℝ) 1 → Squares.scale D α ρ ^ 4 ≤ L → 0 ≤ N → η ∈ Ioo (0 : ℝ) η₀ →
      L₀ ≤ L → η + δ < 1 →
      Window x g s H t θ η M A L α ρ N T τ δ ε d D B n := by
  obtain ⟨T,hT,η₀,hη₀,at_start⟩ := SquareWindow.application_at hs cg miss hp ht
  refine ⟨T,hT,η₀,hη₀,?_⟩
  intro B hb n ε δ he hδ
  obtain ⟨L₀,hL₀,now⟩ := ResidueNow.threshold hb n hp.1 he
  obtain ⟨M₀,hM₀,budget⟩ := threshold hb n hδ
  refine ⟨L₀,M₀,hL₀,hM₀,?_⟩
  intro t θ η M A L ρ N d D v base hθ hM hd ha hr hl hn hη hL slack
  have hm := hM₀.le.trans hM
  obtain ⟨e,u,R,l,h,pr,re,pe,lh,inside,all⟩ := at_start base hθ hm hd ha hr hl hn hη
  refine ⟨e,u,R,l,h,pr,re,pe,lh,inside,?_⟩
  intro y hy
  have date := inside hy
  refine ⟨all y hy, ?_, ?_⟩
  · intro k mem
    have trail := ResidueHistory.history hb hθ.1 hm (budget M hM) hδ slack mem
    exact ⟨ResidueDirect.all_rows hb (pe.arc.restrict pr.date.1 date.2.le)
        date.1.le hm (budget M hM) hδ mem, trail,
      fun b h => ResidueItinerary.renew (hb b h) h le_rfl trail⟩
  intro F allow G p
  have ret := (all y hy F allow).2.2.2 p
  have low := now hL ret.kept p.covered_sub
  have parts := Finset.sum_filter_add_sum_filter_not p.covered
    (ResidueNow.Branches B n p.covered) (c (u y))
  have big : (1-ρ) * (∑ e ∈ G, c (u y) e) < ∑ e ∈ p.covered, c (u y) e := ret.share
  change _ < ε * (∑ e ∈ G, c (u y) e) at low
  linarith only [big, low, parts]

/-- With a positive target share and base two in the list, extract
an actual passing edge and level. All the shorter keys used there are
in Q, even when the edges furnishing them do not themselves pass. -/
theorem binary {Q : Set Lattice} {F G : Finset Order} {B : Finset ℕ}
    {n : ℕ} {ρ ε L : ℝ} (base : 2 ∈ B) (ha : 0 < α) (loss : ρ + ε < 1)
    (h : Kept x Q G L α) (sub : F ⊆ G)
    (share : (1-ρ-ε) * (∑ e ∈ G, c x e) <
      ∑ e ∈ F with ResidueNow.Branches B n F e, c x e) :
    ∃ e ∈ F, ResidueNow.Branches B n F e ∧
      (∃ m, 5 ≤ (ResidueTree.children 2 m (ResidueNow.shorter F e.1) (short e)).ncard) ∧
      ResidueNow.shorter F e.1 ⊆ Q := by
  have pos := (mul_nonneg ha.le (Z_nn x)).trans_lt h.big
  have strict := (mul_pos (by linarith only [loss] : 0 < 1-ρ-ε) pos).trans share
  have ne : (F.filter (ResidueNow.Branches B n F)).Nonempty := by
    by_contra! empty
    rw [empty, Finset.sum_empty] at strict
    exact lt_irrefl _ strict
  obtain ⟨e, he⟩ := ne
  obtain ⟨mem, good⟩ := Finset.mem_filter.mp he
  have sparse := good 2 base
  have level : ∃ m, ResidueTree.wide 2 2 (ResidueNow.shorter F e.1) (short e) m := by
    by_contra! none
    exact sparse fun i => by simp [none]
  obtain ⟨m, wide⟩ := level
  refine ⟨e, mem, good, ⟨m, wide⟩, ?_⟩
  intro p hp
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
  exact ResidueBridge.marked_short h (sub (Finset.mem_filter.mp hf).1)

end
end APulso.ResidueReturns
