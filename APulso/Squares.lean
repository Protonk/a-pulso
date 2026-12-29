import APulso.RelayApplication
import APulso.SquareChange
import APulso.SquareShell
import APulso.SquareTail

/-! §1.34. A return in four edges. Start at `Squares.application` for a
missed horizon, or `Squares.share` for a family already satisfying (59).
The same packing can be tested at different dates and for any positive
contributions satisfying those inequalities. -/

namespace APulso.Squares
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set
open RelayRoots RelayMarks RelayLate RelayInterval RelayOrders RelayPositive
open RelayDeletion (without signed)
open SquarePacking
open scoped Classical
noncomputable section

variable {x : State} {Q : Set Lattice} {G : Finset Order}
  {L α ε : ℝ} {D : ℕ}

/-- How large to take the parameter in (59), independently of the
date, depth and deleted list. The fourth power pays for both tails. -/
def scale (D : ℕ) (α ε : ℝ) : ℝ :=
  1 + (2 * Real.sqrt (2 * SquarePacking.constant D) + 4 * SquareShell.cost D / α) / ε

theorem scale_ge_one (D : ℕ) (hp : 0 < α) (he : 0 < ε) : 1 ≤ scale D α ε := by
  have := SquareShell.cost_nonneg D
  exact le_add_of_nonneg_right (by positivity)

/-- Every maximal removal of edge-disjoint squares with mark larger
in absolute value than D covers the stated share of the retained sum. -/
theorem share (h : Kept x Q G L α) (hp : 0 < α) (he : 0 < ε)
    (hl : scale D α ε ^ 4 ≤ L) (p : Packing G D) :
    (1-ε) * (∑ e ∈ G, c x e) < ∑ e ∈ p.covered, c x e := by
  have small := SquareTail.remainder h hp p.remaining_sub (show Low p.remaining D from p.low)
    (SquareShell.cost_nonneg D) (scale_ge_one D hp he) hl
  have hs := (mul_nonneg hp.le (Z_nn x)).trans_lt h.big
  have hm := zero_lt_one.trans_le (scale_ge_one D hp he)
  apply p.share
  apply lt_of_mul_lt_mul_left _ hm.le
  refine (small ?_).trans_lt ?_
  · intro i
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      SquareShell.bound h p.remaining_sub (show Low p.remaining D from p.low)
        (r := 2^i) (by positivity)
  rw [← mul_assoc]
  refine mul_lt_mul_of_pos_right ?_ hs
  rw [scale, add_mul, div_mul_cancel₀ _ he.ne', one_mul]
  exact lt_add_of_pos_left _ he

/-- The fixed labels after a deletion also give the four positive
entries needed to differentiate the actual diagonal ratio. -/
theorem rate {u : ℝ → State} {f : ℝ → Coeffs} {s t b : ℝ} (arc : Arc u f s b)
    (ht : t ∈ Ico s b) (h : Kept (u t) Q G L α) {d : ℝ}
    (p : Packing G d) (a : Square) (ha : a ∈ p.squares) :
    HasDerivWithinAt (fun r => Real.log (SquareRate.ratio (u r) a.p₁ a.p₂ a.k₁ a.k₂))
      (-a.mark + SquareRate.balance (u t) (f t) a.p₁ a.p₂ a.k₁ a.k₂) (Ici t) t := by
  have pos {e i j} (he : e ∈ a.edges) (labels : short e = i ∧ e.1 = j) :
      0 < c (u t) (j,i) := by
    rw [← labels.1, ← labels.2, ← c_short]
    exact h.positive _ (p.inside a ha he)
  rw [Square.integer_mark]
  exact SquareRate.log_ratio_rate arc ht (pos (by simp [Square.edges]) a.h₁₁)
    (pos (by simp [Square.edges]) a.h₂₂) (pos (by simp [Square.edges]) a.h₁₂)
    (pos (by simp [Square.edges]) a.h₂₁)

/-- The retained family, its covered share (65), the mass on just
the shorter inputs and the right derivative (68) on each square.
A single packing can be chosen from the labels before testing dates. -/
structure Return (u g : ℝ → State) (t : ℝ) (Q : Set Lattice) (G : Finset Order)
    (L α ε : ℝ) (D : ℕ) (p : Packing G D) : Prop where
  kept : Kept (u t) Q G L α
  share : (1-ε) * (∑ e ∈ G, c (u t) e) < ∑ e ∈ p.covered, c (u t) e
  mass : α * (1-ε) / Real.sqrt 2 <
    ∑ j ∈ p.covered.image short, negativeRow (u t).val j
  rate : ∀ a ∈ p.squares,
    HasDerivWithinAt (fun r => Real.log (SquareRate.ratio (u r) a.p₁ a.p₂ a.k₁ a.k₂))
      (-a.mark + SquareRate.balance (u t) (g t).val a.p₁ a.p₂ a.k₁ a.k₂) (Ici t) t

variable {a : State} {g u v : ℝ → State} {b H s t θ M A : ℝ} {d : ℕ}

theorem on_arc (arc : Arc u (fun r => (g r).val) b H) (ht : t ∈ Ico b H)
    (h : Kept (u t) Q G L α) (hp : 0 < α) (he : ε ∈ Ioo (0:ℝ) 1)
    (hl : scale D α ε ^ 4 ≤ L) (p : Packing G D) :
    Return u g t Q G L α ε D p := by
  have hs := share h hp he.1 hl p
  exact ⟨h,hs,SquareChange.mass h p he.2.le hs,rate arc ht h p⟩

/-- On a miss, choose one open interval and one family before any
deletions. For each surviving graph every maximal packing works at
every date where the deletion is allowed. In particular use
`SquarePacking.pack`, which takes no velocity or date as an argument. -/
theorem application (base : Prefix a g b H s v) (hb : 0 ≤ b)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H))
    (miss : forcedEndpoint g b H a = none) (ht : θ ∈ Ioo (0 : ℝ) 1)
    (ha : 0 ≤ A) (hp : α ∈ Ioo (0 : ℝ) 1) (he : ε ∈ Ioo (0 : ℝ) 1)
    (hm : 0 ≤ M) (hd : 0 < d) (D : ℕ) (hl : scale D α ε ^ 4 ≤ L) :
    ∃ r e u η G l h, s ≤ r ∧ Prefix a g b H r u ∧ r < e ∧ Prefix a g b H e u ∧
      η ∈ Ioo (0 : ℝ) 1 ∧ l < h ∧ Ioo l h ⊆ Ioo r e ∧ ∀ t ∈ Ioo l h,
      ∀ F, Allowed (u t) A F →
        let J := without G (signed F)
        ∀ p : Packing J D, Return u g t (marked u r θ η M d t) J L α ε D p := by
  have nn : 0 ≤ L := le_trans (by positivity) hl
  obtain ⟨r,e,u,η,G,l,h,sr,pr,re,pe,hη,lh,inside,all⟩ :=
    RelayApplication.switching base hb cg miss ht ha nn hp he.1 hm hd
  refine ⟨r,e,u,η,G,l,h,sr,pr,re,pe,hη,lh,inside,?_⟩
  intro t hit F allow J p
  have date := inside hit
  exact on_arc pe.arc ⟨pr.date.1.trans date.1.le,date.2⟩
    ((all t hit).2 F allow).1 hp.1 he hl p

end
end APulso.Squares
