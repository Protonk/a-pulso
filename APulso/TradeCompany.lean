import APulso.TradeCount
import APulso.Thirteen

/-! On a miss, choose the sample size and a retired list first.
For every pair of closed intervals in the two protected windows,
many suppliers have ordered receipts from outside the sample. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows TerminalJoin Set Real
noncomputable section

variable {u g : ℝ → State} {s T b₀ : ℝ} {k : ℕ} {H F : Finset Lattice}

namespace Trade

private theorem class_cap {d : ℕ} (kp : 0 < k) (size : 2*d ≤ 9801*k) :
    (1/100:ℝ)*√((2 * (d:ℝ))/k) ≤ 99/100 := by
  have kp' : (0:ℝ) < k := by exact_mod_cast kp
  have root : √((2 * (d:ℝ))/k) ≤ 99 := by
    apply sqrt_le_iff.mpr
    refine ⟨by norm_num,(div_le_iff₀ kp').mpr ?_⟩
    norm_num
    exact_mod_cast size
  linarith only [root]

private theorem small_list {d : ℕ} (kp : 0 < k) (size : 2000000*d ≤ k) :
    (1/100:ℝ)*√((2 * (d:ℝ))/k) ≤ 1/100000 := by
  have kp' : (0:ℝ) < k := by exact_mod_cast kp
  have root : √((2 * (d:ℝ))/k) ≤ 1/1000 := by
    apply sqrt_le_iff.mpr
    refine ⟨by norm_num,(div_le_iff₀ kp').mpr ?_⟩
    have : 2000000*(d:ℝ) ≤ k := by exact_mod_cast size
    linarith only [this]
  linarith only [root]

theorem sample (I : Trade u s T F 1) (J : Trade u s T F (-1)) {V C : Lattice → ℝ}
    (top : Orders u g s b₀ T V C 1000000 (1/100) (1/200) k)
    (start : b₀ < I.a) (size : F.card ≤ k)
    (guards : ∀ q ∈ Icc I.a I.b, ∀ i ∈ F,
      historyCost C 1000000 k (u q) i < 1/100 * LineWork.work (u q) i)
    {N : ℝ → ℝ} (share : ∀ q ∈ Icc I.a I.b, ShareBound (u q) F 1 (1/100) k (N q))
    (big : 21200 ≤ k) (cost : 2000000 * H.card ≤ k) :
    I.Suppliers b₀ (99/100) 103890600 H 0 ∧
      (1/2 ≤ I.overlap J ∨ I.Suppliers b₀ (49/100) 25450600 H (I.credit J)) := by
  have kp : 0 < k := by omega
  have sz : (1/100:ℝ)^2 * F.card ≤ k :=
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num)).trans (Nat.cast_le.mpr size)
  have tiny : (∑ p ∈ withReflections H, I.paid p) ≤ 1/100000 := by
    rcases H.eq_empty_or_nonempty with h|h
    · rw [h,I.named_paid_empty]
      norm_num
    exact (I.named_paid top.run share h).le.trans
      (small_list kp ((Nat.mul_le_mul_left _ Finset.card_image_le).trans cost))
  constructor
  · refine I.suppliers top start sz guards share (fun _ => le_rfl) hasSum_zero H
      (class_cap kp (by omega)) ?_
    norm_num [price]
    linarith only [tiny]
  refine or_iff_not_imp_left.mpr fun low => I.suppliers top start sz guards share
    (I.credit_nn J) (I.credit_summable J top.run).hasSum H ?_ ?_
  · have kp' : (0:ℝ) < k := by exact_mod_cast kp
    have bound : (21200:ℝ) ≤ k := by exact_mod_cast big
    have root : √((2 * (25450600:ℕ) : ℝ)/k) ≤ 49 := by
      refine sqrt_le_iff.mpr ⟨by norm_num,(div_le_iff₀ kp').mpr ?_⟩
      norm_num
      linarith only [bound]
    linarith only [root]
  · change ¬ (1:ℝ)/2 ≤ ∑' p, I.credit J p at low
    norm_num [price]
    linarith only [tiny,lt_of_not_ge low]

end Trade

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
  let k := max 21200 (max (2*j) (2000000*H.card))
  have kp : 0 < k := by unfold k; omega
  obtain ⟨_,_,δ,_,_,_,_,dp,_,_,select⟩ := missed_thirteen run old miss
  obtain ⟨V,B,_,choose⟩ := select b₀ old 1000000 (by norm_num) (1/100) (by constructor <;> norm_num)
    (1/200) (by constructor <;> norm_num) k
  obtain ⟨a,t,b,late,_,_,stop,_,free,C,top,_,_,_,L,_,z,S,sub,_,read,_,_,_,_,_,
    G,part,count,classes,_⟩ := choose b₀ ⟨le_rfl,old.2⟩ H j M
  have start := (max_lt_iff.mp late).1
  have ne : G.Nonempty := Finset.card_pos.mp (count.symm ▸ jp)
  have sz := withReflections_card G
  rw [classes] at sz
  have incl : withReflections G ⊆ withReflections S := by
    intro p hp
    exact mem_withReflections.mpr ((mem_withReflections.mp hp).imp (@part _) (@part _))
  obtain ⟨e,f,e',f',hx,hy,left,right,both⟩ := read.trade_budget run (old.1.trans start.le)
    stop.le top.allowance top.factor top.fraction.1 kp (withReflections_nonempty ne) incl
  refine ⟨a,t,b,L,δ,start,stop,dp,z,S,G,free.mono_left sub,part,count,classes,C,k,read,
    e,f,e',f',hx,hy,left,right,?_⟩
  intro x y x' y' xy xy' before after
  obtain ⟨I,J,ix,iy,jx,jy,share,_,guards,_⟩ := both xy xy' before after
  have beginI := (start.trans (left (before (left_mem_Icc.mpr xy.le))).1).trans_eq ix.symm
  exact ⟨I,J,ix,iy,jx,jy,I.sample J top beginI (sz.trans (by unfold k; omega))
    guards share (by unfold k; omega) (by unfold k; omega)⟩

end
end APulso.CutFlow
