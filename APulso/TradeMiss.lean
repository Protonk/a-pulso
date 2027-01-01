import APulso.TradeRemainder
import APulso.TradeUnion
import APulso.TradeLimit
import APulso.Thirteen

/-! On a miss we may prescribe the factor before the search.
Use the same company, the same input reserve and a single supplier
list for every choice of two closed intervals in the returned windows. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows TerminalJoin Set
noncomputable section

variable {u g : ℝ → State} {s T b₀ : ℝ}

namespace Trade

/-- A second reading of the same history. Bring the company inside
the cut and keep the gross price of its trades with the suppliers. -/
def joint (u : ℝ → State) (b₀ z m : ℝ) (D F U : Finset Lattice) : Prop :=
  (1-2/(1000000:ℝ)^2) * ((∑ p ∈ D, ‖(u z).val p‖^2) + ∑ p ∈ F, ‖(u z).val p‖^2) +
    (m+1) * (∫ q in b₀..z, traffic (u q) D F) +
    m * (∫ q in b₀..z, traffic (u q) (D ∪ F) U) ≤
      ∫ q in b₀..z, boundaryIn (u q) (D ∪ F) U

end Trade

/-- M is the threshold on both rates of the larger company S.
The factor m compares the suppliers' gross trade with the sample
and retired keys to what came from outside all three lists. -/
theorem missed_fixed_suppliers (run : Run u g s T) (miss : ¬ Joins u g s T)
    (old : b₀ ∈ Ico s T) (H : Finset Lattice) (j : ℕ) (jp : 0 < j) (M m : ℝ) (mp : 0 < m) :
    ∃ a t b L δ : ℝ, b₀ < a ∧ b < T ∧ 0 < δ ∧
    ∃ z : ℝ × ℝ, ∃ S G : Finset Lattice, Disjoint S (withReflections H) ∧
      G ⊆ S ∧ G.card = j ∧ (G.image fun p => ({p,-p} : Finset Lattice)).card = j ∧
      ∃ C : Lattice → ℝ, ∃ k : ℕ,
      CompanyReading u g b₀ a t b L δ M 0 (fun i x => historyCost C 1000000 k (u x) i)
        (1/100) z S ∧
      ∃ D : Finset Lattice, ∃ e f e' f', z.1 ∈ Ioo e f ∧ z.2 ∈ Ioo e' f' ∧
        Ioo e f ⊆ Ioo a t ∧ Ioo e' f' ⊆ Ioo t b ∧
        Trade.FixedSupply u b₀ e f m C D (withReflections G) (withReflections H) ∧
        (∀ q ∈ Ioo e f, ∀ W ⊆ D,
          Trade.joint u b₀ q m W (withReflections G) (withReflections H)) ∧
        ∀ {x y x' y' : ℝ}, x < y → x' < y' → Icc x y ⊆ Ioo e f → Icc x' y' ⊆ Ioo e' f' →
        ∃ I : Trade u s T (withReflections G) 1, ∃ J : Trade u s T (withReflections G) (-1),
          I.a = x ∧ I.b = y ∧ J.a = x' ∧ J.b = y' ∧
          I.Suppliers b₀ (99/100) 103890600 H 0 ∧
            (1/2 ≤ I.overlap J ∨ I.Suppliers b₀ (49/100) 25450600 H (I.credit J)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((1/100:ℝ)^2 * (m+1)^2 * ((2*j+2*H.card : ℕ):ℝ))
  let k := max n (max 21200 (max (2*j) (2000000*H.card)))
  have kp : 0 < k := by unfold k; omega
  obtain ⟨_,_,δ,_,_,_,_,dp,_,_,select⟩ := missed_thirteen_with_budget run old miss
  obtain ⟨V,B,orders,reserve,choose⟩ := select b₀ old 1000000 (by norm_num) (1/100) (by constructor <;> norm_num)
    (1/200) (by constructor <;> norm_num) k
  obtain ⟨a,t,b,late,_,_,stop,_,free,C,top,covers,_,_,L,_,z,S,sub,_,read,_,_,_,_,_,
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
  have caps := (Ioo_subset_Ioo_iff (hx.1.trans hx.2)).mp left
  have be := start.le.trans caps.1
  have ft := caps.2.trans (read.late.1.trans read.late.2).le |>.trans stop.le
  have size : (1/100:ℝ)^2 * (m+1)^2 *
      ((withReflections G ∪ withReflections H).card:ℝ) ≤ k := by
    have cap := (Finset.card_union_le (withReflections G) (withReflections H)).trans
      (Nat.add_le_add sz ((withReflections_card H).trans
        (Nat.mul_le_mul_left _ Finset.card_image_le)))
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr cap) (by positivity :
      0 ≤ (1/100:ℝ)^2 * (m+1)^2)).trans (hn.le.trans (Nat.cast_le.mpr (le_max_left ..)))
  have point (q) (hq : q ∈ Ioo e f) :
      ShareBound (u q) (withReflections G) 1 (1/100) k
        (∑ i ∈ withReflections G, receiving u g b₀ q i) ∧
      ∀ i ∈ withReflections G, historyCost C 1000000 k (u q) i < 1/100 * LineWork.work (u q) i := by
    obtain ⟨y,qy,yf⟩ := exists_between hq.2
    obtain ⟨y',zy,yf'⟩ := exists_between hy.2
    obtain ⟨I,_,ix,iy,_,_,share,_,guards,_⟩ :=
      both qy zy (Icc_subset_Ioo hq.1 yf) (Icc_subset_Ioo hy.1 yf')
    have mem : q ∈ Icc I.a I.b := by rw [ix,iy]; exact left_mem_Icc.mpr qy.le
    exact ⟨share _ mem,guards _ mem⟩
  obtain ⟨D,d,h,center,inside,fixed⟩ := Trade.choose_fixed orders reserve covers top.allowance
    hx be ft (reflected_mem G) (N := fun q => ∑ i ∈ withReflections G, receiving u g b₀ q i)
    (fun q hq => (point q hq).1) (fun q hq => (point q hq).2) mp.le
    (by unfold k; omega) (by unfold k; omega) size
  have away : Disjoint (withReflections G) (withReflections H) := by
    refine Finset.disjoint_left.mpr fun p hp ph => ?_
    rcases mem_withReflections.mp hp with hit|hit
    · exact Finset.disjoint_left.mp free (sub (part hit)) ph
    exact Finset.disjoint_left.mp free (sub (part hit)) ((reflected_mem H p).mpr ph)
  refine ⟨a,t,b,L,δ,start,stop,dp,z,S,G,free.mono_left sub,part,count,classes,C,k,read,
    D,d,h,e',f',center,hy,inside.trans left,right,fixed,?_,?_⟩
  · intro q hq W ws
    have hq' := inside hq
    exact Trade.boundary_union_high orders reserve covers
      ⟨be.trans hq'.1.le,hq'.2.trans_le ft⟩ mp.le size (fixed.off.mono_left ws) away
      (fun p hp => ((fixed.live q hq).1 p (ws hp)).1) (fixed.company q hq)
  intro x y x' y' xy xy' before after
  obtain ⟨I,J,ix,iy,jx,jy,share,_,guards,_⟩ := both xy xy' (before.trans inside) after
  have beginI := (be.trans_lt (inside (before (left_mem_Icc.mpr xy.le))).1).trans_eq ix.symm
  exact ⟨I,J,ix,iy,jx,jy,I.sample J top beginI (sz.trans (by unfold k; omega))
    guards share (by unfold k; omega) (by unfold k; omega)⟩

end
end APulso.CutFlow
