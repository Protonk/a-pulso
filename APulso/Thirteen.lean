import APulso.ThirteenBand
import APulso.ThirteenBlock
import APulso.ThirteenChild
import APulso.ThirteenDates
import APulso.ThirteenHistory
import APulso.ThirteenParent
import APulso.ThirteenSelect

/-! Start from a missed forced endpoint. A single window allowance
serves every retained transfer on both strips, including both inputs.
Its price is paid on the full parent list before choosing an octave. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows TerminalJoin Set
noncomputable section

variable {u g : ℝ → State} {s r T : ℝ}

/-- All five prices precede the old film and all the requests. B is
fixed before choosing how late to wait. C is local to the block. Each
of the three participants in a retained order there owes an earlier
order using B, and all three participants in that order owe earlier
orders using V. The sample can avoid one more list at the end. -/
theorem missed_thirteen_with_budget (run : Run u g s T) (hr : r ∈ Ico s T) (miss : ¬ Joins u g s T) :
    ∃ η μ δ κ χ : ℝ, 0 < η ∧ 0 < μ ∧ 0 < δ ∧ 0 < κ ∧ 0 < χ ∧
      ∀ b₀ ∈ Ico s T, ∀ A : ℝ, 1 ≤ A → ∀ l ∈ Ioo (0:ℝ) 1, ∀ ε ∈ Ioo (0:ℝ) 1, ∀ k : ℕ,
      ∃ V B, Orders u g s b₀ T V B A l ε k ∧
      (∀ i ≠ 0, 2*k/(l^2*length i^2) * (∫ w in b₀..T, Brocot.inputSquares (u w) i) ≤ B i^2) ∧
      ∀ a₀ ∈ Ico r T, ∀ (H : Finset Lattice) (j : ℕ) (M : ℝ),
      ∃ a t b : ℝ, max a₀ b₀ < a ∧ a < t ∧ t < b ∧ b < T ∧
        ∃ G : Finset Lattice, Disjoint G (H ∪ H.image (fun p => -p)) ∧
        ∃ C, Orders u g s b₀ T V C A l ε k ∧ (∀ i, B i ≤ C i) ∧
          (∀ {i x}, x ∈ Ioo a b → Above C A (u x) i → EarlierOrder u g s b₀ x B A l ε k i) ∧
          CompanyBlock u g r a t b T η μ δ κ χ M 0 (fun i x => historyCost C A k (u x) i) l G j ∧
          ThirteenReading u g s r b₀ a t b A l μ δ κ χ M V B C 0 k G j := by
  obtain ⟨C,ρ,co,rp,parent⟩ := missed_parent run hr miss
  obtain ⟨B₁,b₁,low⟩ := work_spectra run hr co (le_refl 1)
  obtain ⟨K,σ,d,τ,ko,sp,small,dp,tp,select⟩ := thirteen_select run hr co b₁ rp
  obtain ⟨B₂,b₂,estimates⟩ := work_spectra run hr co ko
  obtain ⟨J,jo,openings⟩ := two_openings (K := K) run hr b₂ tp
  obtain ⟨γ,R₄,gp,child⟩ := thirteen_child run hr b₂ ko sp small rp dp
  obtain ⟨α,κ,Z₀,ap,kp,zp,band⟩ := thirteen_band run hr b₂ ko sp small gp dp
  obtain ⟨η,μ,δ,χ,ep,mp,price,xp,clear⟩ := thirteen_of_guarded_band run hr
    (one_le_mul_of_one_le_of_one_le ko b₂) (zero_lt_one.trans_le ko) sp ap kp zp
  refine ⟨η,μ,δ,κ,χ,ep,mp,price,kp,xp,?_⟩
  intro b₀ hb A ha l hl ε he k
  obtain ⟨V,hv⟩ := inventory run hb
  obtain ⟨B,orders,list⟩ := orders_with_budget run hb hv ha hl.1 hl.2 he.1 he.2 k
  obtain ⟨W,R₁,wo,cost⟩ := history_window_price run orders.allowance ha he.1 hl.1 k
    dp jo (mul_pos (div_pos hl.1 (by norm_num : (0:ℝ) < 4)) tp)
  refine ⟨V,B,orders,list,?_⟩
  intro a₀ ha₀ H j M
  obtain ⟨w,wt,finish⟩ := clear j M
  obtain ⟨R₂,pick⟩ := select l hl.1 (H ∪ H.image (fun p => -p))
  obtain ⟨z,zt,R₃,start⟩ := openings W wo (max w (max a₀ b₀)) (max_lt wt (max_lt ha₀.2 hb.2))
  obtain ⟨h,P,Q,U,X,D,t,b,big,sc,zt',_,tb,bt,long,short,slope,score⟩ :=
    parent z zt (max R₁ (max R₂ (max R₃ R₄)))
  rw [max_le_iff,max_le_iff,max_le_iff] at big
  obtain ⟨r₁,r₂,r₃,r₄⟩ := big
  obtain ⟨later,_,hist,earlier⟩ := estimates sc
  obtain ⟨c,e,late,rc,ce,et,room,opening,cheap,left,right⟩ :=
    start r₃ sc hist earlier zt' tb bt short
  obtain ⟨wc,live⟩ := max_lt_iff.mp late
  have eb := et.trans tb
  obtain ⟨Y,top,covers,bill,prior,last⟩ :=
    finish orders list c b (max_lt_iff.mp live).2.le (ce.trans eb.le) bt
  have paid := cost r₁ sc.frequency sc.reserve (hr.1.trans rc) ce eb.le bt
    top.allowance bill cheap left right
  have re := rc.trans ce
  obtain ⟨F,fresh,ready,cut,high,bills,lowAtStart,mass⟩ :=
    pick (X := fun i x => historyCost Y A k (u x) i) sc (low sc).2.1
      r₂ re et tb bt long short slope score opening paid
  obtain ⟨y,v,ty,yv,vb,spare,len,I,part,rows,safe,large⟩ :=
    child r₄ sc later re et tb bt long short hl.1 top.bandError ready cut high bills lowAtStart mass
  have size (p) (hp : p ∈ I) {d : ℝ} (fit : d ≤ b-t) :=
    (mul_le_mul_of_nonneg_left fit (sq_nonneg _)).trans (cut p (part hp))
  have vt := vb.trans bt
  obtain ⟨a,L,N,Z,D',G,ea,sub,share,floor,hG⟩ :=
    band sc later re (et.trans_le ty) yv vt (spare.trans (sub_le_sub_right bt.le _))
      (room.trans (sub_le_sub_right ty _)) len top.bandError rows
      (fun p hp => size p hp (sub_le_sub vb.le ty)) (fun p hp => size p hp long)
      (fun p hp => high p (part hp)) safe large
  have ca := ce.trans ea
  have inside : Ioo a v ⊆ Ioc c b := fun _ hx => ⟨ca.trans_lt hx.1,hx.2.le.trans vb.le⟩
  exact ⟨a,y,v,live.trans_le ca,hG.early,yv,vt,G,fresh.mono_left (sub.trans part),Y,top,covers,
    fun hx => prior (inside hx),last (wc.trans_le ca) inside hG share floor⟩

/-- The same selection without retaining the input square bound. -/
theorem missed_thirteen (run : Run u g s T) (hr : r ∈ Ico s T) (miss : ¬ Joins u g s T) :
    ∃ η μ δ κ χ : ℝ, 0 < η ∧ 0 < μ ∧ 0 < δ ∧ 0 < κ ∧ 0 < χ ∧
      ∀ b₀ ∈ Ico s T, ∀ A : ℝ, 1 ≤ A → ∀ l ∈ Ioo (0:ℝ) 1, ∀ ε ∈ Ioo (0:ℝ) 1, ∀ k : ℕ,
      ∃ V B, Orders u g s b₀ T V B A l ε k ∧
      ∀ a₀ ∈ Ico r T, ∀ (H : Finset Lattice) (j : ℕ) (M : ℝ),
      ∃ a t b : ℝ, max a₀ b₀ < a ∧ a < t ∧ t < b ∧ b < T ∧
        ∃ G : Finset Lattice, Disjoint G (H ∪ H.image (fun p => -p)) ∧
        ∃ C, Orders u g s b₀ T V C A l ε k ∧ (∀ i, B i ≤ C i) ∧
          (∀ {i x}, x ∈ Ioo a b → Above C A (u x) i → EarlierOrder u g s b₀ x B A l ε k i) ∧
          CompanyBlock u g r a t b T η μ δ κ χ M 0 (fun i x => historyCost C A k (u x) i) l G j ∧
          ThirteenReading u g s r b₀ a t b A l μ δ κ χ M V B C 0 k G j := by
  obtain ⟨η,μ,δ,κ,χ,ep,mp,dp,kp,xp,pick⟩ := missed_thirteen_with_budget run hr miss
  refine ⟨η,μ,δ,κ,χ,ep,mp,dp,kp,xp,?_⟩
  intro b₀ hb A ha l hl ε he k
  obtain ⟨V,B,orders,_,choose⟩ := pick b₀ hb A ha l hl ε he k
  exact ⟨V,B,orders,choose⟩

end
end APulso.CutFlow
