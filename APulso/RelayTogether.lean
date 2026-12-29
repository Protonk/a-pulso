import APulso.RelayActualForest

/-! Place the forests of §1.33.1 on the same interval as the current
and earlier selection estimates of §§1.33.13–19. -/

namespace APulso.RelayTogether
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime MeasureTheory Set Filter
open scoped Classical
noncomputable section

open RelayMarks RelayLate RelayInterval RelayActualForest RelayNames
open RelayDeletion (without signed)
open scoped Topology

variable {a : State} {v g : ℝ → State} {U : ℝ → ℝ}
  {b H s θ A L α V ε : ℝ} {d : ℕ}

/-- Compare two allowances. A history must avoid a fixed list of
weight A. At any receiving date one may independently delete current
pairs using a list of weight (A+3N)(1+X). -/
def Together (a : State) (g : ℝ → State) (b H s θ M₀ : ℝ) (d N : ℕ)
    (A L α V ε : ℝ) (U : ℝ → ℝ) : Prop :=
  ∃ r e u η M G l h, s ≤ r ∧ Prefix a g b H r u ∧ Prefix a g b H e u ∧
    η ∈ Ioo (0 : ℝ) 1 ∧ 0 ≤ M ∧ M₀ ≤ M ∧ l < h ∧ Ioo l h ⊆ Ioo r e ∧
    Family u r e θ η M d N A G (Ioo l h) ∧
    ∀ t ∈ Ioo l h,
      Works (u t) (marked u r θ η M d t) G (A+3*N) (max 3 L) α V ε ∧
      ∀ F, Allowed (u t) (A+3*N) F → ∀ S, RelayMotion.Selection S U r t →
        let I := inputs (without G (signed F))
        0 < RelayActual.demand u r t θ η M d I ∧
        RelayMotion.total (u t) I (RelayMotion.received u S r t) /
          RelayActual.demand u r t θ η M d I < ε

/-- The threshold can be made as large as the forest reserve requires.
The same arc and interval witness every conclusion. -/
theorem application (base : Prefix a g b H s v) (hb : 0 ≤ b)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H))
    (miss : forcedEndpoint g b H a = none) (B : Budget a g b H U)
    (ht : θ ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ A) (hv : 0 ≤ V)
    (hp : α ∈ Ioo (0 : ℝ) 1) (he : 0 < ε) (hd : 0 < d)
    (L M₀ : ℝ) (N : ℕ) : Together a g b H s θ M₀ d N A L α V ε U := by
  have ha' : (0:ℝ) ≤ A+3*N := by positivity
  have hl : (0:ℝ) ≤ max 3 L := le_max_of_le_left (by norm_num)
  obtain ⟨p⟩ := parameters ha' hl hp he V
  let δ := (1-p.η)/2
  have hd' : 0 < δ := half_pos (sub_pos.mpr p.eta.2)
  have slack : p.η + δ < 1 := by unfold δ; linarith [p.eta.2]
  let R := 8 * (A + RelayForest.reserve (3*N) d) + 108
  let M := max M₀ (Real.sqrt R / δ)
  have below : Real.sqrt R / δ ≤ M := le_max_right _ _
  have hm : 0 ≤ M := (div_nonneg (Real.sqrt_nonneg _) hd'.le).trans below
  have room : R ≤ (δ*M)^2 := by
    exact (show R ≤ Real.sqrt R ^ 2 by rw [Real.sq_sqrt']; exact le_max_left _ _).trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      ((div_le_iff₀' hd').mp below) 2)
  obtain ⟨r,w,sr,pr,_,small⟩ := RelayActual.late base hb cg miss B ht.1 hp.1 he
  have high := RelayApplication.excess pr hb cg miss ht.2 p.eta.1 hm d p.beta
  obtain ⟨e,u,pu,t,hit,big⟩ := high.obtain_date pr.date.1
    ((Primitive.continuous3 cg).mono (Icc_subset_Icc_left hb)) p.hd.le p.gap
  have arc := pu.arc.restrict pr.date.1 le_rfl
  obtain ⟨G,l,h,inside,sub,all⟩ := interval p arc hit ha' hl hv he hm big
  have keep := near arc hit ht.1 hm hd' slack room ha (le_max_left _ _) hp.1 (all t inside)
  obtain ⟨J,hj,forests⟩ := eventually_smallSets.mp keep
  obtain ⟨l',h',center,smaller⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hj (Ioo_mem_nhds inside.1 inside.2))
  have re := hit.1.trans hit.2
  refine ⟨r,e,u,p.η,M,G,l',h',sr,pu.restrict ⟨pr.date.1,re.le⟩,pu,p.eta,hm,le_max_left _ _,
    center.1.trans center.2,fun _ hy => sub (smaller hy).2,
    forests _ (fun _ hy => (smaller hy).1),?_⟩
  intro y hy
  have yh := (smaller hy).2
  refine ⟨all y yh,?_⟩
  intro F ok S sel
  have good := (all y yh).1 F ok
  have ry := (sub yh).1.le
  exact small y u (pu.restrict ⟨pr.date.1.trans ry,(sub yh).2.le⟩) ry S sel _ good.current
    p.η M d hd good.marked_inputs

/-- In particular the one-output rule has no additional cost premise. -/
theorem switching (base : Prefix a g b H s v) (hb : 0 ≤ b)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H))
    (miss : forcedEndpoint g b H a = none) (ht : θ ∈ Ioo (0 : ℝ) 1)
    (ha : 0 ≤ A) (hp : α ∈ Ioo (0 : ℝ) 1) (he : 0 < ε) (hd : 0 < d)
    (L M₀ : ℝ) (N : ℕ) : Together a g b H s θ M₀ d N A L α 1 ε (fun _ => 1) :=
  application base hb cg miss
    (constant a ((Primitive.continuous3 cg).mono (Icc_subset_Icc_left hb)) zero_le_one)
    ht ha zero_le_one hp he hd L M₀ N

end
end APulso.RelayTogether
