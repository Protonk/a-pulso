import APulso.CompanyTrim

/-! Trim each of two passages to a prescribed integral. At the later
passage also impose a ceiling proportional to the height at the split. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

open Real

private theorem smaller_reading {f : ℝ → ℝ} {a t r : ℝ}
    (nn : ∀ x, 0 ≤ f x) (fi : IntervalIntegrable f volume a t)
    (rp : 0 < r) (large : r ≤ ∫ x in a..t, f x) :
    ∃ g : ℝ → ℝ, (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ f x) ∧
      IntervalIntegrable g volume a t ∧ (∫ x in a..t, g x) = r := by
  let c := r/(∫ x in a..t, f x)
  have pos := rp.trans_le large
  have cp : 0 < c := div_pos rp pos
  have co : c ≤ 1 := (div_le_one pos).mpr large
  refine ⟨fun x => c*f x,fun x => mul_nonneg cp.le (nn x),
    fun x => mul_le_of_le_one_left (nn x) co,fi.const_mul c,?_⟩
  rw [intervalIntegral.integral_const_mul]
  exact div_mul_cancel₀ r pos.ne'

private theorem capped_reading {f : ℝ → ℝ} {t b r d : ℝ} (tb : t ≤ b)
    (nn : ∀ x, 0 ≤ f x) (fi : IntervalIntegrable f volume t b)
    (sq : IntervalIntegrable (fun x => f x ^ 2) volume t b)
    (dp : 0 < d) (rp : 0 < r) (large : 2*r ≤ ∫ x in t..b, f x)
    (bill : (∫ x in t..b, f x ^ 2) ≤ r*d) :
    ∃ g : ℝ → ℝ, (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ f x) ∧ (∀ x, g x ≤ d) ∧
      IntervalIntegrable g volume t b ∧ (∫ x in t..b, g x) = r := by
  have ci : IntervalIntegrable (fun _ => d) volume t b := intervalIntegrable_const
  have mi : IntervalIntegrable (fun x => min (f x) d) volume t b :=
    ⟨fi.1.inf ci.1,fi.2.inf ci.2⟩
  have loss := intervalIntegral.integral_mono_on tb fi (mi.add (sq.div_const d))
    (fun x _ => by
      rcases le_total (f x) d with low|high
      · rw [min_eq_left low]
        exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right high,← sub_le_iff_le_add',le_div_iff₀ dp]
        nlinarith [sq_nonneg (f x - d)])
  rw [intervalIntegral.integral_add mi (sq.div_const d),intervalIntegral.integral_div] at loss
  obtain ⟨g,gn,le,gi,eq⟩ := smaller_reading (fun x => le_min (nn x) dp.le) mi rp
    (by linarith only [loss,large,(div_le_iff₀ dp).mpr bill])
  exact ⟨g,gn,fun x => (le x).trans (min_le_left ..),fun x => (le x).trans (min_le_right ..),
    gi,eq⟩

variable {u g : ℝ → State} {s r a t b T σ L C K α N Z D l : ℝ}
  {R : Lattice → ℝ → ℝ} {F : Finset Lattice} {U : Lattice → ℝ}


private theorem smaller_cost {A G : Lattice → ℝ → ℝ} {J : Finset Lattice} {v : Lattice → ℝ}
    (sub : J ⊆ F) (nn : ∀ i, 0 ≤ v i)
    (orig : RectRates F A U a t) (guard : RectRates F G U a t)
    (le : ∀ i x, G i x ≤ A i x) :
    (∑ p ∈ J, (∫ x in a..t, (G p x)^2) / v p) ≤
      (∑ p ∈ F, (∫ x in a..t, (A p x)^2) / v p) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub (fun p _ _ =>
    div_nonneg (intervalIntegral.integral_nonneg guard.ordered (fun _ _ => sq_nonneg _))
      (nn p))).trans (Finset.sum_le_sum fun p hp => ?_)
  exact div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on_of_le_Ioo orig.ordered
    (guard.integrable p hp) (orig.integrable p hp) (fun x hx =>
      pow_le_pow_left₀ (guard.nonneg p hp x hx) (le p x) 2)) (nn p)

open Brocot in
theorem GuardedBand.trim (h : GuardedBand u g r a t b T σ L C K α N Z D R l F)
    (run : Run u g s T) (hr : r ∈ Ico s T)
    (pass : TwoPassages u g r a t b σ L F U) (safe : ProtectedPassages u g r a t b σ L F U R l)
    (bill : (∑ p ∈ F, U p ^ 2 / ‖(u t).val p‖^2) ≤ (4*C^2 + 4*C*K^2)*L^2*N) :
    ∃ J P Q, CompanyRates J F (protectedEarly u g r a t σ L R l)
      (protectedRate R l (upperStrip u g r t σ)) P Q U (fun p => ‖(u t).val p‖^2)
      (loss u t b) (receiptWeight u a t L) a t b σ L C N Z D
      ((512*C/σ)*(b-t)*L^2*N^3/Z) (32*√(D*((4*C^2+4*C*K^2)*L^2*N))/Z) := by
  have cp := zero_lt_one.trans_le h.cap.one
  have lp := pass.scale
  have np := zero_lt_one.trans_le h.np
  have sp := h.margin
  have zp := h.zp
  have hp := sub_pos.mpr h.late
  have rt := h.ra.trans h.early.le
  have upper (i) (hi : i ∈ F) := (h.band i hi).2
  have size : (F.card : ℝ) ≤ (5*N)^3 := by
    have sub : F ⊆ cube ⌊2*N⌋₊ := fun i hi =>
      (mem_cube i _).mpr (Nat.le_floor ((radius_le i).trans (upper i hi)))
    refine (Nat.cast_le.mpr (Finset.card_le_card sub)).trans ?_
    rw [card_cube]
    push_cast
    exact pow_le_pow_left₀ (by positivity)
      (by linarith only [h.np,Nat.floor_le (by positivity : 0 ≤ 2*N)]) 3
  let v (i : Lattice) := ‖(u t).val i‖^2
  let Y (i) := ∫ y in t..b, (upperStrip u g r t σ i y)^2
  let B := (512*C/σ)*(b-t)*L^2*N^3/Z
  have bp : 0 < B := by unfold B; positivity
  have vp := h.height run hr
  have cg := giving_cost_on run hr rt h.late h.attained F h.cap.clock vp σ
  have ca := receipt_cost_on run hr h.ra h.early h.late.le h.attained h.cap h.small h.np
  obtain ⟨J,sub,mass,ratio,floor',norm,cap⟩ := company_trim (q := loss u t b) (Y := Y) (v := v)
    sp cp lp np zp h.dp hp size vp (fun i hi => (h.rows i hi).lost) pass.pos
    (fun _ _ => intervalIntegral.integral_nonneg h.late.le (fun _ _ => sq_nonneg _))
    h.mass h.moment bill cg
  have left (i) (hi : i ∈ J) :=
    smaller_reading (fun _ => protectedRate_nn ..) (safe.early_int i)
      (mul_pos (by positivity : 0 < σ/10) (vp i (sub hi)))
      (le_trans (by ring_nf; exact le_rfl) (safe.receipts i (sub hi)).1)
  choose! P pn pl pi eq using left
  have right (i) (hi : i ∈ J) := capped_reading h.late.le (fun _ => protectedRate_nn ..)
    (safe.late_int i) (safe.late.integrable i (sub hi))
    (mul_pos bp (vp i (sub hi))) (mul_pos (by positivity : 0 < σ/4) (h.rows i (sub hi)).lost)
    (le_trans (by ring_nf; exact le_rfl) (safe.receipts i (sub hi)).2)
    ((intervalIntegral.integral_mono_on h.late.le (safe.late.integrable i (sub hi))
      (pass.late.integrable i (sub hi)) (fun y _ =>
        pow_le_pow_left₀ (protectedRate_nn ..) (safe.late_le i y) 2)).trans
      (((div_le_iff₀ (vp i (sub hi))).mp (cap i hi)).trans_eq (by unfold B; ring)))
  choose! Q qn ql qc qi eq' using right
  refine ⟨J,P,Q,sub,safe.early,safe.late,pass.pos,fun i hi => vp i (sub hi),mass,ratio,floor',
    norm,pn,qn,?_,ql,qc,pi,qi,eq,eq',?_,?_,fun x => receiptWeight_one u a t x lp,
    ((weight_cont run (hr.1.trans h.ra) h.early.le (h.late.trans h.attained) L).pow 2).intervalIntegrable,
    weight_cost_of_diss run hr h.ra h.early h.late.le h.attained h.cap.scale h.cap.diss⟩
  · intro i hi x
    rw [protectedEarly,mul_div_cancel₀ _ (zero_lt_one.trans_le (receiptWeight_one u a t x lp)).ne']
    exact pl i hi x
  · exact (smaller_cost sub (v := v) (fun _ => sq_nonneg _)
      pass.early safe.early safe.early_le).trans ca
  · exact (smaller_cost sub (v := v) (fun _ => sq_nonneg _)
      pass.late safe.late safe.late_le).trans cg

end
end APulso.CutFlow
