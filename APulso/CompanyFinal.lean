import APulso.CompanyRead
import APulso.CompanyFraction
import APulso.HistorySecond

/-! A single late block pays for the common rates, joint credit and
history tests. The amounts precede all choices of history, error budget,
size of the company, lateness and retired names. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

open Real

/-- The price comes from a region all of whose interior points pass
the common-rate tests. The selected pair of dates lies in this region. -/
structure CompanyBlock (u g : ℝ → State) (r a t b T η μ δ κ χ M : ℝ)
    (E : Lattice → ℝ) (R : Lattice → ℝ → ℝ) (l : ℝ) (F : Finset Lattice) (j : ℕ) : Prop where
  room : b-t ≤ T-b
  paid : ∃ σ L U, TwoPassages u g r a t b σ L F U ∧
    ProtectedPassages u g r a t b σ L F U R l ∧ 1 ≤ L ∧
    ∃ Ω : Set (ℝ × ℝ), NullMeasurableSet Ω (companyMeasure a t b) ∧
      CompanyRegion u g r a t b σ L δ R l F Ω ∧
      let A := protectedEarly u g r a t σ L R l
      let G := protectedRate R l (upperStrip u g r t σ)
      let J := commonCredit F A G U a t b j μ μ Ω
      η ≤ J ∧ J ≤ twoCredit F (fun i x => receiving u g r x i) (fun i y => matched u g r y i) a t b ∧
      (∀ z ∈ Ω, z.1 ∈ Ioo a t → z.2 ∈ Ioo t b →
        CompanyReading u g r a t b L δ M E R l z (company F A G z)) ∧
      ∃ z ∈ Ω, CompanyReading u g r a t b L δ M E R l z (company F A G z) ∧
        j < ((company F A G z).image fun p => ({p,-p} : Finset Lattice)).card ∧
        μ < √(t-a) * (∑ i ∈ F, receiving u g r z.1 i) ∧
        μ < √(b-t) * (∑ i ∈ F, matched u g r z.2 i) ∧
        κ*(L*√(b-t)) ≤ score u t b ∧
        χ*(∑ i ∈ F, receiving u g r z.1 i) ≤ L^3*(∑ i ∈ company F A G z, receiving u g r z.1 i) ∧
        χ*(∑ i ∈ F, matched u g r z.2 i) ≤ L^3*(∑ i ∈ company F A G z, matched u g r z.2 i)

variable {u g : ℝ → State} {s r a t b T σ L C K α N Z D l : ℝ}
  {R : Lattice → ℝ → ℝ} {F : Finset Lattice} {U : Lattice → ℝ}

variable {η μ δ κ χ M : ℝ} {j : ℕ} {E : Lattice → ℝ}

theorem CompanyBlock.read (block : CompanyBlock u g r a t b T η μ δ κ χ M E R l F j) :
    ∃ L, 1 ≤ L ∧ ∃ z, ∃ S ⊆ F, j < (S.image fun p => ({p,-p} : Finset Lattice)).card ∧
      CompanyReading u g r a t b L δ M E R l z S ∧
      κ*(L*√(b-t)) ≤ score u t b ∧
      χ*(∑ i ∈ F, receiving u g r z.1 i) ≤ L^3*(∑ i ∈ S, receiving u g r z.1 i) ∧
      χ*(∑ i ∈ F, matched u g r z.2 i) ≤ L^3*(∑ i ∈ S, matched u g r z.2 i) := by
  obtain ⟨_,L,_,_,_,lo,_,_,_,_,_,_,z,_,read,many,_,_,rest⟩ := block.paid
  exact ⟨L,lo,z,_,Finset.filter_subset ..,many,read,rest⟩

theorem CompanyBlock.credit (block : CompanyBlock u g r a t b T η μ δ κ χ M E R l F j) :
    η ≤ twoCredit F (fun i x => receiving u g r x i) (fun i y => matched u g r y i) a t b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hi,le,_⟩ := block.paid
  exact hi.trans le

private theorem company_block (run : Run u g s T) (hr : r ∈ Ico s T)
    (h : GuardedBand u g r a t b T σ L C K α N Z D R l F) (cost : BandError u s T R) (lp : 0 < l) (hl : l < 1)
    (dp : 0 < δ) (pass : TwoPassages u g r a t b σ L F U)
    (safe : ProtectedPassages u g r a t b σ L F U R l)
    (reserve : ∀ i ∈ F, E i ≤ σ*‖(u t).val i‖^2/4)
    (tiny : √(t-a)*M ≤ δ ∧ √L*(√(b-t)*M) ≤ δ)
    {Ω : Set (ℝ × ℝ)} (ho : NullMeasurableSet Ω (companyMeasure a t b))
    (region : CompanyRegion u g r a t b σ L δ R l F Ω)
    (score : κ*(L*√(b-t)) ≤ score u t b)
    {P : ℝ} (pp : 0 < P) (floor : P ≤ N*Z) (kp : 0 < K)
    (ep : 0 < η)
    (pay : η ≤ commonCredit F (protectedEarly u g r a t σ L R l)
      (protectedRate R l (upperStrip u g r t σ)) U a t b j μ μ Ω) :
    CompanyBlock u g r a t b T η μ δ κ (fractionPrice δ σ C K P) M E R l F j := by
  obtain ⟨z,hz,hx,hy,count,left,right⟩ := commonCredit_pos (ep.trans_le pay)
  have read (q : ℝ × ℝ) := region.read (z := q) run hr cost lp hl dp h safe reserve tiny
  refine ⟨h.room,σ,L,U,pass,safe,h.cap.scale,Ω,ho,region,pay,
    (commonCredit_le safe.early safe.late pass.pos ho j μ μ).trans
      (safe.credit run hr h.ra h.early h.late h.attained pass j μ μ),read,
    z,hz,read z hz hx hy,Nat.lt_of_mul_lt_mul_left (count.trans_le (class_count _)),
    left.trans_le ?_,right.trans_le ?_,score,company_fraction h pp floor kp (read z hz hx hy) dp⟩
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      (safe.early_le i z.1).trans ((weightedStrip_le u g r a t σ z.1 pass.scale i).2.trans
        (lowerStrip_le ..))) (sqrt_nonneg _)
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      (safe.late_le i z.2).trans (upperStrip_le ..)) (sqrt_nonneg _)

/-- The deadline depends on the requested readings and headcount.
The window, error and reserve may all be chosen afterwards. Only the
estimates in the selected band and the two lower bounds enter here. -/
theorem companies_of_guarded_band (run : Run u g s T) (hr : r ∈ Ico s T)
    (co : 1 ≤ C) (kk : 0 < K) (sp : 0 < σ) (ap : 0 < α) (kp : 0 < κ) {P : ℝ} (pp : 0 < P) :
    ∃ η μ δ χ : ℝ, 0 < η ∧ 0 < μ ∧ 0 < δ ∧ 0 < χ ∧
      ∀ (j : ℕ) (M : ℝ), ∃ w < T, ∀ {a t b L N Z D l : ℝ}
        {F : Finset Lattice} {R : Lattice → ℝ → ℝ} {E : Lattice → ℝ},
        w < a → GuardedBand u g r a t b T σ L C K α N Z D R l F →
        BandError u s T R → l ∈ Ioo (0:ℝ) 1 →
        κ*(L*√(b-t)) ≤ score u t b → P ≤ N*Z →
        (∀ i ∈ F, E i ≤ σ*‖(u t).val i‖^2/4) →
        CompanyBlock u g r a t b T η μ δ κ χ M E R l F j := by
  obtain ⟨δ,dp,region⟩ := company_region ap sp co
  let e := companyPrice α σ C K
  have ep : 0 < e := companyPrice_pos ap sp (zero_lt_one.trans_le co) K
  let μ := √(e/8)
  have eq : μ^2 = e/8 := Real.sq_sqrt (by positivity)
  have cp := zero_lt_one.trans_le co
  refine ⟨e/2,μ,δ,_,half_pos ep,by unfold μ; positivity,dp,fractionPrice_pos dp sp cp kk pp,?_⟩
  intro j M
  obtain ⟨w,wt,deadline⟩ := company_deadline run dp kp M
  obtain ⟨z,zt,cheap⟩ := strip_diagonal_late run hr (by positivity : 0 < e/(8*((j:ℝ)+1)))
  refine ⟨max w z,max_lt wt zt,?_⟩
  intro a t b L N Z D l F R E late h cost hl score floor reserve
  obtain ⟨wa,za⟩ := max_lt_iff.mp late
  obtain ⟨U,pass,safe,bill⟩ := h.passages run hr cost hl.1
  obtain ⟨J,P,Q,rates⟩ := h.trim run hr pass safe bill
  obtain ⟨Ω,ho,tests,pay⟩ := region run hr cost hl.1 h rates
  have tiny := deadline a t b L wa (hr.1.trans h.ra) h.early h.late h.attained h.cap.scale score
  have small := (safe.diagonal pass).trans_lt (cheap t b (za.trans h.early)
    (h.ra.trans_lt h.early) h.late h.attained F σ)
  have bound := (lt_div_iff₀ (by positivity : 0 < 8*((j:ℝ)+1))).mp small
  refine company_block run hr h cost hl.1 hl.2 dp
    pass safe reserve tiny ho tests score pp floor kk (half_pos ep) ?_
  have le := pay.trans (companyMass_le_commonCredit safe.early safe.late pass.pos ho j μ μ)
  change e ≤ _ at le
  linarith only [le,bound,eq]

/-- A missed forced horizon forces large companies for every error
with a band bound. The number and both raw readings can be prescribed. -/
theorem missed_companies (run : Run u g s T) (hr : r ∈ Ico s T) (miss : ¬ Joins u g s T) :
    ∃ η μ δ κ χ : ℝ, 0 < η ∧ 0 < μ ∧ 0 < δ ∧ 0 < κ ∧ 0 < χ ∧
      ∀ E : Lattice → ℝ, (∀ i, 0 ≤ E i) → Summable (fun i => length i * E i) →
      ∀ R, BandError u s T R → ∀ l ∈ Ioo (0:ℝ) 1, ∀ a₀ ∈ Ico r T,
      ∀ (H : Finset Lattice) (j : ℕ) (M : ℝ),
      ∃ a t b : ℝ, a₀ < a ∧ a < t ∧ t < b ∧ b < T ∧
        ∃ F : Finset Lattice, Disjoint F (H ∪ H.image (fun p => -p)) ∧
          CompanyBlock u g r a t b T η μ δ κ χ M E R l F j := by
  obtain ⟨C,K,σ,α,κ,co,ko,sp,ap,kp,blocks⟩ := missed_guarded_band run hr miss
  have cp := zero_lt_one.trans_le co
  have kk := zero_lt_one.trans_le ko
  have pp := laterPrice_pos ap (by positivity : 0 < (κ/4/C)^2/4) kk
  obtain ⟨η,μ,δ,χ,ep,mp,dp,xp,next⟩ := companies_of_guarded_band run hr co kk sp ap kp pp
  refine ⟨η,μ,δ,κ,χ,ep,mp,dp,kp,xp,?_⟩
  intro E en fin R cost l hl a₀ ha H j M
  obtain ⟨w,wt,close⟩ := next j M
  obtain ⟨a,t,b,L,N,Z,D,F,late,fresh,score,floor,reserve,h⟩ :=
    blocks E en fin R cost l hl.1 (max a₀ w)
      ⟨ha.1.trans (le_max_left ..),max_lt ha.2 wt⟩ (H ∪ H.image (fun p => -p))
  obtain ⟨aa,wa⟩ := max_lt_iff.mp late
  exact ⟨a,t,b,aa,h.early,h.late,h.attained,F,fresh,
    close wa h cost hl score floor reserve⟩

/-- Record any old history, set the growth multiple A, the fraction l
and the accuracy ε of the earlier receipt, and allow k further deletions
at every output and date. Every retained participant admits that receipt. -/
theorem missed_orders (run : Run u g s T) (hr : r ∈ Ico s T) (miss : ¬ Joins u g s T) :
    ∃ η μ δ κ χ : ℝ, 0 < η ∧ 0 < μ ∧ 0 < δ ∧ 0 < κ ∧ 0 < χ ∧
      ∀ b₀ ∈ Ico s T, ∀ A : ℝ, 1 ≤ A → ∀ l ∈ Ioo (0:ℝ) 1, ∀ ε ∈ Ioo (0:ℝ) 1, ∀ k : ℕ,
      ∃ V B E, Orders u g s b₀ T V B A l ε k ∧
      (∀ {i z}, z ∈ Ioo b₀ T → E i < ‖(u z).val i‖^2 → EarlierOrder u g s b₀ z B A l ε k i) ∧
      ∀ a₀ ∈ Ico r T, ∀ (H : Finset Lattice) (j : ℕ) (M : ℝ),
      ∃ a t b : ℝ, max a₀ b₀ < a ∧ a < t ∧ t < b ∧ b < T ∧
        ∃ F : Finset Lattice, Disjoint F (H ∪ H.image (fun p => -p)) ∧
          CompanyBlock u g r a t b T η μ δ κ χ M E (fun i z => historyCost B A k (u z) i) l F j := by
  obtain ⟨η,μ,δ,κ,χ,ep,mp,dp,kp,xp,next⟩ := missed_companies run hr miss
  refine ⟨η,μ,δ,κ,χ,ep,mp,dp,kp,xp,?_⟩
  intro b₀ hb A ha l hl ε he k
  obtain ⟨V,B,orders,cost⟩ := history_orders run hb ha hl.1 hl.2 he.1 he.2 k
  obtain ⟨E,en,fin,prior⟩ := orders.second_reserve
  exact ⟨V,B,E,orders,prior,fun a₀ ha₀ => next E en fin _ cost l hl (max a₀ b₀)
    ⟨ha₀.1.trans (le_max_left ..),max_lt ha₀.2 hb.2⟩⟩

end
end APulso.CutFlow
