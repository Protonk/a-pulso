import APulso.CutTransfer
import APulso.WorkTotals

/-! At one date, resolve the work crossing a finite cut by its
transported endpoints. Use d = 1 for receipt and d = −1 for giving.
In the latter case reverse the entire ordered table. The attribution to
an outsider uses the specific ordered terms in `edge`. Preserving the
sum over the two input orders alone would not justify it. -/

namespace APulso.CutFlow
open Toromi.Sobolev Toromi.SuccessorProcedure Finset Filter
noncomputable section

variable (v : State) (F : Finset Lattice) (d : ℝ)

def signedCut := d * ∑ i ∈ F, LineWork.work v i

def exteriorWork (p : Lattice) :=
  if p ∈ F then (0 : ℝ) else d * ∑ i ∈ F, edge v p i

theorem exterior_sum : HasSum (exteriorWork v F d) (signedCut v F d) := by
  have total := (cross v F).mul_left (-d)
  rw [out,neg_mul_neg] at total
  refine total.congr_fun ?_
  intro p
  by_cases hp : p ∈ F
  · simp [exteriorWork,hp]
  simp only [exteriorWork,if_neg hp,reverse v p,sum_neg_distrib,mul_neg,neg_mul]

/-- The portion of positive work towards F covered by p's net loss. -/
def lossShare (p : Lattice) :=
  min (max (exteriorWork v F d p) 0) (max (-(d * LineWork.work v p)) 0)

/-- The excess over the net loss requires a simultaneous receipt. -/
def relayShare (p : Lattice) :=
  max (exteriorWork v F d p - max (-(d * LineWork.work v p)) 0) 0

theorem share_split (p : Lattice) :
    lossShare v F d p + relayShare v F d p = max (exteriorWork v F d p) 0 := by
  simp only [lossShare,relayShare,max_def,min_def]
  split_ifs <;> linarith

private theorem sum_off {f : Lattice → ℝ} {a : ℝ} (h : HasSum f a) (T : Finset Lattice) :
    HasSum (fun p => if p ∈ T then 0 else f p) (a - ∑ p ∈ T, f p) := by
  have inside : HasSum (fun p => if p ∈ T then f p else 0) (∑ p ∈ T, f p) := by
    simpa only [sum_ite_eq] using hasSum_sum (s := T) (fun p _ => hasSum_ite_eq p (f p))
  exact (h.sub inside).congr_fun fun p => by by_cases hp : p ∈ T <;> simp [hp]

/-- Exclude any named rows before extracting a finite witness. Opposing
work across the cut can only raise the positive total required. -/
theorem exterior_after (H : Finset Lattice) {q : ℝ}
    (small : (∑ p ∈ H, |exteriorWork v F d p|) < q) :
    ∃ W : Finset Lattice, Disjoint W (F ∪ H) ∧
      signedCut v F d - q < (∑ p ∈ W, lossShare v F d p) + ∑ p ∈ W, relayShare v F d p := by
  have total := sum_off (exterior_sum v F d) H
  have named := (sum_le_sum (s := H) fun p _ => le_abs_self (exteriorWork v F d p)).trans_lt small
  obtain ⟨W,hi⟩ := (total.eventually_const_lt (sub_lt_sub_left named (signedCut v F d))).exists
  refine ⟨W.filter (fun p => p ∉ F ∪ H), Finset.disjoint_left.mpr fun p hp =>
    (mem_filter.mp hp).2, ?_⟩
  rw [← sum_add_distrib, sum_filter]
  refine hi.trans_le (sum_le_sum fun p _ => ?_)
  by_cases ph : p ∈ H
  · simp [ph]
  by_cases pf : p ∈ F
  · simp [pf,exteriorWork]
  simp only [if_neg ph,if_pos (show p ∉ F ∪ H by simp [pf,ph]), share_split]
  exact le_max_left ..

theorem loss_or_relay (H : Finset Lattice) {q : ℝ}
    (small : (∑ p ∈ H, |exteriorWork v F d p|) < q) :
    ∃ W : Finset Lattice, Disjoint W (F ∪ H) ∧
      ((signedCut v F d - q)/2 < ∑ p ∈ W, lossShare v F d p ∨
       (signedCut v F d - q)/2 < ∑ p ∈ W, relayShare v F d p) := by
  obtain ⟨W,off,paid⟩ := exterior_after v F d H small
  refine ⟨W,off,?_⟩
  by_contra! none
  linarith only [none.1,none.2,paid]

theorem opposite_zero (p : Lattice) : edge v (-p) p = 0 := by
  have pair : freq (p - -p) = -(freq (-p) + freq (-p)) := by
    ext i
    fin_cases i <;> simp [freq]
  have hz := v.property.1.2.2 (p - -p)
  rw [pair, inner_neg_left, inner_add_left, neg_eq_zero, ← two_mul, mul_eq_zero] at hz
  rw [edge_eq,Brocot.orderedWork_eq,Toromi.Sobolev.work,hz.resolve_left two_ne_zero]
  simp

/-- A positive relay share requires at least that much net work from
the other outsiders, in the same orientation and at the same date.
At least one contribution comes from a different reflection class. -/
theorem relay_requires (p : Lattice) (pos : 0 < relayShare v F d p) :
    p ∉ F ∧ relayShare v F d p ≤ (∑' q, if q ∈ F then (0 : ℝ) else d * edge v q p) ∧
    ∃ q ∉ F, q ≠ p ∧ q ≠ -p ∧ 0 < d * edge v q p := by
  have raw := (lt_max_iff.mp pos).resolve_right (lt_irrefl _)
  have ep := (le_max_right ..).trans_lt (sub_pos.mp raw)
  have off : p ∉ F := by intro hp; simp [exteriorWork,hp] at ep
  have paid := (sum_off ((received v p).mul_left d) F).tsum_eq
  have rev : (∑ i ∈ F, d * edge v i p) = -exteriorWork v F d p := by
    simp only [exteriorWork,if_neg off,reverse v p,sum_neg_distrib, mul_neg, neg_neg, mul_sum]
  have bound : relayShare v F d p ≤ (∑' q, if q ∈ F then (0 : ℝ) else d * edge v q p) := by
    rw [paid,rev,relayShare,max_eq_left raw.le]
    linarith only [le_max_left (-(d * LineWork.work v p)) (0 : ℝ)]
  refine ⟨off,bound,?_⟩
  by_contra! none
  refine (pos.trans_le bound).not_ge (tsum_nonpos fun q => ?_)
  split
  · exact le_rfl
  rename_i qf
  by_cases eq : q = p
  · rw [eq,show edge v p p = 0 by linarith only [reverse v p p],mul_zero]
  by_cases opp : q = -p
  · rw [opp,opposite_zero,mul_zero]
  exact none q qf eq opp

open Brocot

private theorem overlap_nonneg (p : Lattice) :
    0 ≤ min (incomingWork v p) (outgoingWork v p) :=
  le_min (tsum_nonneg fun _ => le_max_right ..) (tsum_nonneg fun _ => le_max_right ..)

/-- The ordered edge and line work use twice the units of Brocot's table.
Reversing the orientation interchanges input and output. -/
theorem relayShare_le (p : Lattice) :
    relayShare v F d p ≤ 2 * |d| * min (incomingWork v p) (outgoingWork v p) := by
  have nonneg := mul_nonneg (by positivity : 0 ≤ 2 * |d|) (overlap_nonneg v p)
  refine max_le ?_ nonneg
  by_cases h : p ∈ F
  · rw [exteriorWork,if_pos h]
    exact (sub_nonpos.mpr (le_max_right ..)).trans nonneg
  have I : Summable (fun i => max (orderedWork v p i) 0) :=
    Summable.of_nonneg_of_le (fun _ => le_max_right ..)
      (fun i => max_le (le_abs_self _) (abs_nonneg _)) (orderedWork_sum v p).summable.abs
  have O := (outgoing_summable v).prod_factor p
  have send : (∑ i ∈ F, edge v p i) ≤ 2 * outgoingWork v p := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (O.sum_le_tsum F fun _ _ => le_max_right ..)
      zero_le_two)
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [reverse v p i, edge_eq, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) zero_le_two
  have recv : -(∑ i ∈ F, edge v p i) ≤ 2 * incomingWork v p := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (I.sum_le_tsum F fun _ _ => le_max_right ..)
      zero_le_two)
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [reverse v p i,neg_neg,edge_eq]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) zero_le_two
  rw [exteriorWork,if_neg h,work_eq,mul_min_of_nonneg _ _ (by positivity)]
  have loss := le_max_left (-(d * (2 * rowWork v p))) (0 : ℝ)
  have ln := le_max_right (-(d * (2 * rowWork v p))) (0 : ℝ)
  have bal := congrArg (fun x => d*x) (work_difference v p)
  rcases le_total 0 d with dp|dn
  · rw [abs_of_nonneg dp]
    have o := mul_le_mul_of_nonneg_left send dp
    apply le_min <;> linarith only [loss,ln,bal,o]
  · rw [abs_of_nonpos dn]
    have i := mul_le_mul_of_nonneg_left recv (neg_nonneg.mpr dn)
    apply le_min <;> linarith only [loss,ln,bal,i]

theorem relay_total (W : Finset Lattice) :
    ∑ p ∈ W, relayShare v F d p ≤ 2 * |d| * (grossWork v - drawdown v) := by
  have paid := overlap_sum v
  refine le_trans (sum_le_sum fun p _ => relayShare_le v F d p) ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((paid.summable.sum_le_tsum W fun p _ =>
    overlap_nonneg v p).trans_eq paid.tsum_eq) (by positivity)

/-- Charge the entire simultaneous overlap once, leaving a lower bound
on the part covered by the outsiders' own net losses. -/
theorem loss_after (H : Finset Lattice) {q : ℝ}
    (small : (∑ p ∈ H, |exteriorWork v F d p|) < q) :
    ∃ W : Finset Lattice, Disjoint W (F ∪ H) ∧
      signedCut v F d - q - 2 * |d| * (grossWork v - drawdown v) <
        ∑ p ∈ W, lossShare v F d p := by
  obtain ⟨W,off,paid⟩ := exterior_after v F d H small
  exact ⟨W,off,sub_lt_iff_lt_add.mpr
    (paid.trans_le (add_le_add le_rfl (relay_total v F d W)))⟩

end
end APulso.CutFlow
