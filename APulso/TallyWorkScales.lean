import APulso.TallyEnvelope

/-! Four durations serve different purposes. At h we observe the loss,
at 1/P² we control work below the cutoff, at 1/P we buy the allowance,
and at D we pay the cost of using it. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open TerminalRows TerminalJoin Real Set Filter
open scoped Topology
noncomputable section

/-- The equalities and the final inequality in this choice are the two
price tests. The ceiling constant C is independent of all four scales. -/
structure WorkScales (u : ℝ → State) (r T C h P Q U V D : ℝ) : Prop where
  time : 0 < h
  frequency : 1 ≤ P
  lengths : h * P^2 ≤ 1
  scale : √h ≤ Q
  bound : Q ≤ 1
  band : 1 ≤ P*U
  narrow : P*U ≤ Q/√h
  reserve : 1 ≤ V*√P
  upper : V ≤ 1
  lookback : 0 < D
  balance : h * P * (P*U) * √(P*U) = Q
  opening : D * P^2 * √V = 1
  short : ClockFloor u r T h (C * (Q/√h))
  cutoff : ClockFloor u r T (1/P^2) (C * (P*U))
  history : ClockFloor u r T (1/P) (C * (V*√P))
  earlier : ClockFloor u r T D (C * (Q/√V/√D))

variable {u g : ℝ → State} {s r T C n p : ℝ} {f : ℝ → ℝ}

private theorem scaled_exp (a b : ℝ) :
    exp (-a) / √(exp (-b)) = exp (b/2-a) := by
  rw [root_exp,← exp_sub]
  congr 1
  ring

theorem work_scales_of_logs
    (co : 1 ≤ C)
    (hpos : ∀ n, 2 ≤ n → 0 ≤ f n)
    (hhalf : ∀ n, 2 ≤ n → f n ≤ n/2)
    (slope : MonotoneOn (fun n => n/2 - f n) (Ici 2))
    (cap : ∀ m ≥ 2, ClockFloor u r T (exp (-m)) (C * exp (m/2-f m)))
    (hp : 2 ≤ p) (pn : 2*p ≤ n)
    (price : n - f n = 5*p/2 - 3*f (2*p)/2)
    (bill : f n ≤ f (2*p-f p/2) + f p/2) :
    WorkScales u r T C (exp (-n)) (exp p) (exp (-f n)) (exp (-f (2*p)))
      (exp (-f p)) (exp (-(2*p-f p/2))) := by
  let d := 2*p-f p/2
  have lo : 2 ≤ 2*p := by linarith
  have hn := lo.trans pn
  have hd : 2 ≤ d := by unfold d; linarith only [hp,hhalf p hp]
  have cut : exp p * exp (-f (2*p)) = exp (2*p/2-f (2*p)) := by
    rw [← exp_add]; congr 1; ring
  have inv : 1/(exp p)^2 = exp (-(2*p)) := by
    rw [one_div,exp_neg, two_mul,exp_add,sq]
  have middle : exp (-f p) * √(exp p) = exp (p/2-f p) := by
    rw [show exp p = exp (-(-p)) by rw [neg_neg], root_exp,← exp_add]
    congr 1
    ring
  refine ⟨exp_pos _,one_le_exp_iff.mpr (by linarith),?_,?_,?_,?_,?_,?_,?_,exp_pos _,
    ?_,?_,?_,?_,?_,?_⟩
  · rw [sq,← exp_add,← exp_add,exp_le_one_iff]; linarith only [pn]
  · rw [root_exp,exp_le_exp]; linarith only [hhalf n hn]
  · exact exp_le_one_iff.mpr (neg_nonpos.mpr (hpos n hn))
  · rw [cut,one_le_exp_iff]; exact sub_nonneg.mpr (hhalf _ lo)
  · rw [cut,scaled_exp,exp_le_exp]
    exact slope lo hn pn
  · rw [middle,one_le_exp_iff]; exact sub_nonneg.mpr (hhalf _ hp)
  · exact exp_le_one_iff.mpr (neg_nonpos.mpr (hpos _ hp))
  · simp only [Real.sqrt_eq_rpow,← exp_add,← exp_mul]
    congr 1
    linarith only [price]
  · rw [root_exp,sq,← exp_add,← exp_add,← exp_add,
      show -(2*p-f p/2)+(p+p)+ -f p/2 = 0 by ring, exp_zero]
  · rw [scaled_exp]
    exact cap _ hn
  · rw [inv,cut]
    exact cap _ lo
  · rw [one_div,← exp_neg,middle]
    exact cap _ hp
  · intro x y rx xy yt
    apply (cap _ hd x y rx xy yt).trans
    apply mul_le_mul_of_nonneg_right _ (le_max_of_le_right (sqrt_nonneg _))
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans co)
    rw [root_exp,root_exp,← exp_sub,← exp_sub,exp_le_exp]
    unfold d
    linarith only [bill]

theorem ScoreBound.exp_cap {M : ℝ} (h : ScoreBound u r T M) (m : ℝ) (hm : 2 ≤ m) :
    ClockFloor u r T (exp (-m)) (M * exp (m/2-logScore u r T M m)) := by
  rw [logScore,sub_sub_cancel,exp_log (zero_lt_one.trans_le (h.base hm))]
  exact h.cap hm

end
end APulso.CutFlow
