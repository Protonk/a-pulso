import APulso.ContactSilence
import APulso.DecisionCoast

/-! Identify the constructed chain with the observed rows up to each
attained date. Continuation of a scalar record beyond such a date
makes no assertion about attainment of the full flow. -/

namespace APulso.Interference.Cosine
open Toromi Toromi.Sobolev Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Lifetime Toromi.PeriodicStability APulso.Brocot APulso.Slice Set
noncomputable section

variable {u : State} {t a : ℝ}

theorem ComplexCoast.matches_chain {x : ℤ → ℝ → ℂ} {c : ℤ → ℂ} {M : ℝ}
    (law : Chain x 1 1 2 t) (ht : 0 ≤ t) (cap : ∀ j, ∀ s ∈ Icc 0 t, ‖x j s‖ ≤ M)
    (start : ∀ j, x j 0 = c j) (j : ℤ) : x j t = path c j t := by
  have base (i) : ‖c i‖ ≤ M := by rw [← start i]; exact cap i 0 (left_mem_Icc.mpr ht)
  have built := chain base t ht
  let z := fun i s => x i s - path c i s
  have diff : Chain z 1 1 2 t := by
    refine ⟨fun i => (law.cont i).sub (built.cont i),?_⟩
    intro i s hs
    apply ((law.law i s hs).sub (built.law i s hs)).congr_deriv
    simp only [z,path,smul_sub,mul_sub,mul_add]
    ring
  have nn := (norm_nonneg _).trans (base 0)
  have big : 0 ≤ M * Real.exp (2*t) := by positivity
  rw [← sub_eq_zero]
  apply diff.zero_rows ht (M := fun _ => 2 + M + M * Real.exp (2*t)) continuousOn_const
  · intro s hs
    have h := Real.exp_le_one_iff.mpr (show -((1:ℝ)^2*s) ≤ 0 by linarith [hs.1])
    rw [abs_of_nonneg (by positivity)]
    linarith only [h,nn,big]
  · intro i s hs
    exact (norm_sub_le ..).trans ((add_le_add (cap i s hs) (box base i hs)).trans
      (by linarith only [nn,big]))
  · intro i
    simp [z,path,start,initial]

theorem initial_bound (u : State) (j : ℤ) : ‖initial u j‖ ≤ wiener u.val := by
  simpa only [trace_start,PeriodicIVP.flow.initial] using trace_bound u j 0

theorem InWind.trace_path (h : InWind u 0) (live : t ∈ (flowPrefix u).attained) (j : ℤ) :
    trace u j t = ComplexCoast.path (initial u) j t := by
  let W := fun s => wiener (PeriodicIVP.flow.value u s).val
  have wc : ContinuousOn W (Icc 0 t) :=
    (path_masses (Arc.of_coast live).regular
      (fun s _ => (PeriodicIVP.flow.value u s).property.1.1) (fun _ _ _ => rfl)).2.1
  obtain ⟨M,b⟩ := isCompact_Icc.bddAbove_image wc
  exact ComplexCoast.matches_chain (h.law live) live.1 (M := M)
    (fun i s hs => (trace_bound u i s).trans (b ⟨s,hs,rfl⟩)) (trace_start u) j

theorem Contact.order_congr {x y : ℤ → ℝ → ℂ} (same : ∀ j, x j t = y j t) (n : ℕ) :
    order x n t = order y n t := by
  have eq (m : ℕ) (μ : ℝ) (k : ℤ) : layer x m μ k t = layer y m μ k t := by
    induction m generalizing μ k with
    | zero => simp only [layer,Chain.layer,same]
    | succ m ih =>
      simp only [layer] at ih ⊢
      simp only [Chain.layer,ih]
  have tr (m i j : ℕ) : terms x m i j t = terms y m i j t := by
    induction m generalizing i j with
    | zero => simp only [terms,eq]
    | succ m ih => simp only [terms,ih]
  exact tr n 0 0

theorem InWind.order_path (h : InWind u 0) (live : t ∈ (flowPrefix u).attained) (n : ℕ) :
    Contact.order (trace u) n t = Contact.order (ComplexCoast.path (initial u)) n t :=
  Contact.order_congr (h.trace_path live) n

theorem InWind.effect_path (h : InWind u 0) (live : t ∈ (flowPrefix u).attained) :
    effect (PeriodicIVP.flow.value u t) (V (-1)) (PeriodicIVP.flow.value u t).val (V 0) =
      Contact.order (ComplexCoast.path (initial u)) 0 t := by
  rw [← h.order_path live,Contact.zero,(h.later live).left]

/-- Flatness at a single attained time forces silence at every attained
time, including the launch. The two dates need not be ordered. -/
theorem InWind.flat_silence (h : InWind u 0) (seen : a ∈ (flowPrefix u).attained)
    (flat : ∀ n, Contact.order (trace u) n a = 0) (live : t ∈ (flowPrefix u).attained) :
    effect (PeriodicIVP.flow.value u t) (V (-1)) (PeriodicIVP.flow.value u t).val (V 0) = 0 := by
  have silent := ComplexCoast.silence (initial_bound u) seen.1
    (fun n => (h.order_path seen n).symm.trans (flat n))
  have pos : 0 < t+1 := by linarith [live.1]
  have c := Contact.order_cont (ComplexCoast.chain (initial_bound u) (t+1) pos.le) 0
  have all := (silent.mono (show Ioo 0 (t+1) ⊆ Ioi 0 from Ioo_subset_Ioi_self)).of_subset_closure
    c continuousOn_const Ioo_subset_Ico_self (by rw [closure_Ioo pos.ne]; exact Ico_subset_Icc_self)
  rw [h.effect_path live]
  exact all ⟨live.1,lt_add_one t⟩

theorem InWind.launch_silence (h : InWind u 0)
    (flat : ∀ n, Contact.order (trace u) n 0 = 0) (live : t ∈ (flowPrefix u).attained) :
    effect (PeriodicIVP.flow.value u t) (V (-1)) (PeriodicIVP.flow.value u t).val (V 0) = 0 :=
  h.flat_silence (flowPrefix u).zero_mem flat live

end
end APulso.Interference.Cosine
