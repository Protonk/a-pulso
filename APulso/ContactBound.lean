import APulso.DecisionCoast
import APulso.CurrentBound

/-! On a short interval the stock at launch bounds every row and
hence every fixed derivative of the effect, independently of support. -/

namespace APulso.Interference.Cosine
open Toromi Toromi.Sobolev Toromi.GlobalControl Toromi.SuccessorProcedure Toromi.PeriodicStability
open Toromi.Lifetime APulso.Slice Set
noncomputable section

variable {u : State} {T M : ℝ}

theorem Stock.single {c : ℤ → ℂ} (h : Stock c M) (j : ℤ) : ‖c j‖ ≤ M := by
  have one : 1 ≤ weight j := by
    unfold weight
    exact one_le_pow₀ (Real.one_le_sqrt.mpr (by linarith [sq_nonneg (j:ℝ)]))
  exact (le_mul_of_one_le_left (norm_nonneg _) one).trans (by simpa using h {j})

theorem InWind.short_bound (h : InWind u 0) (live : T ∈ (flowPrefix u).attained)
    (short : T ≤ 1/4) (cap : Stock (initial u) M) :
    ∀ j, ∀ t ∈ Icc 0 T, ‖trace u j t‖ ≤ 2*M := by
  let W := fun s => wiener (PeriodicIVP.flow.value u s).val
  have wc : ContinuousOn W (Icc 0 T) :=
    (path_masses (Arc.of_coast live).regular
      (fun t _ => (PeriodicIVP.flow.value u t).property.1.1) (fun _ _ _ => rfl)).2.1
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image wc
  let R := {r | ∃ j, ∃ t ∈ Icc 0 T, ‖trace u j t‖ = r}
  let B := sSup R
  have bounded : BddAbove R := by
    refine ⟨C,?_⟩
    rintro _ ⟨j,t,ht,rfl⟩
    exact (trace_bound u j t).trans (hC ⟨t,ht,rfl⟩)
  have all (j) (t) (ht : t ∈ Icc 0 T) : ‖trace u j t‖ ≤ B :=
    le_csSup bounded ⟨j,t,ht,rfl⟩
  have ht0 := left_mem_Icc.mpr live.1
  have nn := (norm_nonneg _).trans (all 0 0 ht0)
  have half : B ≤ B/2 + M := by
    refine csSup_le ⟨_,0,0,ht0,rfl⟩ ?_
    rintro _ ⟨j,t,ht,rfl⟩
    let d := fun s => factor 1 1 2 s * (trace u (j-1) s + trace u (j+1) s)
    have rate : 0 ≤ 1 + (j:ℝ)^2 := by positivity
    have e := Current.damped (d := d) (M := 2*B) rate ht.1
      (((h.law live).cont j).mono (Icc_subset_Icc_right ht.2))
      (fun s hs => by
        apply ((h.law live).law j s ⟨hs.1,hs.2.trans_le ht.2⟩).congr_deriv
        simp [d,Complex.real_smul])
      (fun s hs => by
        have m : s ∈ Icc 0 T := ⟨hs.1,hs.2.le.trans ht.2⟩
        have slow : ‖factor 1 1 2 s‖ ≤ 1 := by
          norm_num [factor,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
            Complex.norm_exp]
          exact hs.1
        dsimp only [d]
        rw [norm_mul,two_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) slow).trans
          ((norm_add_le _ _).trans (add_le_add (all _ _ m) (all _ _ m))))
    have base : ‖damp (1+(j:ℝ)^2) t * trace u j 0‖ ≤ M := by
      rw [norm_mul,trace_start]
      exact (mul_le_of_le_one_left (norm_nonneg _) (damp_norm rate ht.1)).trans (cap.single j)
    exact (norm_le_norm_sub_add _ _).trans (add_le_add (e.trans (by nlinarith [ht.2])) base)
  exact fun j t ht => (all j t ht).trans (by linarith)

namespace Contact
variable {z : ℤ → ℝ → ℂ} {t : ℝ}

/-- Each fixed order is bounded on a box of rows at nonnegative times. -/
theorem bound (M : ℝ) (n : ℕ) :
    ∃ B : ℝ, ∀ z : ℤ → ℝ → ℂ, ∀ t, 0 ≤ t → (∀ j, ‖z j t‖ ≤ M) → |order z n t| ≤ B := by
  have l (m : ℕ) (μ : ℝ) (hμ : μ ≤ 0) (j : ℤ) :
      ∃ B : ℝ, ∀ z : ℤ → ℝ → ℂ, ∀ t, 0 ≤ t → (∀ k, ‖z k t‖ ≤ M) → ‖layer z m μ j t‖ ≤ B := by
    induction m generalizing μ j with
    | zero =>
      refine ⟨M,fun z t ht c => ?_⟩
      rw [layer,Chain.layer,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg hμ ht))).trans (c _)
    | succ m ih =>
      obtain ⟨a,A⟩ := ih μ hμ j
      obtain ⟨b,B⟩ := ih (μ-1^2) (by linarith) (j-1)
      obtain ⟨d,D⟩ := ih (μ-1^2) (by linarith) (j+1)
      refine ⟨‖((μ-(1^2+((j:ℝ)*1)^2):ℝ):ℂ)‖ * a + ‖factor 1 1 2 0‖ * (b+d),fun z t ht c => ?_⟩
      rw [layer,Chain.layer]
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (A z t ht c) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
          (add_le_add (B z t ht c) (D z t ht c))) (norm_nonneg _))
  have w (m i j : ℕ) :
      ∃ B : ℝ, ∀ z : ℤ → ℝ → ℂ, ∀ t, 0 ≤ t → (∀ k, ‖z k t‖ ≤ M) → |terms z m i j t| ≤ B := by
    induction m generalizing i j with
    | zero =>
      obtain ⟨a,A⟩ := l i (-1) (by norm_num) 0
      obtain ⟨b,B⟩ := l j 0 le_rfl (-1)
      refine ⟨a*b,fun z t ht c => ?_⟩
      rw [terms]
      apply (Complex.abs_re_le_norm _).trans
      rw [norm_mul,norm_star,norm_mul,norm_neg,Complex.norm_I,one_mul]
      exact mul_le_mul (A z t ht c) (B z t ht c) (norm_nonneg _)
        ((norm_nonneg _).trans (A z t ht c))
    | succ m ih =>
      obtain ⟨a,A⟩ := ih (i+1) j
      obtain ⟨b,B⟩ := ih i (j+1)
      exact ⟨a+b,fun z t ht c => (abs_add_le _ _).trans (add_le_add (A z t ht c) (B z t ht c))⟩
  exact w n 0 0

end Contact
end
end APulso.Interference.Cosine
