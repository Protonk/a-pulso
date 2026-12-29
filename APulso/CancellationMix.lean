import APulso.CancellationCoast
import APulso.CancellationRows

/-! Perturb the vertical rows while keeping the same horizontal shear.
The new rows and their right derivatives belong to a single unforced arc. -/

namespace APulso.Agreement.OnCoast
open Set Filter
open scoped Topology
noncomputable section

variable {a b : ℕ → ℝ → ℝ} {J K : ℕ} {H t : ℝ}

theorem bound (ha : OnCoast a J H) :
    ∃ M : ℝ, ∀ j, ∀ t ∈ Icc 0 H, |a j t| ≤ M := by
  obtain ⟨u,_,hu,_,line⟩ := ha.arc
  obtain ⟨M,cap⟩ := row_bound hu 1
  refine ⟨M,fun j t ht => ?_⟩
  have le := cap j t ht
  rw [line _ t ht] at le
  simpa [signedRows] using le

/-- A finite perturbation through level K leaves the initial cutoff
at J available whenever K ≤ J. -/
theorem add_scaled (ha : OnCoast a J H) (hb : OnCoast b K H) (hle : K ≤ J)
    (c : ℝ) (hH : 0 ≤ H) : OnCoast (fun j t => a j t + c * b j t) J H := by
  let w (j : ℕ) (t : ℝ) := a j t + c * b j t
  have law : Rows w OddPair.step 0 0 H := by
    constructor
    · intro t ht
      apply ((ha.law.head t ht).add ((hb.law.head t ht).const_mul c)).congr_deriv
      simp only [w,Pi.zero_apply]
      ring
    · intro j t ht
      apply ((ha.law.tail j t ht).add ((hb.law.tail j t ht).const_mul c)).congr_deriv
      simp only [w,Pi.zero_apply]
      ring
  have cont (j) : ContinuousOn (w j) (Icc 0 H) := (ha.cont j).add ((hb.cont j).const_mul c)
  have high (j) (hj : J < j) : w j 0 = 0 := by
    simp [w,ha.high j hj,hb.high j (hle.trans_lt hj)]
  obtain ⟨A,ca⟩ := ha.bound
  obtain ⟨B,cb⟩ := hb.bound
  have cap (j) (t) (ht : t ∈ Icc 0 H) : |w j t| ≤ A + |c| * B := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (ca j t ht) (mul_le_mul_of_nonneg_left (cb j t ht) (abs_nonneg _))
  have hs : Rows w (shear (1/4)) 0 0 H := step_eq_shear ▸ law
  obtain ⟨u,hi,hu,vert,line⟩ := hs.realize hH cont ⟨_,cap⟩ high
  rw [← step_eq_shear] at vert
  exact ⟨law,cont,high,u,hi,hu,vert,line⟩

/-- Each right derivative at a positive row has the same linear dependence
on the perturbation, including at the initial point. -/
theorem add_scaled_jet (ha : OnCoast a J H) (hb : OnCoast b K H)
    (c : ℝ) (n k : ℕ) (ht : t ∈ Ico 0 H) :
    jet k (reversed (fun j t => a j t + c * b j t) (n+1)) t =
      jet k (reversed a (n+1)) t + c * jet k (reversed b (n+1)) t := by
  induction k generalizing t with
  | zero =>
    simp only [jet_zero,reversed]
    ring
  | succ k ih =>
    have law := (ha.law.predict_jet n k ht).add ((hb.law.predict_jet n k ht).const_mul c)
    rw [jet_succ,rightRate]
    apply HasDerivWithinAt.derivWithin _ (uniqueDiffWithinAt_Ici _)
    apply law.congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)]
      with x hx hxH using ih ⟨ht.1.trans hx,hxH⟩

end
end APulso.Agreement.OnCoast
