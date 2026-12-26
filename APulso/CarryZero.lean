import APulso.CarrySymmetry
import APulso.CarrySignal
import APulso.EraseCrossing

/-! Opposite kicked branches reach zero amplitude together strictly
before the unedited merger. Their signed tests are still nonzero there.
Strict comparison with the resting amplitude excludes any return. -/

namespace APulso.Feedback
open Toromi Toromi.SuccessorProcedure Toromi.GlobalControl Nine Set
noncomputable section

/-- A simultaneous crossing of the measured amplitudes with a surviving
signal in the receiving row. -/
structure ZeroCrossing (u v : ℝ → State) (s H τ : ℝ) : Prop where
  zero : amplitude (u τ) = 0 ∧ amplitude (v τ) = 0
  signal : test (u τ) ≠ 0 ∧ test (v τ) ≠ 0
  before : ∀ t ∈ Ico s τ, 0 < amplitude (u t) ∧ amplitude (v t) < 0
  after : ∀ t ∈ Ioc τ H, amplitude (u t) < 0 ∧ 0 < amplitude (v t)

variable {u v : ℝ → State} {s M H ε τ : ℝ}

theorem ZeroCrossing.unique (h : ZeroCrossing u v s H τ) (t : ℝ) (ht : t ∈ Icc s H) :
    (amplitude (u t) = 0 ↔ t = τ) ∧ (amplitude (v t) = 0 ↔ t = τ) := by
  rcases lt_trichotomy t τ with lt|rfl|gt
  · obtain ⟨pos,neg⟩ := h.before t ⟨ht.1,lt⟩
    simp [pos.ne',neg.ne,lt.ne]
  · simp [h.zero]
  obtain ⟨neg,pos⟩ := h.after t ⟨gt,ht.2⟩
  simp [neg.ne,pos.ne',gt.ne']

/-- A positive normalized test precludes any later zero once the
amplitude is nonpositive. Only the comparison restarts at r. The
carrier in the equation still decays from the original kick time s. -/
theorem Evolves.negative_of_nonpos {r t c : ℝ} (hu : Evolves u s H)
    (jump : u s = addKick (Wave.cosine xMode c) (kick ε)) (ne : ε ≠ 0)
    (sig : ∀ x ∈ Ioc s H, 0 < test (u x) / ε)
    (sr : s ≤ r) (rt : r < t) (th : t ≤ H) (start : amplitude (u r) ≤ 0) :
    amplitude (u t) < 0 := by
  let f (x : ℝ) := -(2 * speed ε s x * test (u x))
  have neg (x : ℝ) (hx : x ∈ Ioc s H) : f x < 0 := by
    have eq : 2 * speed ε s x * test (u x) =
        2 * ε^2 * Real.exp (-(x-s)) * (test (u x) / ε) := by
      unfold speed
      field_simp
    unfold f
    rw [eq]
    exact neg_lt_zero.mpr (mul_pos (by positivity) (sig x hx))
  have ca : ContinuousOn (fun x => amplitude (u x)) (Icc s H) :=
    (Complex.continuous_re.comp_continuousOn (row_cont hu 0)).const_mul 2
  have cf : ContinuousOn f (Icc s H) :=
    (ContinuousOn.mul (f := fun x => 2 * speed ε s x) (by unfold speed; fun_prop)
      (test_cont hu)).neg
  refine antitone_strict_comparison (x := fun x => amplitude (u x)) (y := fun _ => 0)
    (g := fun _ => 0) rt (by unfold drift; fun_prop) drift_antitone
    (ca.mono (Icc_subset_Icc sr th)) continuousOn_const
    (cf.mono (Icc_subset_Icc sr th)) continuousOn_const start ?_ ?_ ?_
    (neg t ⟨sr.trans_lt rt,th⟩)
  · intro x hx
    simpa only [sub_eq_add_neg,f] using hu.amplitude_law jump ne x
      ⟨sr.trans hx.1,hx.2.trans_le th⟩
  · intro x _
    simpa [drift] using (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt (s := Ici x)
  exact fun x hx => (neg x ⟨sr.trans_lt hx.1,hx.2.le.trans th⟩).le

/-- The sign of one normalized test suffices for a shared crossing.
Reflection supplies the opposite path, and strict comparison restarts
at the crossing or at any putative earlier nonpositive observation. -/
theorem carry_zero_of_signal (sm : s < M) (mh : M ≤ H) (ne : ε ≠ 0)
    (hu : Evolves u s H) (hv : Evolves v s H)
    (ju : u s = addKick (ux (branch M) s) (kick ε))
    (jv : v s = addKick (ux (-branch M) s) (kick ε))
    (sig : ∀ t ∈ Ioc s H, 0 < test (u t) / ε) :
    ∃ τ ∈ Ioo s M, ZeroCrossing u v s H τ := by
  have init : Vertical ((u s).val - (kick ε).val) := by
    rw [ju]
    change Vertical ((ux (branch M) s).val + (kick ε).val - (kick ε).val)
    rw [add_sub_cancel_right]
    exact x_vertical _ _
  have opp : v s = Vertical.mirror (u s) (kick ε) := by
    rw [ju,jv]
    apply Subtype.ext
    change (ux (-branch M) s).val + (kick ε).val =
      (kick ε).val - ((ux (branch M) s).val + (kick ε).val - (kick ε).val)
    rw [ux,ux,Pi.neg_apply,Wave.cosine_scaled _ (-(branch M s)),neg_smul,
      Wave.cosine_scaled _ (branch M s),add_sub_cancel_right]
    abel
  have eq := hu.mirror_eq hv init opp
  have rev (x : ℝ) (hx : x ∈ Icc s H) : amplitude (v x) = -amplitude (u x) := by
    rw [eq hx]
    exact mirror_amplitude _ _
  have start : 0 < amplitude (u s) := by
    have e : amplitude (u s) = branch M s := by
      rw [ju]
      simpa only [amplitude,row,addKick,Pi.add_apply,PiLp.add_apply,kick_flat,add_zero]
        using amplitude_ux (branch M) s
    rw [e]
    exact pow_pos (lt_max_of_lt_right (sub_pos.mpr sm)) 2
  have finish : amplitude (u M) < 0 := by
    simpa [branch] using hu.below_branch ju ne sig M ⟨sm,mh⟩
  have ca : ContinuousOn (fun x => amplitude (u x)) (Icc s H) :=
    (Complex.continuous_re.comp_continuousOn (row_cont hu 0)).const_mul 2
  obtain ⟨τ,hτ,zero⟩ := intermediate_value_Ioo' sm.le
    (ca.mono (Icc_subset_Icc_right mh)) (show (0:ℝ) ∈ Ioo _ _ from ⟨finish,start⟩)
  change amplitude (u τ) = 0 at zero
  have τh := hτ.2.le.trans mh
  have clock : τ ∈ Icc s H := ⟨hτ.1.le,τh⟩
  have seen := (div_ne_zero_iff.mp (sig τ ⟨hτ.1,τh⟩).ne').1
  refine ⟨τ,hτ,⟨zero,by rw [rev τ clock,zero,neg_zero]⟩,
    ⟨seen,by simpa only [eq clock,carrier,mirror_test,neg_ne_zero] using seen⟩,?_,?_⟩
  · intro t ht
    have pos : 0 < amplitude (u t) := by
      by_contra! h
      exact (hu.negative_of_nonpos ju ne sig ht.1 ht.2 τh h).ne zero
    rw [rev t ⟨ht.1,ht.2.le.trans τh⟩]
    exact ⟨pos,neg_lt_zero.mpr pos⟩
  intro t ht
  have neg := hu.negative_of_nonpos ju ne sig hτ.1.le ht.1 ht.2 zero.le
  rw [rev t ⟨hτ.1.le.trans ht.1.le,ht.2⟩]
  exact ⟨neg,neg_pos.mpr neg⟩

/-- For either sign of a sufficiently small kick, the two amplitudes
cross zero together exactly once, strictly before the original merger. -/
theorem carry_zero (sm : s < M) (mh : M ≤ H) (ne : ε ≠ 0)
    (small : |2*ε| * (H-s) < Real.exp (2*(s-H))/2)
    (hu : Evolves u s H) (hv : Evolves v s H)
    (ju : u s = addKick (ux (branch M) s) (kick ε))
    (jv : v s = addKick (ux (-branch M) s) (kick ε)) :
    ∃ τ ∈ Ioo s M, ZeroCrossing u v s H τ :=
  carry_zero_of_signal sm mh ne hu hv ju jv fun t ht =>
    (carry_sign sm (sm.trans_le mh) ne small u v hu hv ju jv t ht).1

end
end APulso.Feedback
