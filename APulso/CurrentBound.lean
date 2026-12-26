import APulso.RapidStrip

/-! Rowwise estimates for a shear with summable Fourier coefficients. -/

namespace APulso.Slice.Current
open Set Filter
noncomputable section

variable {z : ℤ → ℝ → ℂ} {f : ℤ → ℂ} {a t H M : ℝ}

def mass (f : ℤ → ℂ) := ∑' j, ‖f j‖
theorem mass_nn (f : ℤ → ℂ) : 0 ≤ mass f := tsum_nonneg fun _ => norm_nonneg _

theorem scale_mass (r : ℂ) (f : ℤ → ℂ) : mass (fun j => r * f j) = ‖r‖ * mass f := by
  simp only [mass,norm_mul,tsum_mul_left]

theorem one_le_mass (hf : Rapid f) (j : ℤ) : ‖f j‖ ≤ mass f :=
  hf.mass.le_tsum _ (fun _ _ => norm_nonneg _)

/-- Heat damping gives a bound independent of the frequency. -/
theorem damped {v d : ℝ → ℂ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (c : ContinuousOn v (Icc 0 t))
    (law : ∀ s ∈ Ico 0 t, HasDerivWithinAt v (-(a:ℂ) * v s + d s) (Ici s) s)
    (cap : ∀ s ∈ Ico 0 t, ‖d s‖ ≤ M) :
    ‖v t - damp a t * v 0‖ ≤ M * t := by
  let w (s : ℝ) := damp a (t-s)
  have d' (s : ℝ) : HasDerivAt w ((a:ℂ) * w s) s := by
    apply ((damp_deriv a (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)).congr_deriv
    simp [w]
  have e := increment_bound ht (f := fun s => w s * v s) (d := fun s => w s * d s)
    (M := M) ((show Continuous w by unfold w damp; fun_prop).continuousOn.mul c)
    (fun s hs => ((d' s).hasDerivWithinAt.mul (law s hs)).congr_deriv (by ring))
    (fun s hs => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (damp_norm ha (sub_nonneg.mpr hs.2.le))).trans
        (cap _ hs))
  simpa [w] using e

def mix (f g : ℤ → ℂ) (j : ℤ) (t : ℝ) :=
  ∑' p : ℤ, f p * (damp ((p:ℝ)^2) t * g (j-p))

theorem mix_bound {g : ℤ → ℂ} (hf : Rapid f) (ht : 0 ≤ t)
    (cap : ∀ j, ‖g j‖ ≤ M) (j : ℤ) :
    Summable (fun p : ℤ => f p * (damp ((p:ℝ)^2) t * g (j-p))) ∧
    ‖mix f g j t‖ ≤ mass f * M := by
  have s := hf.mass.mul_right M
  have e (p : ℤ) : ‖f p * (damp ((p:ℝ)^2) t * g (j-p))‖ ≤ ‖f p‖ * M := by
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _)
      (damp_norm (sq_nonneg _) ht)).trans (cap _)) (norm_nonneg _)
  have sm := Summable.of_norm_bounded s e
  exact ⟨sm,(norm_tsum_le_tsum_norm sm.norm).trans
    ((sm.norm.tsum_le_tsum e s).trans_eq (tsum_mul_right))⟩

theorem heat_error (hz : Current z f a) (ha : 0 ≤ a) (ht : t ∈ Icc 0 H)
    (cap : ∀ j, ∀ s ∈ Icc 0 H, ‖z j s‖ ≤ M) (j : ℤ) :
    ‖z j t - damp (a+(j:ℝ)^2) t * z j 0‖ ≤ mass f * M * t := by
  apply damped (d := fun s => mix f (fun i => z i s) j s)
    (by positivity) ht.1 ((hz.cont j).mono Icc_subset_Ici_self)
  · intro s hs
    simpa only [Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_intCast,mix]
      using hz.law j s hs.1
  intro s hs
  exact (mix_bound hz.rapid hs.1 (fun i => cap i s ⟨hs.1,hs.2.le.trans ht.2⟩) j).2

/-- A small integral of the wind is enough to close the bound using
only the initial vertical data. -/
theorem cap_small {B : ℝ} (hz : Current z f a) (ha : 0 ≤ a)
    (small : mass f * H ≤ 1/2) (init : ∀ j, ‖z j 0‖ ≤ B)
    (j : ℤ) (ht : t ∈ Icc 0 H) : ‖z j t‖ ≤ 2*B := by
  have bn := (norm_nonneg _).trans (init 0)
  obtain ⟨C,cn,cap⟩ := hz.cap H (ht.1.trans ht.2)
  have improve (n : ℕ) : ∀ i, ∀ s ∈ Icc 0 H, ‖z i s‖ ≤ 2*B+C*(1/2)^n := by
    induction n with
    | zero =>
      intro i s hs
      rw [pow_zero,mul_one]
      exact (cap i s hs).trans (by linarith)
    | succ n ih =>
      intro i s hs
      have e := hz.heat_error ha hs ih i
      have b : ‖damp (a+(i:ℝ)^2) s * z i 0‖ ≤ B := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (damp_norm (by positivity) hs.1)).trans (init _)
      apply (norm_le_norm_sub_add _ _).trans (add_le_add e b |>.trans ?_)
      rw [pow_succ]
      have low := (mul_le_mul_of_nonneg_left hs.2 (mass_nn f)).trans small
      nlinarith only [mul_le_mul_of_nonneg_left low
        (show 0 ≤ 2*B+C*(1/2)^n by positivity)]
  have l := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simpa using ge_of_tendsto' ((l.const_mul C).const_add (2*B)) (fun n => improve n j t ht)

private theorem empty (hz : Current z f a) (ha : 0 ≤ a) (small : mass f * H ≤ 1/2)
    (init : ∀ j, z j 0 = 0) (j : ℤ) (ht : t ∈ Icc 0 H) : z j t = 0 :=
  norm_le_zero_iff.mp (by simpa using hz.cap_small (B := 0) ha small (by simp [init]) j ht)


private theorem shift (hz : Current z f a) {s : ℝ} (hs : 0 ≤ s) :
    Current (fun j t => z j (s+t)) (fun p => f p * damp ((p:ℝ)^2) s) a := by
  have small (p : ℤ) : ‖f p * damp ((p:ℝ)^2) s‖ ≤ ‖f p‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (damp_norm (sq_nonneg _) hs)
  refine ⟨fun n => Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun p => mul_le_mul_of_nonneg_right (small p) (by positivity)) (hz.rapid n),
    fun j => (hz.cont j).comp (by fun_prop) (fun _ h => add_nonneg hs h),?_,?_⟩
  · intro H p
    obtain ⟨C,nn,c⟩ := hz.cap (s+H) (add_nonneg hs p)
    exact ⟨C,nn,fun j t ht => c j _ ⟨add_nonneg hs ht.1,add_le_add_right ht.2 _⟩⟩
  intro j t ht
  have e := (hz.law j (s+t) (add_nonneg hs ht)).scomp t
    ((hasDerivAt_id' t).const_add s).hasDerivWithinAt
    (s := Ici t) (fun x h => show s+t ≤ s+x from add_le_add_right (show t ≤ x from h) _)
  apply e.congr_deriv
  simp only [one_smul]
  congr 1
  apply tsum_congr
  intro p
  rw [show damp ((p:ℝ)^2) (s+t) = damp ((p:ℝ)^2) s * damp ((p:ℝ)^2) t by
    unfold damp; rw [mul_add, Real.exp_add, Complex.ofReal_mul]]
  ring

theorem silent (hz : Current z f a) (ha : 0 ≤ a)
    (init : ∀ j, z j 0 = 0) (j : ℤ) (ht : 0 ≤ t) : z j t = 0 := by
  have nn := mass_nn f
  let h := 1 / (2*(mass f+1))
  have hp : 0 < h := by unfold h; positivity
  have small : mass f * h ≤ 1/2 := by unfold h; field_simp; linarith
  have vanish (n : ℕ) : ∀ i, ∀ s ∈ Icc 0 (n*h), z i s = 0 := by
    induction n with
    | zero =>
      intro i s hs
      simp only [Nat.cast_zero,zero_mul,Icc_self,mem_singleton_iff] at hs
      rw [hs,init]
    | succ n ih =>
      intro i s hs
      let b := n*h
      have bn : 0 ≤ b := by unfold b; positivity
      rcases le_total s b with l|r
      · exact ih i s ⟨hs.1,l⟩
      have sh := hz.shift bn
      have cost : mass (fun p => f p * damp ((p:ℝ)^2) b) ≤ mass f := by
        apply sh.rapid.mass.tsum_le_tsum _ hz.rapid.mass
        intro p
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (damp_norm (sq_nonneg _) bn)
      have le : s-b ≤ h := by
        push_cast at hs
        unfold b
        linarith only [hs.2]
      have e := sh.empty ha ((mul_le_mul_of_nonneg_right cost hp.le).trans small)
        (fun k => by simpa using ih k b (right_mem_Icc.mpr bn)) i ⟨sub_nonneg.mpr r,le⟩
      simpa using e
  obtain ⟨n,hn⟩ := exists_nat_gt (t/h)
  exact vanish n j t ⟨ht,((div_lt_iff₀ hp).mp hn).le⟩

end
end APulso.Slice.Current
