import APulso.RightSeries

/-! Transport by a shear with infinitely many frequencies. The kth
time derivative of each Fourier row has a polynomial bound in the row
index. Only the wind needs absolute moments of every order. -/

namespace APulso.Slice
open Set Filter
open scoped Topology
noncomputable section

def damp (v t : ℝ) : ℂ := Real.exp (-v*t)

theorem damp_norm {v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) : ‖damp v t‖ ≤ 1 := by
  rw [damp,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)

theorem damp_deriv (v t : ℝ) : HasDerivAt (damp v) ((-v:ℂ) * damp v t) t := by
  unfold damp
  simpa [mul_comm] using (((hasDerivAt_id' t).const_mul (-v)).exp.ofReal_comp)

@[simp] theorem damp_zero (v : ℝ) : damp v 0 = 1 := by simp [damp]

theorem damp_add (v w t : ℝ) : damp (v+w) t = damp v t * damp w t := by
  unfold damp
  rw [show -(v+w)*t = -v*t + -w*t by ring,Real.exp_add,Complex.ofReal_mul]

/-- The transport multiplier, including the longitudinal derivative,
is included in `f`. The longitudinal heat rate is `a`. -/
structure Current (z : ℤ → ℝ → ℂ) (f : ℤ → ℂ) (a : ℝ) : Prop where
  rapid : Rapid f
  cont : ∀ j, ContinuousOn (z j) (Ici 0)
  cap : ∀ H : ℝ, 0 ≤ H → ∃ M : ℝ, 0 ≤ M ∧ ∀ j, ∀ t ∈ Icc 0 H, ‖z j t‖ ≤ M
  law : ∀ j t, 0 ≤ t → HasDerivWithinAt (z j)
    (-((a:ℂ)+(j:ℂ)^2) * z j t +
      ∑' p : ℤ, f p * (damp ((p:ℝ)^2) t * z (j-p) t)) (Ici t) t

namespace Current
variable {z : ℤ → ℝ → ℂ} {f : ℤ → ℂ} {a H : ℝ}

/-- `v` is an extra heat rate carried with a row. -/
def layer (z : ℤ → ℝ → ℂ) (f : ℤ → ℂ) (a : ℝ) : ℕ → ℝ → ℤ → ℝ → ℂ
  | 0, v, j => fun t => damp v t * z j t
  | n+1, v, j => fun t =>
    -((v:ℂ) + a + (j:ℂ)^2) * layer z f a n v j t +
      ∑' p : ℤ, f p * layer z f a n (v+(p:ℝ)^2) (j-p) t

private def size (v : ℝ) (j : ℤ) := 1 + v + (j:ℝ)^2

private theorem grow {v : ℝ} (hv : 0 ≤ v) (j p : ℤ) :
    size (v+(p:ℝ)^2) (j-p) ≤ size v j * (3*(1+|(p:ℝ)|)^2) := by
  simp only [size,Int.cast_sub]
  nlinarith only [hv,sq_nonneg (j:ℝ),sq_nonneg (p:ℝ),sq_nonneg ((j:ℝ)+p),
    abs_nonneg (p:ℝ),sq_abs (p:ℝ),
    mul_nonneg (add_nonneg hv (sq_nonneg (j:ℝ)))
      (show 0 ≤ 3*(1+|(p:ℝ)|)^2 - 3 by nlinarith [abs_nonneg (p:ℝ)])]

private theorem shift_bound {n : ℕ} {C v : ℝ} {t : ℝ} (cn : 0 ≤ C) (hv : 0 ≤ v)
    (cap : ∀ w, 0 ≤ w → ∀ i, ‖layer z f a n w i t‖ ≤ C * size w i ^ n) (j p : ℤ) :
    ‖f p * layer z f a n (v+(p:ℝ)^2) (j-p) t‖ ≤
    ‖f p‖ * (1+|(p:ℝ)|)^(2*n) * (C * 3^n * size v j ^ n) := by
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left ((cap _ (by positivity) _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold size; positivity)
      (grow hv j p) n) cn)) (norm_nonneg _)).trans_eq ?_
  rw [pow_mul, mul_pow,mul_pow]
  ring

private theorem bounded (hz : Current z f a) (n : ℕ) (pos : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 H, ∀ v, 0 ≤ v → ∀ j,
      ‖layer z f a n v j t‖ ≤ C * size v j ^ n := by
  induction n with
  | zero =>
    obtain ⟨M,nn,cap⟩ := hz.cap H pos
    refine ⟨M,nn,fun t ht v hv j => ?_⟩
    rw [layer,norm_mul,pow_zero,mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (damp_norm hv ht.1)).trans (cap j t ht)
  | succ n ih =>
    obtain ⟨C,nn,cap⟩ := ih
    let b (p : ℤ) := ‖f p‖ * (1+|(p:ℝ)|)^(2*n)
    let B := ∑' p, b p
    have s : Summable b := hz.rapid _
    have bn : 0 ≤ B := tsum_nonneg fun _ => by unfold b; positivity
    refine ⟨(1+|a|)*C+B*(C*3^n),by positivity,fun t ht v hv j => ?_⟩
    have ge : 1 ≤ size v j := by unfold size; nlinarith [sq_nonneg (j:ℝ)]
    have sn : 0 ≤ size v j := by linarith
    have coef : ‖-((v:ℂ)+a+(j:ℂ)^2)‖ ≤ (1+|a|)*size v j := by
      rw [norm_neg,← Complex.ofReal_intCast,← Complex.ofReal_pow,← Complex.ofReal_add,
        ← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs]
      have aux := mul_le_mul_of_nonneg_left ge (abs_nonneg a)
      unfold size at *
      rw [abs_le]
      constructor <;> nlinarith [neg_abs_le a,le_abs_self a,sq_nonneg (j:ℝ)]
    have sh := shift_bound nn hv (cap t ht) j
    have sb := s.mul_right (C * 3^n * size v j ^ n)
    have st := Summable.of_norm_bounded sb sh
    rw [layer]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    refine (add_le_add (mul_le_mul coef (cap t ht v hv j) (norm_nonneg _) (by positivity))
      ((norm_tsum_le_tsum_norm st.norm).trans (st.norm.tsum_le_tsum sh sb))).trans ?_
    rw [tsum_mul_right,pow_succ]
    change _ + B * _ ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left ge
      (show 0 ≤ B*(C*3^n)*size v j ^ n by positivity)]

private theorem dominate (hz : Current z f a) (n : ℕ) (pos : 0 ≤ H)
    {v : ℝ} (hv : 0 ≤ v) (j : ℤ) :
    ∃ M : ℤ → ℝ, Summable M ∧ ∀ p, ∀ t ∈ Icc 0 H,
      ‖f p * layer z f a n (v+(p:ℝ)^2) (j-p) t‖ ≤ M p := by
  obtain ⟨C,nn,cap⟩ := hz.bounded n pos
  exact ⟨_, (hz.rapid (2*n)).mul_right (C * 3^n * size v j ^ n),
    fun p t ht => shift_bound nn hv (cap t ht) j p⟩


private theorem continuous (hz : Current z f a) (n : ℕ) (pos : 0 ≤ H)
    {v : ℝ} (hv : 0 ≤ v) (j : ℤ) : ContinuousOn (layer z f a n v j) (Icc 0 H) := by
  induction n generalizing v j with
  | zero =>
    rw [layer]
    exact ContinuousOn.mul (by unfold damp; fun_prop) ((hz.cont _).mono Icc_subset_Ici_self)
  | succ n ih =>
    rw [layer]
    obtain ⟨_,sm,cap⟩ := hz.dominate n pos hv j
    exact ((ih hv j).const_mul _).add
      (continuousOn_tsum (fun p => (ih (add_nonneg hv (sq_nonneg _)) (j-p)).const_mul (f p)) sm cap)

private theorem rate (hz : Current z f a) (n : ℕ) {v : ℝ} (hv : 0 ≤ v) (j : ℤ)
    (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt (layer z f a n v j)
      (layer z f a (n+1) v j t) (Ici t) t := by
  induction n generalizing v j t with
  | zero =>
    apply ((damp_deriv _ _).hasDerivWithinAt.mul (hz.law j t ht)).congr_deriv
    simp only [layer,damp_add,mul_add,← tsum_mul_left]
    have eq : (∑' p : ℤ, damp v t * (f p * (damp ((p:ℝ)^2) t * z (j-p) t))) =
        ∑' p : ℤ, f p * (damp v t * damp ((p:ℝ)^2) t * z (j-p) t) := by
      apply tsum_congr; intro p; ring
    rw [eq]
    ring
  | succ n ih =>
    apply ((ih hv j t ht).const_mul _).add
    have pos : 0 ≤ t+1 := by linarith
    have sub : Icc t (t+1) ⊆ Icc 0 (t+1) := Icc_subset_Icc_left ht
    obtain ⟨_,sm,cap⟩ := hz.dominate (n+1) pos hv j
    obtain ⟨_,s,c⟩ := hz.dominate n pos hv j
    exact series_right (lt_add_one t)
      (fun p => ((hz.continuous n pos (add_nonneg hv (sq_nonneg _)) (j-p)).const_mul (f p)).mono sub)
      (fun p x hx => (ih (add_nonneg hv (sq_nonneg _)) (j-p) x (ht.trans hx.1)).const_mul (f p))
      (fun x hx => Summable.of_norm_bounded s (fun p => c p x (sub hx))) sm
      (fun p x hx => cap p x (sub ⟨hx.1,hx.2.le⟩))

theorem jet_eq (hz : Current z f a) (n : ℕ) (j : ℤ) :
    EqOn (jet n (z j)) (layer z f a n 0 j) (Ici 0) := by
  induction n with
  | zero => intro t _; simp [jet,layer,damp]
  | succ n ih =>
    intro t ht
    have eq : jet n (z j) =ᶠ[𝓝[≥] t] layer z f a n 0 j := by
      filter_upwards [self_mem_nhdsWithin] with x hx using ih (show 0 ≤ x from le_trans (show 0 ≤ t from ht) hx)
    exact ((hz.rate n le_rfl j t ht).congr_of_eventuallyEq_of_mem eq self_mem_Ici).derivWithin
      (uniqueDiffWithinAt_Ici _)

theorem jet_rate (hz : Current z f a) (n : ℕ) (j : ℤ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (jet n (z j)) (jet (n+1) (z j) t) (Ici t) t := by
  rw [hz.jet_eq (n+1) j ht]
  apply (hz.rate n le_rfl j t ht).congr_of_eventuallyEq_of_mem _ self_mem_Ici
  filter_upwards [self_mem_nhdsWithin] with x hx using hz.jet_eq n j (ht.trans hx)

theorem jet_cont (hz : Current z f a) (n : ℕ) (j : ℤ) :
    ContinuousOn (jet n (z j)) (Ico 0 1) :=
  ((hz.continuous n zero_le_one le_rfl j).mono Ico_subset_Icc_self).congr
    (fun _ ht => hz.jet_eq n j ht.1)

end Current
end
end APulso.Slice
