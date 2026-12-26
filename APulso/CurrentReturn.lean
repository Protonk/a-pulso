import APulso.CurrentBound

/-! A current that vanishes on every row at one time started empty.
The gaps between consecutive transverse heat rates grow without bound.
A weight between two of them lets us estimate high rows from the start
and low rows from the end, using only the forward differential law. -/

namespace APulso.Slice.Current
open Set Real
noncomputable section

variable {z : ℤ → ℝ → ℂ} {f : ℤ → ℂ} {a H L M t : ℝ}

private def Weighted (z : ℤ → ℝ → ℂ) (H L M : ℝ) : Prop :=
  ∀ i, ∀ s ∈ Icc 0 H, exp (L*s) * ‖z i s‖ ≤ M

/-- The comparison function may have negative coefficient on the low
rows. Its derivative still dominates the weighted transport term. -/
private theorem passage (hz : Current z f a) (cap : Weighted z H L M)
    (j : ℤ) {u v c : ℝ} (hu : 0 ≤ u) (uv : u ≤ v) (hv : v ≤ H)
    (gap : mass f * M ≤ c * (a+(j:ℝ)^2-L)) :
    let A := a+(j:ℝ)^2
    ‖(exp (A*v) : ℂ) * z j v - (exp (A*u) : ℂ) * z j u‖ ≤
      c * exp ((A-L)*v) - c * exp ((A-L)*u) := by
  intro A
  let w (s : ℝ) := exp (A*s)
  let d (s : ℝ) := mix f (fun i => z i s) j s
  let b (s : ℝ) := c * exp ((A-L)*s)
  have cz : ContinuousOn (z j) (Icc u v) := (hz.cont j).mono fun _ h => hu.trans h.1
  have dw (s : ℝ) : HasDerivAt w (w s * A) s := by
    simpa [w] using ((hasDerivAt_id' s).const_mul A).exp
  have db (s : ℝ) : HasDerivAt b (c * (A-L) * exp ((A-L)*s)) s := by
    apply ((((hasDerivAt_id' s).const_mul (A-L)).exp).const_mul c).congr_deriv
    ring
  apply image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun s => (w s:ℂ) * z j s - (w u:ℂ) * z j u)
    (f' := fun s => (w s:ℂ) * d s)
    (B := fun s => b s - b u) (B' := fun s => c * (A-L) * exp ((A-L)*s))
    (((show Continuous (fun s => (w s:ℂ)) by unfold w; fun_prop).continuousOn.mul cz).sub
      continuousOn_const)
    (fun s h => ((((dw s).ofReal_comp.hasDerivWithinAt).mul
      (hz.law j s (hu.trans h.1))).sub_const _).congr_deriv
      (by unfold A d mix; push_cast; ring))
    (by simp) (by unfold b; fun_prop) (fun s _ => ((db s).sub_const _).hasDerivWithinAt)
    _ (right_mem_Icc.mpr uv)
  intro s hs
  have mem : s ∈ Icc 0 H := ⟨hu.trans hs.1,hs.2.le.trans hv⟩
  have size (i : ℤ) : ‖z i s‖ ≤ M / exp (L*s) := by
    rw [le_div_iff₀ (exp_pos _),mul_comm]
    exact cap i s mem
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  calc
    w s * ‖d s‖ ≤ w s * (mass f * (M / exp (L*s))) :=
      mul_le_mul_of_nonneg_left (mix_bound hz.rapid mem.1 size j).2 (exp_pos _).le
    _ = mass f * M * exp ((A-L)*s) := by rw [sub_mul,exp_sub]; unfold w; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right gap (exp_pos _).le

private theorem low (hz : Current z f a) (cap : Weighted z H L M)
    (j : ℤ) (endpt : z j H = 0) (ht : t ∈ Icc 0 H) {c : ℝ}
    (cn : 0 ≤ c) (gap : mass f * M ≤ c * (L-(a+(j:ℝ)^2))) :
    exp (L*t) * ‖z j t‖ ≤ c := by
  let A := a+(j:ℝ)^2
  have e := hz.passage cap j ht.1 ht.2 le_rfl (c := -c) (by linarith only [gap])
  dsimp only at e
  rw [endpt,mul_zero,zero_sub,norm_neg,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (exp_pos _).le] at e
  apply le_of_mul_le_mul_left _ (exp_pos ((A-L)*t))
  rw [← mul_assoc,← exp_add,show (A-L)*t+L*t = A*t by ring]
  refine e.trans ?_
  have h := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr cn) (exp_pos ((A-L)*H)).le
  unfold A at *
  linarith only [h]

private theorem high (hz : Current z f a) (cap : Weighted z H L M)
    (j : ℤ) (ht : t ∈ Icc 0 H) {c : ℝ} (cn : 0 ≤ c) (ge : L ≤ a+(j:ℝ)^2)
    (gap : mass f * M ≤ c * (a+(j:ℝ)^2-L)) :
    exp (L*t) * ‖z j t‖ ≤ c + ‖z j 0‖ := by
  let A := a+(j:ℝ)^2
  have e := hz.passage cap j le_rfl ht.1 ht.2 gap
  dsimp only at e
  rw [mul_zero,exp_zero,Complex.ofReal_one,one_mul,mul_zero,exp_zero,mul_one] at e
  apply le_of_mul_le_mul_left _ (exp_pos ((A-L)*t))
  rw [← mul_assoc,← exp_add,show (A-L)*t+L*t = A*t by ring]
  have e' := (norm_le_norm_sub_add _ _).trans (add_le_add_left e ‖z j 0‖)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le] at e'
  refine e'.trans ?_
  have h := le_mul_of_one_le_left (norm_nonneg (z j 0))
    (one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr ge) ht.1))
  unfold A
  linarith only [cn,h]

/-- Place a weight δ above the rate at J, no higher than the midpoint
of the gap. If the low rows vanish at H, their initial values are
controlled by the initial size C of the high rows alone. -/
theorem across_gap (hz : Current z f a) (ht : 0 ≤ H) {J : ℕ} {δ C : ℝ}
    (endpt : ∀ i : ℤ, i.natAbs ≤ J → z i H = 0)
    (init : ∀ i : ℤ, J < i.natAbs → ‖z i 0‖ ≤ C)
    (large : mass f < δ) (gap : δ ≤ (J:ℝ)+1/2) (j : ℤ) (hj : j.natAbs ≤ J) :
    ‖z j 0‖ * (δ - mass f) ≤ mass f * C := by
  let L := a+(J:ℝ)^2+δ
  let values : Set ℝ := {v | ∃ i, ∃ s ∈ Icc 0 H, exp (L*s) * ‖z i s‖ = v}
  have bounded : BddAbove values := by
    obtain ⟨D,_,cap⟩ := hz.cap H ht
    refine ⟨exp (|L| * H)*D,?_⟩
    rintro _ ⟨i,s,hs,rfl⟩
    exact mul_le_mul (exp_le_exp.mpr (mul_le_mul (le_abs_self L) hs.2 hs.1 (abs_nonneg L)))
      (cap i s hs) (norm_nonneg _) (exp_pos _).le
  let M := sSup values
  have cap : Weighted z H L M := fun i s hs => le_csSup bounded ⟨i,s,hs,rfl⟩
  have mn : 0 ≤ M := (by positivity : 0 ≤ exp (L*0) * ‖z j 0‖).trans
    (cap j 0 (left_mem_Icc.mpr ht))
  let c := mass f * M / δ
  have nn := mass_nn f
  have pos := nn.trans_lt large
  have cn : 0 ≤ c := by unfold c; positivity
  have price : c * δ = mass f * M := div_mul_cancel₀ _ pos.ne'
  have lo (i : ℤ) (h : i.natAbs ≤ J) :
      mass f * M ≤ c * (L-(a+(i:ℝ)^2)) := by
    rw [← price]
    apply mul_le_mul_of_nonneg_left _ cn
    have le : |(i:ℝ)| ≤ (J:ℝ) := by exact_mod_cast (show |i| ≤ (J:ℤ) by rw [abs_eq_max_neg]; omega)
    unfold L
    nlinarith only [sq_abs (i:ℝ),pow_le_pow_left₀ (abs_nonneg _) le 2]
  have total : M ≤ c+C := by
    refine csSup_le ⟨_,j,0,left_mem_Icc.mpr ht,rfl⟩ ?_
    rintro _ ⟨i,s,hs,rfl⟩
    by_cases h : i.natAbs ≤ J
    · have cp := (norm_nonneg _).trans (init ((J:ℤ)+1) (by omega))
      exact (hz.low cap i (endpt i h) hs cn (lo i h)).trans (le_add_of_nonneg_right cp)
    have le : (J:ℝ)+1 ≤ |(i:ℝ)| := by exact_mod_cast (show (J:ℤ)+1 ≤ |i| by rw [abs_eq_max_neg]; omega)
    have hi : δ ≤ a+(i:ℝ)^2-L := by
      unfold L
      nlinarith only [gap,sq_abs (i:ℝ),pow_le_pow_left₀ (by positivity) le 2]
    exact (hz.high cap i hs cn (by linarith only [hi,pos])
      (price.symm.le.trans (mul_le_mul_of_nonneg_left hi cn))).trans
        (add_le_add le_rfl (init i (lt_of_not_ge h)))
  have first := hz.low cap j (endpt j hj) (left_mem_Icc.mpr ht) cn (lo j hj)
  rw [mul_zero,exp_zero,one_mul] at first
  refine (mul_le_mul_of_nonneg_right first (sub_nonneg.mpr large.le)).trans ?_
  linarith only [price,mul_le_mul_of_nonneg_left total nn]

/-- Backward uniqueness from the whole terminal profile. No smallness
assumption on the wind or support restriction on the cargo is needed. -/
theorem backwards (hz : Current z f a) (ht : 0 ≤ H)
    (endpt : ∀ j, z j H = 0) (j : ℤ) : z j 0 = 0 := by
  obtain ⟨C,_,cap⟩ := hz.cap H ht
  by_contra ne
  have pos := norm_pos_iff.mpr ne
  obtain ⟨J,large⟩ := exists_nat_gt
    (max (max (j.natAbs:ℝ) (mass f)) (mass f + mass f * C / ‖z j 0‖))
  obtain ⟨l,h⟩ := max_lt_iff.mp large
  obtain ⟨idx,wind⟩ := max_lt_iff.mp l
  have e := hz.across_gap ht (J := J) (fun i _ => endpt i)
    (fun i _ => cap i 0 (left_mem_Icc.mpr ht)) wind
    (le_add_of_nonneg_right (by norm_num)) j (by exact_mod_cast idx.le)
  exact (not_lt_of_ge e) (by
    rw [mul_comm ‖z j 0‖]
    exact (div_lt_iff₀ pos).mp (by linarith only [h]))

end
end APulso.Slice.Current
