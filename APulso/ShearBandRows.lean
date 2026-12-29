import APulso.AgreementCone

/-! The vertical coefficients on the whole line (N,j,0). The horizontal
coefficient at (0,m,0) is i a_m in the x direction. Thus the negative
indices in the convolution already carry the opposite sign. -/

namespace APulso.ShearBand
open Set Real
noncomputable section

abbrev Line := ℤ → ℝ → ℝ

def slice (v : Line) (t : ℝ) (j : ℤ) := v j t

/-- A scalar reading of a bounded line by summable coefficients. -/
def read (c v : ℤ → ℝ) := ∑' j, c j * v j

variable {c v w : ℤ → ℝ} {M L : ℝ}

theorem read_summable (hc : Summable c) (hv : ∀ j, |v j| ≤ M) :
    Summable (fun j => c j * v j) := by
  refine Summable.of_norm_bounded (hc.abs.mul_right M) (fun j => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)

theorem read_bound (hc : Summable c) (hv : ∀ j, |v j| ≤ M) :
    |read c v| ≤ (∑' j, |c j|) * M := by
  rw [read, ← Real.norm_eq_abs, ← tsum_mul_right]
  have h : Summable (fun j => ‖c j * v j‖) := by
    simpa only [Real.norm_eq_abs] using (read_summable hc hv).abs
  refine (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum ?_ (hc.abs.mul_right _))
  intro j
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)

theorem read_add (hc : Summable c) (hv : ∀ j, |v j| ≤ M) (hw : ∀ j, |w j| ≤ L) :
    read c (v + w) = read c v + read c w := by
  simp only [read, Pi.add_apply, mul_add]
  exact (read_summable hc hv).tsum_add (read_summable hc hw)

theorem read_smul (c v : ℤ → ℝ) (r : ℝ) : read c (r • v) = r * read c v := by
  simp only [read, Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, tsum_mul_left]

/-- Only the shear transports. Its derivative in x acts by iN. -/
def drive (N : ℤ) (a v : ℤ → ℝ) (j : ℤ) : ℝ :=
  (N:ℝ) * ∑' m, a m * v (j-m)

def rate (N j : ℤ) := (N:ℝ)^2 + (j:ℝ)^2

/-- The uniform size of the off-diagonal part on bounded rows. -/
structure Bound (N : ℤ) (a : Line) (s T B : ℝ) : Prop where
  summable : ∀ t ∈ Icc s T, Summable (slice a t)
  cap : ∀ t ∈ Icc s T, |(N:ℝ)| * (∑' m, |a m t|) ≤ B

/-- The real line equation, with precisely the regularity needed to compare
one row at a time. No joint derivative in a sequence space is required. -/
structure Rows (N : ℤ) (a : Line) (s T : ℝ) (v : Line) : Prop where
  cont : ∀ j, ContinuousOn (v j) (Icc s T)
  bounded : ∃ M : ℝ, ∀ j, ∀ t ∈ Icc s T, |v j t| ≤ M
  law : ∀ j, ∀ t ∈ Ico s T, HasDerivWithinAt (v j)
    (-rate N j * v j t + drive N (slice a t) (slice v t) j) (Ici t) t

variable {a u z : Line} {N : ℤ} {s T t B : ℝ}

theorem Bound.nonneg (ha : Bound N a s T B) (st : s ≤ T) : 0 ≤ B :=
  (mul_nonneg (abs_nonneg _) (tsum_nonneg (fun _ => abs_nonneg _))).trans
    (ha.cap s (left_mem_Icc.mpr st))

theorem Bound.drive_le (ha : Bound N a s T B) (ht : t ∈ Icc s T)
    (hv : ∀ j, |v j| ≤ M) (j : ℤ) : |drive N (slice a t) v j| ≤ B*M := by
  rw [drive, abs_mul]
  have hm := (abs_nonneg _).trans (hv 0)
  refine le_trans (mul_le_mul_of_nonneg_left
    (read_bound (ha.summable t ht) (v := fun m => v (j-m)) (fun _ => hv _))
    (abs_nonneg (N:ℝ))) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha.cap t ht) hm

theorem drive_smul (N : ℤ) (a v : ℤ → ℝ) (j : ℤ) (r : ℝ) :
    drive N a (r • v) j = r * drive N a v j := by
  change (N:ℝ) * read a (r • fun m => v (j-m)) = _
  rw [read_smul, mul_left_comm]
  rfl

theorem Rows.smul (h : Rows N a s T u) (r : ℝ) : Rows N a s T (r • u) := by
  obtain ⟨M,hM⟩ := h.bounded
  refine ⟨fun j => continuousOn_const.mul (h.cont j), ⟨|r| * M, ?_⟩, ?_⟩
  · intro j t ht
    change |r * u j t| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM j t ht) (abs_nonneg _)
  · intro j t ht
    apply ((h.law j t ht).const_mul r).congr_deriv
    rw [show slice (r • u) t = r • slice u t from rfl, drive_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

theorem Rows.add (hu : Rows N a s T u) (hz : Rows N a s T z) (ha : Bound N a s T B) :
    Rows N a s T (u + z) := by
  obtain ⟨M,hM⟩ := hu.bounded
  obtain ⟨L,hL⟩ := hz.bounded
  refine ⟨fun j => (hu.cont j).add (hz.cont j), ⟨M+L, ?_⟩, ?_⟩
  · intro j t ht
    exact (abs_add_le _ _).trans (add_le_add (hM j t ht) (hL j t ht))
  · intro j t ht
    have ht' := Ico_subset_Icc_self ht
    have e : drive N (slice a t) (slice (u+z) t) j =
        drive N (slice a t) (slice u t) j + drive N (slice a t) (slice z t) j := by
      change (N:ℝ) * read (slice a t) ((fun m => u (j-m) t) + (fun m => z (j-m) t)) = _
      rw [read_add (ha.summable t ht') (fun _ => hM _ t ht') (fun _ => hL _ t ht'), mul_add]
      rfl
    apply ((hu.law j t ht).add (hz.law j t ht)).congr_deriv
    rw [e]
    simp only [Pi.add_apply]
    ring

theorem Rows.sub (hu : Rows N a s T u) (hz : Rows N a s T z) (ha : Bound N a s T B) :
    Rows N a s T (u - z) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hu.add (hz.smul (-1)) ha

theorem Rows.sum {ι : Type} (ha : Bound N a s T B) (v : ι → Line)
    (hv : ∀ i, Rows N a s T (v i)) (F : Finset ι) : Rows N a s T (∑ i ∈ F, v i) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨fun _ => continuousOn_const, ⟨0, by simp⟩, fun j t _ => ?_⟩
    simp only [drive, slice, Pi.zero_apply, mul_zero, tsum_zero, add_zero]
    exact hasDerivWithinAt_const t _ _
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hv i).add ih ha

end
end APulso.ShearBand
