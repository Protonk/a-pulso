import APulso.Pulse

/-! Real transverse plane waves. One pair of conjugate Fourier rows
represents both cosine and sine phases. -/

namespace APulso.Wave
open Toromi Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Toromi.Sobolev Complex
open scoped InnerProductSpace
noncomputable section

/-- The polarization need not be a unit vector. -/
structure Mode where
  k : Lattice
  nz : k ≠ 0
  v : CVec
  real : conjVec v = v
  div : inner ℂ (freq k) v = 0

theorem Mode.ne_neg (p : Mode) : p.k ≠ -p.k := fun h => p.nz (self_eq_neg.mp h)

theorem freq_neg (k : Lattice) : freq (-k) = -freq k := by
  ext j
  fin_cases j <;> simp [freq]

private theorem conj_sub (u v : CVec) : conjVec (u-v) = conjVec u - conjVec v := by
  ext i
  simp [conjVec]

private theorem conj_mul (z : ℂ) (v : CVec) : conjVec (z • v) = star z • conjVec v := by
  ext i
  simp [conjVec]

private theorem conj_real_mul (x : ℝ) (v : CVec) : conjVec (x • v) = x • conjVec v := by
  change conjVec ((x:ℂ) • v) = (x:ℂ) • conjVec v
  rw [conj_mul]
  simp

private theorem inner_conj (k : Lattice) (v : CVec) :
    inner ℂ (freq k) (conjVec v) = star (inner ℂ (freq k) v) := by
  simp [PiLp.inner_apply, freq, conjVec, Fin.sum_univ_three, RCLike.inner_apply, mul_comm]

private theorem projection_real (k : Lattice) {v : CVec} (h : conjVec v = v) :
    conjVec (projection k v) = projection k v := by
  have real : conjVec (freq k) = freq k := by ext i; fin_cases i <;> simp [conjVec, freq]
  rw [projection, conj_sub, conj_mul, real, h, star_div₀, ← inner_conj, h]
  simp

def dot (p q : Mode) : ℝ := (inner ℂ (freq q.k) p.v).re

theorem dot_eq (p q : Mode) : inner ℂ (freq q.k) p.v = (dot p q : ℂ) := by
  apply Eq.symm
  apply Complex.conj_eq_iff_re.mp
  exact (inner_conj q.k p.v).symm.trans (by rw [p.real])

/-- Sum-frequency polarization of the projected interaction. -/
def high (p q : Mode) (h : q.k + p.k ≠ 0) : Mode where
  k := q.k + p.k
  nz := h
  v := projection (q.k + p.k) (dot p q • q.v + dot q p • p.v)
  real := by
    apply projection_real
    have e (u v : CVec) : conjVec (u+v) = conjVec u + conjVec v := by ext i; simp [conjVec]
    rw [e, conj_real_mul, conj_real_mul, p.real, q.real]
  div := projected_transverse _ _

/-- Difference-frequency polarization with the orientation q − p. -/
def low (p q : Mode) (h : q.k - p.k ≠ 0) : Mode where
  k := q.k - p.k
  nz := h
  v := projection (q.k - p.k) (dot p q • q.v - dot q p • p.v)
  real := by
    apply projection_real
    rw [conj_sub, conj_real_mul, conj_real_mul, p.real, q.real]
  div := projected_transverse _ _

def rows (p : Mode) (z : ℂ) (k : Lattice) : CVec :=
  if k = p.k then z • p.v else if k = -p.k then star z • p.v else 0

theorem rows_pos (p : Mode) (z : ℂ) : rows p z p.k = z • p.v := if_pos rfl

theorem rows_neg (p : Mode) (z : ℂ) : rows p z (-p.k) = star z • p.v := by
  rw [rows, if_neg (Ne.symm p.ne_neg), if_pos rfl]

theorem rows_off (p : Mode) (z : ℂ) {k : Lattice}
    (hk : k ∉ ({p.k, -p.k} : Finset Lattice)) : rows p z k = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rw [rows, if_neg hk.1, if_neg hk.2]

private theorem rows_div (p : Mode) (z : ℂ) (k l : Lattice)
    (h : l = p.k ∨ l = -p.k) : inner ℂ (freq l) (rows p z k) = 0 := by
  rcases h with rfl | rfl
  · unfold rows
    split_ifs <;> simp [inner_smul_right, p.div]
  · rw [freq_neg, inner_neg_left]
    unfold rows
    split_ifs <;> simp [inner_smul_right, p.div]

private theorem legal (p : Mode) (z : ℂ) : admissible (rows p z) := by
  refine ⟨?_, ?_, ?_⟩
  · apply rows_off
    simp [p.nz, Ne.symm p.nz]
  · intro k
    by_cases hp : k = p.k
    · rw [hp, rows_neg, rows_pos, conj_mul, p.real]
    by_cases hn : k = -p.k
    · rw [hn, neg_neg, rows_pos, rows_neg, conj_mul, star_star, p.real]
    have zero : conjVec 0 = 0 := by ext i; simp [conjVec]
    simp only [rows, neg_eq_iff_eq_neg, neg_neg, hp, hn, if_false, zero]
  · intro k
    by_cases h : k = p.k ∨ k = -p.k
    · exact rows_div p z k k h
    rw [rows_off p z (by simpa using h), inner_zero_right]

def harmonic (p : Mode) (z : ℂ) : State :=
  ⟨rows p z, legal p z, by
    apply summable_of_ne_finset_zero (s := {p.k, -p.k})
    intro k hk
    simp [profile, rows_off p z hk]⟩

def cosine (p : Mode) (x : ℝ) : State := harmonic p ((x:ℂ)/2)
def sine (p : Mode) (x : ℝ) : State := harmonic p (-I * ((x:ℂ)/2))

theorem harmonic_scaled (p : Mode) (z : ℂ) (x : ℝ) :
    (harmonic p ((x:ℂ)*z)).val = x • (harmonic p z).val := by
  funext k
  change rows p ((x:ℂ)*z) k = (x:ℂ) • rows p z k
  unfold rows
  split_ifs <;> simp [smul_smul]

theorem cosine_scaled (p : Mode) (x : ℝ) : (cosine p x).val = x • (cosine p 1).val := by
  unfold cosine
  rw [← harmonic_scaled, ofReal_one, ← mul_div_assoc, mul_one]

theorem sine_scaled (p : Mode) (x : ℝ) : (sine p x).val = x • (sine p 1).val := by
  unfold sine
  rw [← harmonic_scaled, ofReal_one, mul_left_comm (x:ℂ), ← mul_div_assoc (x:ℂ), mul_one]

theorem harmonic_wiener (p : Mode) (z : ℂ) :
    wiener (harmonic p z).val = 2 * ‖z‖ * ‖p.v‖ := by
  change (∑' k, ‖rows p z k‖) = _
  rw [tsum_eq_sum (s := {p.k, -p.k}) (fun k hk => norm_eq_zero.mpr (rows_off p z hk)),
    Finset.sum_pair p.ne_neg, rows_pos, rows_neg, norm_smul, norm_smul, norm_star]
  ring

theorem cosine_wiener (p : Mode) (x : ℝ) : wiener (cosine p x).val = |x| * ‖p.v‖ := by
  rw [cosine, harmonic_wiener]
  simp
  exact Or.inl (by ring)

theorem sine_wiener (p : Mode) (x : ℝ) : wiener (sine p x).val = |x| * ‖p.v‖ := by
  rw [sine, harmonic_wiener]
  simp
  exact Or.inl (by ring)

theorem harmonic_size (p : Mode) (z : ℂ) :
    minusOne (harmonic p z).val = (length p.k)⁻¹ * wiener (harmonic p z).val := by
  unfold minusOne wiener
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  by_cases h : k = p.k ∨ k = -p.k
  · rcases h with rfl | rfl
    · rfl
    · rw [negativeRow, MildState.length_neg]
  simp only [negativeRow, harmonic, rows_off p z (k := k) (by simpa using h), norm_zero, mul_zero]

theorem cosine_size (p : Mode) (x : ℝ) :
    minusOne (cosine p x).val = (length p.k)⁻¹ * (|x| * ‖p.v‖) :=
  (harmonic_size p _).trans (congrArg _ (cosine_wiener p x))

theorem sine_size (p : Mode) (x : ℝ) :
    minusOne (sine p x).val = (length p.k)⁻¹ * (|x| * ‖p.v‖) :=
  (harmonic_size p _).trans (congrArg _ (sine_wiener p x))

theorem harmonic_bilinear (p : Mode) (z : ℂ) :
    bilinear (harmonic p z).val (harmonic p z).val = 0 := by
  funext k
  have zero (l : Lattice) : advectTerm (rows p z) (rows p z) k l = 0 := by
    unfold advectTerm
    by_cases h : k-l = p.k ∨ k-l = -p.k
    · rw [rows_div p z l _ h, mul_zero, zero_smul]
    · rw [rows_off p z (k := k-l) (by simpa using h), smul_zero]
  simp [harmonic, bilinear, zero, projection]

theorem harmonic_laplacian (p : Mode) (z : ℂ) :
    PeriodicStability.laplacian (harmonic p z).val =
      (-(length p.k)^2) • (harmonic p z).val := by
  funext k
  rw [PeriodicStability.laplacian, Pi.smul_apply]
  by_cases h : k = p.k ∨ k = -p.k
  · rcases h with rfl | rfl
    · rfl
    · rw [MildState.length_neg]
  simp only [harmonic, rows_off p z (k := k) (by simpa using h), smul_zero]

theorem cosine_bilinear (p : Mode) (x : ℝ) :
    bilinear (cosine p x).val (cosine p x).val = 0 := harmonic_bilinear p _

theorem sine_bilinear (p : Mode) (x : ℝ) :
    bilinear (sine p x).val (sine p x).val = 0 := harmonic_bilinear p _

theorem cosine_laplacian (p : Mode) (x : ℝ) :
    PeriodicStability.laplacian (cosine p x).val = (-(length p.k)^2) • (cosine p x).val :=
  harmonic_laplacian p _

theorem sine_laplacian (p : Mode) (x : ℝ) :
    PeriodicStability.laplacian (sine p x).val = (-(length p.k)^2) • (sine p x).val :=
  harmonic_laplacian p _

theorem cosine_eigen (p : Mode) (x : ℝ) :
    vectorField 1 (cosine p x).val = (-(length p.k)^2) • (cosine p x).val := by
  funext k
  rw [vectorField, cosine_laplacian, cosine_bilinear, Pi.zero_apply, one_smul, add_zero]

theorem sine_eigen (p : Mode) (x : ℝ) :
    vectorField 1 (sine p x).val = (-(length p.k)^2) • (sine p x).val := by
  funext k
  rw [vectorField, sine_laplacian, sine_bilinear, Pi.zero_apply, one_smul, add_zero]

end
end APulso.Wave
