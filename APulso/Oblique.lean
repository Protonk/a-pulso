import APulso.ObliqueShell
import APulso.Wave
import APulso.Modes

/-! Tilt the probe by just enough to restore incompressibility after
shifting its frequency by (1,1,0). At the difference frequency, pressure
leaves a fixed transverse component. -/

namespace APulso.Modes
open Toromi Toromi.Sobolev Toromi.GlobalControl Toromi.SuccessorProcedure
open scoped InnerProductSpace
noncomputable section

variable {N M : ℕ}

theorem Oblique.first_pos (p : Oblique N M) : 0 < (p.k.1 : ℝ) :=
  (Nat.cast_pos.mpr p.posM).trans_le p.first_lower

theorem Oblique.denom_pos (p : Oblique N M) : 0 < (p.k.1 : ℝ) + 1 := by
  linarith [p.first_pos]

/-- The transverse mode surviving at the fixed low frequency. -/
def lowMode : Wave.Mode where
  k := shift
  nz := by decide
  v := WithLp.toLp 2 ![(-1 : ℂ), 1, 0]
  real := by ext i; fin_cases i <;> simp [conjVec]
  div := by simp [shift, freq, PiLp.inner_apply, Fin.sum_univ_three]

/-- The cosine probe has frequency p + (1,1,0). -/
def probeMode (p : Oblique N M) : Wave.Mode where
  k := p.k + shift
  nz := by
    intro e
    have := congrArg (fun k : Lattice => k.2.1) e
    simp [shift, p.horizontal] at this
  v := WithLp.toLp 2 ![-((p.k.1 : ℂ) + 1)⁻¹, 1, 0]
  real := by ext i; fin_cases i <;> simp [conjVec]
  div := by
    have den : (p.k.1 : ℂ) + 1 ≠ 0 := by exact_mod_cast p.denom_pos.ne'
    simp [shift, freq, PiLp.inner_apply, Fin.sum_univ_three, p.horizontal,
      RCLike.inner_apply, den]

def probe (p : Oblique N M) (γ : ℝ) : State :=
  Wave.cosine (probeMode p) (N * γ)

def target (γ : ℝ) : State := Wave.sine lowMode (γ/64)

theorem low_length_sq : length lowMode.k ^ 2 = 2 := by
  norm_num [lowMode, shift, length, EuclideanSpace.real_norm_sq_eq, vector, Fin.sum_univ_three]
  rfl

theorem low_norm_sq : ‖lowMode.v‖ ^ 2 = 2 := by
  norm_num [lowMode, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  rfl

theorem probe_norm (p : Oblique N M) : ‖(probeMode p).v‖ ≤ 2 := by
  have h : 1 ≤ ‖(p.k.1 : ℂ) + 1‖ := by
    have eq : (p.k.1 : ℂ) + 1 = ((p.k.1 : ℝ) + 1 : ℝ) := by push_cast; rfl
    rw [eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p.denom_pos]
    linarith [p.first_pos]
  have hi := inv_le_one_of_one_le₀ h
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).mp
  simp [probeMode, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  rw [← inv_pow]
  nlinarith [show 0 ≤ ‖(p.k.1 : ℂ) + 1‖⁻¹ by positivity]

theorem probe_length_sq (p : Oblique N M) :
    length (probeMode p).k ^ 2 = (N : ℝ)^2 + 2*p.k.1 + 2 := by
  have h := congrArg (fun x : ℝ => x^2) p.length_eq
  simp [length, vector, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, p.horizontal] at h
  simp [probeMode, shift, length, vector, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    p.horizontal]
  linarith

theorem probe_length (p : Oblique N M) : (N : ℝ) ≤ length (probeMode p).k := by
  apply (sq_le_sq₀ (Nat.cast_nonneg _) (show 0 ≤ length (probeMode p).k from norm_nonneg _)).mp
  rw [probe_length_sq]
  linarith [p.first_pos]

theorem probe_mismatch (p : Oblique N M) :
    |length (probeMode p).k ^ 2 - (N : ℝ)^2| ≤ 4 * N := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast p.pos
  rw [probe_length_sq, abs_le]
  constructor <;> linarith [p.first_upper, p.first_pos]

theorem probe_mass (p : Oblique N M) (γ : ℝ) :
    wiener (probe p γ).val ≤ 2*N*|γ| := by
  rw [probe, Wave.cosine_wiener, abs_mul, Nat.abs_cast]
  exact (mul_le_mul_of_nonneg_left (probe_norm p) (by positivity)).trans_eq (by ring)

theorem probe_size (p : Oblique N M) (γ : ℝ) :
    minusOne (probe p γ).val ≤ 2 * |γ| := by
  have h : 0 < length (probeMode p).k := (Nat.cast_pos.mpr p.pos).trans_le (probe_length p)
  rw [probe, Wave.cosine_size, inv_mul_le_iff₀ h, ← Wave.cosine_wiener]
  refine (probe_mass p γ).trans ?_
  rw [mul_assoc, mul_left_comm 2]
  gcongr
  exact probe_length p

end
end APulso.Modes
