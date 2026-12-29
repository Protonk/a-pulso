import APulso.Slice
import APulso.VerticalReading

/-! A single cosine transports an arbitrary vertical perturbation.
Recover the row equations and their action envelope on the actual coast. -/

namespace APulso.Slice
open Toromi Toromi.Sobolev Toromi.GlobalControl Toromi.PeriodicStability
open Toromi.SuccessorProcedure Set
open scoped InnerProductSpace
noncomputable section

variable {N : ℕ} {b H : ℝ} {u : ℝ → State}

theorem horizontal_length (hn : 0 < N) : length (horizontal hn).k = N := by
  refine (sq_eq_sq₀ (show 0 ≤ length (horizontal hn).k from norm_nonneg _) (Nat.cast_nonneg _)).mp ?_
  simp [horizontal,length,vector,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]

theorem horizontal_norm (hn : 0 < N) : ‖(horizontal hn).v‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
  norm_num [horizontal,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  rfl

def breeze (hn : 0 < N) (b t : ℝ) : State :=
  wind hn (b * Real.exp (-((N:ℝ)^2 * t)))

@[simp] theorem breeze_zero (hn : 0 < N) (b : ℝ) : breeze hn b 0 = wind hn b := by simp [breeze]

theorem coast (hn : 0 < N) (b H : ℝ) : Arc (breeze hn b) (fun _ => 0) 0 H := by
  have pos : (0:ℝ) < N := by exact_mod_cast hn
  have h : HeatLine N (wind hn b) (fun x => wind hn (b*x)) (|b| / N) := by
    constructor
    · exact pos
    · intro x
      rw [mul_comm b, wind, wind, Wave.cosine_scaled _ (x*b), Wave.cosine_scaled _ b, mul_smul]
    · intro x
      rw [wind, Wave.cosine_eigen, horizontal_length]
    · rw [wind, Wave.cosine_wiener, horizontal_norm, mul_one, mul_div_cancel₀ _ pos.ne']
  have e : breeze hn b = fun t => wind hn (b * HeatLine.decay N t) := by
    simp [funext_iff, breeze, HeatLine.decay]
  rw [e]
  exact ⟨h.forced.regular,h.forced.equation⟩

theorem wind_plane (hn : 0 < N) (b : ℝ) (k : Lattice) (hk : k.2.2 ≠ 0) :
    (wind hn b).val k = 0 := by
  apply Wave.rows_off
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  constructor <;> intro h <;> subst k <;> exact hk rfl

theorem wind_flat (hn : 0 < N) (b : ℝ) (k : Lattice) : (wind hn b).val k 2 = 0 := by
  simp only [wind, Wave.cosine, Wave.harmonic, Wave.rows]
  split_ifs <;> simp [horizontal]

theorem vertical (hn : 0 < N) (hu : Arc u (fun _ => 0) 0 H)
    (gap : Vertical ((u 0).val - (wind hn b).val)) :
    ∀ t ∈ Icc 0 H, Vertical ((u t).val - (breeze hn b t).val) :=
  hu.vertical_difference (coast hn b H) (fun _ _ => wind_plane _ _)
    (fun _ _ => Vertical.zero.sub Vertical.zero) (by rwa [breeze_zero])

theorem wind_transport (K : ℕ) (hn : 0 < N) (b : ℝ) (y : Coeffs) (j : ℤ) :
    bilinear (wind hn b).val y (key K 1 j) 2 =
      -Complex.I * ((K:ℂ)*b) / 2 *
        (y (key K 1 (j-N)) 2 + y (key K 1 (j+N)) 2) := by
  let p := horizontal hn
  have off (l : Lattice) (hl : l ∉ ({p.k,-p.k} : Finset Lattice)) :
      advectTerm (wind hn b).val y (key K 1 j) l = 0 := by
    have z : (wind hn b).val l = 0 := Wave.rows_off p _ hl
    simp [advectTerm, z]
  have neg : (wind hn b).val (-p.k) = ((b:ℂ)/2) • p.v := by
    simp [wind, Wave.cosine, Wave.harmonic, Wave.rows_neg, p]
  have pos : (wind hn b).val p.k = ((b:ℂ)/2) • p.v := Wave.rows_pos p ((b:ℂ)/2)
  have dot (m : ℤ) : inner ℂ (freq (key K 1 m)) p.v = K := by
    simp [key, p, horizontal, freq, PiLp.inner_apply, Fin.sum_univ_three]
  have proj (z : CVec) : projection (key K 1 j) z 2 = z 2 := by
    simp [projection, freq, key]
  rw [bilinear, proj, tsum_eq_sum off, Finset.sum_pair p.ne_neg]
  simp only [advectTerm, pos, neg, inner_smul_right,
    show key K 1 j - p.k = key K 1 (j-N) by ext <;> simp [key,p,horizontal],
    show key K 1 j - -p.k = key K 1 (j+N) by ext <;> simp [key,p,horizontal],
    dot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem transport (K : ℕ) (hn : 0 < N) (b : ℝ) (y : Coeffs) (j : ℤ) :
    bilinear (wind hn b).val y (key K N j) 2 =
      -Complex.I * ((K:ℂ)*b) / 2 *
        (y (key K N (j-1)) 2 + y (key K N (j+1)) 2) := by
  simpa [key,sub_mul,add_mul] using wind_transport K hn b y (j*N)

theorem key_sq (K N : ℕ) (j : ℤ) :
    length (key K N j)^2 = (K:ℝ)^2 + ((j:ℝ)*N)^2 := by
  simp [key,length,vector,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]

theorem row_cont (K N : ℕ) {f : ℝ → Coeffs} (hu : Arc u f 0 H) (j : ℤ) :
    ContinuousOn (rows K N u j) (Icc 0 H) := by
  let read := (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 (key K N j)).comp PeriodicL2.unweight
  have h : ContinuousOn (fun t => (u t).val (key K N j)) (Icc 0 H) := by
    apply (read.continuous.comp_continuousOn hu.regular).congr
    exact fun y _ => (PeriodicL2.unweight_modes (u y).property.1.1 (fun _ => rfl) _).symm
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) 2).continuous.comp_continuousOn h

/-- Only the horizontal initial data have been prescribed. -/
theorem chain (K : ℕ) (hn : 0 < N) (hu : Arc u (fun _ => 0) 0 H)
    (gap : Vertical ((u 0).val - (wind hn b).val)) :
    Chain (rows K N u) K N b H := by
  constructor
  · exact row_cont K N hu
  · intro j t ht
    have v := vertical hn hu gap t ⟨ht.1,ht.2.le⟩
    have adv := v.nonlinear_eq (wind_plane hn _)
    have eq : bilinear (breeze hn b t).val (breeze hn b t).val = 0 := Wave.cosine_bilinear _ _
    rw [eq, sub_zero] at adv
    let read := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) 2
    apply (read.hasFDerivAt.comp_hasDerivWithinAt t (hu.equation t ht (key K N j))).congr_deriv
    change (vectorField 1 (u t).val (key K N j) + (0 : CVec)) 2 = _
    simp only [vectorField, adv, add_zero, PeriodicStability.laplacian, one_smul,
      PiLp.add_apply, PiLp.smul_apply, key_sq, breeze, transport, Pi.sub_apply, PiLp.sub_apply,
      wind_flat, sub_zero, factor, Complex.ofReal_mul, Complex.ofReal_natCast, rows]

end
end APulso.Slice
