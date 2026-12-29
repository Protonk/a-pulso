import APulso.ShearPrescription
import APulso.BandGlobal
import APulso.SumState

/-! Realize the two-sided line equations by an actual unforced motion.
The horizontal shear can have infinite support. Each prescribed launch
adds a finite vertical sum on one line and its conjugate line. -/

namespace APulso.ShearBand
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure APulso.Slice Set
noncomputable section

def phase (A : ℤ → ℝ) (m : ℤ) : ℂ := Complex.I * A m

def heat (A : ℤ → ℝ) (m : ℤ) (t : ℝ) : ℝ := A m * Real.exp (-(m:ℝ)^2*t)

def size (N : ℤ) (A : ℤ → ℝ) : ℝ := |(N:ℝ)| * ∑' m, |A m|

variable {A : ℤ → ℝ} {T : ℝ} {K : ℕ} {J : ℕ} {v : Line}

theorem heat_bound (N : ℤ) (hf : Band (phase A)) (T : ℝ) :
    Bound N (heat A) 0 T (size N A) := by
  have sa : Summable (fun m => |A m|) := by simpa [phase] using hf.rapid.mass
  have cap (t : ℝ) (ht : t ∈ Icc 0 T) (m : ℤ) : |slice (heat A) t m| ≤ |A m| := by
    rw [slice,heat,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ht.1))
  have sm (t : ℝ) (ht : t ∈ Icc 0 T) : Summable (fun m => |slice (heat A) t m|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (cap t ht) sa
  exact ⟨fun t ht => summable_abs_iff.mp (sm t ht),fun t ht =>
    mul_le_mul_of_nonneg_left ((sm t ht).tsum_le_tsum (cap t ht) sa) (abs_nonneg _)⟩

/-- With imaginary horizontal coefficients the transport multipliers
are real. Both real components of a complex solution follow the same law. -/
theorem of_current {z : ℤ → ℝ → ℂ}
    (hz : Current z (fun p => -Complex.I * K * phase A p) ((K:ℝ)^2))
    (hT : 0 ≤ T) (φ : ℂ →L[ℝ] ℝ) :
    Rows K (heat A) 0 T (fun j t => φ (z j t)) := by
  obtain ⟨M,_,cap⟩ := hz.cap T hT
  refine ⟨fun j => φ.continuous.comp_continuousOn ((hz.cont j).mono Icc_subset_Ici_self),
    ⟨‖φ‖ * M,?_⟩,?_⟩
  · intro j t ht
    rw [← Real.norm_eq_abs]
    exact (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (cap j t ht) (norm_nonneg _))
  intro j t ht
  have sm := (Current.mix_bound (g := fun i => z i t) hz.rapid ht.1
    (fun i => cap i t (Ico_subset_Icc_self ht)) j).1
  apply (φ.hasFDerivAt.comp_hasDerivWithinAt t (hz.law j t ht.1)).congr_deriv
  rw [map_add,φ.map_tsum sm]
  congr 1
  · rw [show -(Complex.ofReal ((K:ℝ)^2)+(j:ℂ)^2) * z j t =
        (-rate K j) • z j t by simp [rate,Complex.real_smul],map_smul]
    rfl
  · rw [drive,← tsum_mul_left]
    apply tsum_congr
    intro p
    have e : -Complex.I * K * phase A p * (damp ((p:ℝ)^2) t * z (j-p) t) =
        ((K:ℝ) * heat A p t) • z (j-p) t := by
      simp only [phase,damp,heat,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_natCast]
      linear_combination -(K:ℂ) * A p * (Real.exp (-(p:ℝ)^2*t) : ℂ) * z (j-p) t * Complex.I_sq
    rw [e,map_smul,smul_eq_mul,mul_assoc,Int.cast_natCast]
    rfl

/-- Keep the horizontal datum fixed, and give the positive longitudinal
line the requested real launch coefficients on the finite band. -/
def start (hf : Band (phase A)) (hk : 0 < K) (J : ℕ) (initial : ℤ → ℝ) :=
  addKick (Band.shear hf) (sumState
    (fun i => Wave.harmonic (oblique hk 1 i) (initial i)) (Finset.Icc (-(J:ℤ)) J))

theorem start_vertical (hf : Band (phase A)) (hk : 0 < K) (J : ℕ) (initial : ℤ → ℝ) :
    Vertical ((start hf hk J initial).val - (Band.shear hf).val) := by
  rw [start,addKick,add_sub_cancel_left]
  exact sumState_vertical _ _ (fun _ => oblique_vertical _ _ _ _)

theorem start_global (hf : Band (phase A)) (hk : 0 < K) (J : ℕ) (initial : ℤ → ℝ) :
    0 < observable (start hf hk J initial) := by
  have plane : Planar (Band.shear hf).val := by
    rw [← hf.drift_zero]
    exact ⟨hf.drift_plane 0,hf.drift_flat 0⟩
  exact observable_pos_of_planar plane hf.shear_global (start_vertical hf hk J initial)

def line (K : ℕ) (x : State) := rows K 1 (PeriodicIVP.flow.value x)

theorem start_row (hf : Band (phase A)) (hk : 0 < K) (J : ℕ) (initial : ℤ → ℝ) (j : ℤ) :
    line K (start hf hk J initial) j 0 =
      if j.natAbs ≤ J then (initial j:ℂ) else 0 := by
  simp only [line,rows,PeriodicIVP.flow.initial,start,addKick,Pi.add_apply,PiLp.add_apply,
    Band.flat,zero_add,sumState_apply,oblique_row hk one_pos,Finset.sum_ite_eq,Finset.mem_Icc]
  split_ifs <;> first | rfl | omega

theorem start_current (hf : Band (phase A)) (hk : 0 < K) (J : ℕ) (initial : ℤ → ℝ) :
    Current (line K (start hf hk J initial))
      (fun p => -Complex.I * K * phase A p) ((K:ℝ)^2) :=
  Band.current_of_vertical hf (start_global hf hk J initial)
    (by rw [hf.drift_zero]; exact start_vertical hf hk J initial) K

/-- A real polynomial launch gives the basis required by the gap argument. -/
theorem basis (hf : Band (phase A)) (hk : 0 < K) (hT : 0 ≤ T) :
    Basis K (heat A) 0 T := by
  intro i
  let f (j : ℤ) : ℝ := if j = i then 1 else 0
  refine ⟨_,of_current (start_current hf hk i.natAbs f) hT Complex.reCLM,fun j => ?_⟩
  rw [start_row]
  by_cases h : j = i
  · simp [h,f]
  · simp [f,h]

/-- The whole complex Fourier line of this global coast coincides with
the prescribed real solution, at all dates of the comparison. -/
theorem Rows.realize (hv : Rows K (heat A) 0 T v)
    (hf : Band (phase A)) (hk : 0 < K) (hT : 0 ≤ T)
    (high : ∀ j : ℤ, J < j.natAbs → v j 0 = 0) :
    let x := start hf hk J (slice v 0)
    0 < observable x ∧ ∀ j, ∀ t ∈ Icc 0 T, line K x j t = (v j t:ℂ) := by
  intro x
  have hz := start_current hf hk J (slice v 0)
  have ha := heat_bound K hf T
  have init (j) : line K x j 0 = (v j 0:ℂ) := by
    rw [show x = start hf hk J (slice v 0) from rfl, start_row]
    split
    · rfl
    · rename_i h
      simp [high j (lt_of_not_ge h)]
  have re := of_current hz hT Complex.reCLM
  have im := of_current hz hT Complex.imCLM
  have startRe (j) : Complex.reCLM (line K x j 0) = v j 0 := by simp [init]
  have startIm (j) : Complex.imCLM (line K x j 0) = (0:ℝ) := by simp [init]
  refine ⟨start_global hf hk J _,fun j t ht => Complex.ext ?_ ?_⟩
  · exact re.unique hv ha startRe j t ht
  · have z : Rows K (heat A) 0 T 0 := by simpa using hv.smul 0
    exact im.unique z ha startIm j t ht

/-- Signed vertical measurements of the positive longitudinal line. -/
def profile (K : ℕ) (x : State) (j : ℤ) (t : ℝ) : ℝ := (line K x j t).re

theorem start_law (hf : Band (phase A)) (hk : 0 < K) (J : ℕ) (f : ℤ → ℝ) (hT : 0 ≤ T) :
    Rows K (heat A) 0 T (profile K (start hf hk J f)) :=
  of_current (start_current hf hk J f) hT Complex.reCLM

theorem start_real (hf : Band (phase A)) (hk : 0 < K) (J : ℕ) (f : ℤ → ℝ)
    (j : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    line K (start hf hk J f) j t = (profile K (start hf hk J f) j t : ℂ) := by
  have im := of_current (start_current hf hk J f) ht Complex.imCLM
  have z : Rows K (heat A) 0 t 0 := by simpa using im.smul 0
  refine Complex.ext ?_ ?_
  · rfl
  exact im.unique z (heat_bound K hf t) (fun i => by rw [start_row]; split <;> simp)
    j t (right_mem_Icc.mpr ht)

/-- The terminal reading and head are values on an actual global coast. -/
theorem prescribe_coast (hf : Band (phase A)) (hk : 0 < K) (hT : 0 ≤ T)
    {c : ℤ → ℝ} (hc : Summable c) (tail : UnboundedSupport c)
    (n : ℕ) (target : ℤ → ℝ) (value : ℝ) :
    ∃ J : ℕ, n ≤ J ∧ size K A < (J:ℝ) + 1/2 ∧ ∃ f : ℤ → ℝ,
      let x := start hf hk J f
      0 < observable x ∧
      (∀ j : ℤ, j.natAbs ≤ n → line K x j T = (target j:ℂ)) ∧
      read c (slice (profile K x) T) = value := by
  obtain ⟨J,nj,gap,v,hv,high,low,last⟩ :=
    prescribe (heat_bound K hf T) hT (basis hf hk hT) hc tail n target value
  obtain ⟨live,eq⟩ := hv.realize hf hk hT high
  have atT (j) := eq j T (right_mem_Icc.mpr hT)
  refine ⟨J,nj,gap,slice v 0,live,fun j hj => by rw [atT,low j hj],?_⟩
  have same : slice (profile K (start hf hk J (slice v 0))) T = slice v T := by
    funext j
    simp [slice,profile,atT]
  rwa [same]

/-- A larger band covering both launch supports distinguishes the actual
motions at every nonnegative date, including dates after the reading. -/
theorem detect_coasts (hf : Band (phase A)) (hk : 0 < K)
    {J₁ J₂ n : ℕ} (j₁ : J₁ ≤ n) (j₂ : J₂ ≤ n) (gap : size K A < (n:ℝ)+1/2)
    {f g c : ℤ → ℝ} (hT : 0 ≤ T)
    (different : read c (slice (profile K (start hf hk J₁ f)) T) ≠
      read c (slice (profile K (start hf hk J₂ g)) T))
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ j : ℤ, j.natAbs ≤ n ∧
      profile K (start hf hk J₁ f) j t ≠ profile K (start hf hk J₂ g) j t := by
  have pos := ht.trans (le_max_left t T)
  apply (start_law hf hk J₁ f pos).detect (start_law hf hk J₂ g pos)
    (heat_bound K hf _) gap _ ⟨hT,le_max_right _ _⟩ different ⟨ht,le_max_left _ _⟩
  intro j hj
  simp [profile,start_row,not_le.mpr (j₁.trans_lt hj),not_le.mpr (j₂.trans_lt hj)]

end
end APulso.ShearBand
