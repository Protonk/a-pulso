import APulso.Arc
import APulso.Incoming
import APulso.ReturnSquares

/-! At a fixed output k, a finite sum of ordered interactions has a right
derivative along a forced arc. Each interaction decays at the sum of its
two heat rates and receives a correction from the two moving factors.
The factors follow the full equation, even when we keep just one pair. -/

namespace APulso.FourierProducts
open APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure Set
open scoped InnerProductSpace
noncomputable section

private def project (k : Lattice) : CVec →L[ℂ] CVec :=
  LinearMap.toContinuousLinearMap
    { toFun := projection k
      map_add' := by intros; simp [projection, inner_add_right, add_div, add_smul]; abel
      map_smul' := by
        intros
        simp [projection, inner_smul_right, smul_sub, smul_smul, mul_div_assoc] }

/-- The transporting coefficient acts through its component along q. -/
def factor (q : Lattice) : CVec →L[ℂ] ℂ := -Complex.I • innerSL ℂ (freq q)

/-- The first slot transports the second. Project the result at k. -/
def interaction (k q : Lattice) : CVec →L[ℝ] CVec →L[ℝ] CVec :=
  ((factor q).restrictScalars ℝ).smulRight ((project k).restrictScalars ℝ)

theorem incoming_eq (u : State) (k q : Lattice) :
    incoming u k q = interaction k q (u.val (k-q)) (u.val q) := by
  rw [incoming, advectTerm, sub_sub_cancel]
  change project k ((factor q (u.val (k-q))) • u.val q) = _
  exact map_smul _ _ _

def incomingDecay (k q : Lattice) := length (k-q)^2 + length q^2

/-- The two orders of any one pair lie in the same rate class. -/
theorem reversed (k q : Lattice) : incomingDecay k (k-q) = incomingDecay k q := by
  simp [incomingDecay, add_comm]

/-- The part of the velocity of each factor left after removing heat decay. -/
def drive (u : State) (g : Coeffs) := bilinear u.val u.val + g

def correction (u : State) (g : Coeffs) (k q : Lattice) : CVec :=
  interaction k q (u.val (k-q)) (drive u g q) +
    interaction k q (drive u g (k-q)) (u.val q)

variable {v : ℝ → State} {f : ℝ → Coeffs} {L U t : ℝ}

/-- Apply the two row equations before summing any interactions. No
time derivative of the forcing or of the infinite convolution enters. -/
theorem incoming_rate (h : Arc v f L U) (ht : t ∈ Ico L U) (k q : Lattice) :
    HasDerivWithinAt (fun s => incoming (v s) k q)
      (correction (v t) (f t) k q - incomingDecay k q • incoming (v t) k q)
      (Ici t) t := by
  simp only [incoming_eq]
  apply ((interaction k q).hasDerivWithinAt_of_bilinear
    (h.equation t ht (k-q)) (h.equation t ht q)).congr_deriv
  simp only [correction, drive, vectorField, PeriodicStability.laplacian,
    one_smul, Pi.add_apply, map_add, map_smul, add_apply, smul_apply, incomingDecay]
  module

def pairTransfer (v : ℝ → State) (k : Lattice) (S : Finset Lattice) (s : ℝ) : CVec :=
  ∑ q ∈ S, incoming (v s) k q

def pairCorrection (v : ℝ → State) (f : ℝ → Coeffs) (k : Lattice) (S : Finset Lattice)
    (s : ℝ) : CVec :=
  ∑ q ∈ S, correction (v s) (f s) k q

/-- Write the finite sum with a common damping μ. The rate differences
then contribute to the driving term. -/
def pairDrive (v : ℝ → State) (f : ℝ → Coeffs) (k : Lattice) (S : Finset Lattice)
    (μ s : ℝ) : CVec :=
  pairCorrection v f k S s + ∑ q ∈ S, (μ - incomingDecay k q) • incoming (v s) k q

theorem transfer_rate (h : Arc v f L U) (ht : t ∈ Ico L U) (k : Lattice)
    (S : Finset Lattice) (μ : ℝ) :
    HasDerivWithinAt (pairTransfer v k S)
      (pairDrive v f k S μ t - μ • pairTransfer v k S t) (Ici t) t := by
  apply (HasDerivWithinAt.fun_sum (u := S)
    (A := fun q s => incoming (v s) k q)
    (A' := fun q => correction (v t) (f t) k q - incomingDecay k q • incoming (v t) k q)
    (fun q _ => incoming_rate h ht k q)).congr_deriv
  rw [pairDrive, pairCorrection, pairTransfer, Finset.smul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by module

theorem weighted (h : Arc v f L U) (ht : t ∈ Ico L U) (k : Lattice)
    (S : Finset Lattice) (b : ℝ) :
    derivWithin (pairTransfer v k S) (Ici t) t + b • pairTransfer v k S t -
      pairCorrection v f k S t =
    ∑ q ∈ S, (b - incomingDecay k q) • incoming (v t) k q := by
  rw [(transfer_rate h ht k S b).derivWithin (uniqueDiffWithinAt_Ici t),
    sub_add_cancel, pairDrive, add_sub_cancel_left]

private theorem shift_class (k : Lattice) {S : Finset Lattice} {a : ℝ}
    (ha : ∀ q ∈ S, incomingDecay k q = a) (μ : ℝ) :
    (∑ q ∈ S, (μ - incomingDecay k q) • incoming (v t) k q) =
      (μ - a) • pairTransfer v k S t := by
  rw [pairTransfer, Finset.smul_sum]
  exact Finset.sum_congr rfl fun q hq => by rw [ha q hq]

theorem pairDrive_of_same_rate (k : Lattice) {S : Finset Lattice} {a : ℝ}
    (ha : ∀ q ∈ S, incomingDecay k q = a) :
    pairDrive v f k S a = pairCorrection v f k S := by
  funext s
  rw [pairDrive, shift_class k ha, sub_self, zero_smul, add_zero]

/-- Inside one class the derivative supplies just the same damped sum
and the sum of the corrections, including at a cancellation. -/
theorem same_rate (h : Arc v f L U) (ht : t ∈ Ico L U) (k : Lattice)
    {S : Finset Lattice} {a : ℝ} (ha : ∀ q ∈ S, incomingDecay k q = a) :
    HasDerivWithinAt (pairTransfer v k S)
      (pairCorrection v f k S t - a • pairTransfer v k S t) (Ici t) t := by
  rw [← pairDrive_of_same_rate k ha]
  exact transfer_rate h ht k S a

theorem gap (h : Arc v f L U) (ht : t ∈ Ico L U) (k : Lattice)
    {A B : Finset Lattice} (disj : Disjoint A B)
    {a b : ℝ} (ha : ∀ q ∈ A, incomingDecay k q = a)
    (hb : ∀ q ∈ B, incomingDecay k q = b) :
    derivWithin (pairTransfer v k (A ∪ B)) (Ici t) t + b • pairTransfer v k (A ∪ B) t -
      pairCorrection v f k (A ∪ B) t =
    (b - a) • pairTransfer v k A t := by
  rw [weighted h ht k _ b, Finset.sum_union disj, shift_class k ha, shift_class k hb,
    sub_self, zero_smul, add_zero]

/-- Given the summed correction, the total and its rate separate two
classes of different rates. Interchange the classes for the other sum. -/
theorem separate (h : Arc v f L U) (ht : t ∈ Ico L U) (k : Lattice)
    {A B : Finset Lattice} (disj : Disjoint A B)
    {a b : ℝ} (ha : ∀ q ∈ A, incomingDecay k q = a)
    (hb : ∀ q ∈ B, incomingDecay k q = b) (hne : b ≠ a) :
    pairTransfer v k A t = (b - a)⁻¹ •
      (derivWithin (pairTransfer v k (A ∪ B)) (Ici t) t + b • pairTransfer v k (A ∪ B) t -
       pairCorrection v f k (A ∪ B) t) := by
  rw [gap h ht k disj ha hb, inv_smul_smul₀ (sub_ne_zero.mpr hne)]

/-! ### Integrating the finite sum -/

private theorem row_cont (h : Arc v f L U) (q : Lattice) :
    ContinuousOn (fun s => (v s).val q) (Icc L U) := by
  let get := (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 q).comp PeriodicL2.unweight
  apply (get.continuous.comp_continuousOn h.regular).congr
  intro s _
  exact (PeriodicL2.unweight_modes (E := hilbert3 (v s))
    (v s).property.1.1 (fun _ => rfl) q).symm

private theorem drive_cont (h : Arc v f L U) (q : Lattice)
    (cf : ContinuousOn (fun s => f s q) (Icc L U)) :
    ContinuousOn (fun s => drive (v s) (f s) q) (Icc L U) := by
  have cm : ContinuousOn (fun s => mild (v s)) (Icc L U) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr h.regular
  have c := (MildEquation.continuous_force q).comp_continuousOn cm
  refine ContinuousOn.add ?_ cf
  apply ((continuousOn_const (c := (length q^3)⁻¹)).fun_smul c).congr
  intro s _
  simp only [Function.comp_apply, MildEquation.force_mode, raw_mild, PeriodicStability.weighted]
  by_cases hq : q = 0
  · simp [hq, (nonlinear_legal (v s)).1]
  exact (inv_smul_smul₀ (pow_ne_zero 3 (zero_lt_one.trans_le (frequency_gap hq)).ne') _).symm

theorem incoming_cont (h : Arc v f L U) (k q : Lattice) :
    ContinuousOn (fun s => incoming (v s) k q) (Icc L U) := by
  simp_rw [incoming_eq]
  exact ((interaction k q).continuous.comp_continuousOn (row_cont h (k-q))).clm_apply
    (row_cont h q)

theorem transfer_cont (h : Arc v f L U) (k : Lattice) (S : Finset Lattice) :
    ContinuousOn (pairTransfer v k S) (Icc L U) :=
  continuousOn_finsetSum _ fun q _ => incoming_cont h k q

theorem pairDrive_cont (h : Arc v f L U)
    (cf : ∀ q, ContinuousOn (fun s => f s q) (Icc L U))
    (k : Lattice) (S : Finset Lattice) (μ : ℝ) :
    ContinuousOn (pairDrive v f k S μ) (Icc L U) := by
  refine ContinuousOn.add (continuousOn_finsetSum _ ?_) (continuousOn_finsetSum _ ?_)
  · intro q _
    have c := (interaction k q).continuous
    exact ((c.comp_continuousOn (row_cont h (k-q))).clm_apply (drive_cont h q (cf q))).add
      ((c.comp_continuousOn (drive_cont h (k-q) (cf _))).clm_apply (row_cont h q))
  · exact fun q _ => continuousOn_const.fun_smul (incoming_cont h k q)

/-- Sum the scalar identity in a real orthonormal basis. This also
covers complex Fourier coefficients viewed as real vectors. -/
theorem damped_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {μ : ℝ} {z F : ℝ → E} (ord : L ≤ U)
    (cz : ContinuousOn z (Icc L U)) (cF : ContinuousOn F (Icc L U))
    (law : ∀ s ∈ Ioo L U, HasDerivWithinAt z (F s - μ • z s) (Ici s) s) :
    (∫ s in L..U, ‖F s‖^2) + μ * ‖z L‖^2 =
      (∫ s in L..U, ‖F s - μ • z s‖^2) + μ^2 * (∫ s in L..U, ‖z s‖^2) +
        μ * ‖z U‖^2 := by
  let e := stdOrthonormalBasis ℝ E
  have integral (w : ℝ → E) (cw : ContinuousOn w (Icc L U)) :
      (∫ s in L..U, ‖w s‖^2) = ∑ i, ∫ s in L..U, (inner ℝ (e i) (w s))^2 := by
    simp_rw [← e.sum_sq_inner_right]
    exact intervalIntegral.integral_finsetSum fun i _ =>
      (((continuousOn_const (c := e i)).inner (𝕜 := ℝ) cw).pow 2).intervalIntegrable_of_Icc ord
  rw [integral F cF, integral (fun s => F s - μ • z s) (cF.sub (continuousOn_const.smul cz)),
    integral z cz, ← e.sum_sq_inner_right (z L), ← e.sum_sq_inner_right (z U),
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let ℓ := innerSL ℝ (e i)
  have pulse := Agreement.damped_square (μ := μ) ord (ℓ.continuous.comp_continuousOn cz)
    (ℓ.continuous.comp_continuousOn cF) (fun s hs => by
      simpa only [Function.comp_apply, map_sub, map_smul, smul_eq_mul] using
        ℓ.hasFDerivAt.comp_hasDerivWithinAt s (law s hs))
  simpa only [Function.comp_apply, ℓ, innerSL_apply_apply, inner_sub_right,
    real_inner_smul_right] using pulse

/-- A common damping works for every finite selection of ordered pairs.
Only the correction uses the rest of the arc. -/
theorem transfer_square (h : Arc v f L U) (ord : L ≤ U)
    (cf : ∀ q, ContinuousOn (fun s => f s q) (Icc L U))
    (k : Lattice) (S : Finset Lattice) (μ : ℝ) :
    let T := pairTransfer v k S
    let G := pairDrive v f k S μ
    (∫ s in L..U, ‖G s‖^2) + μ * ‖T L‖^2 =
      (∫ s in L..U, ‖G s - μ • T s‖^2) + μ^2 * (∫ s in L..U, ‖T s‖^2) +
        μ * ‖T U‖^2 :=
  damped_norm_sq ord (transfer_cont h k S) (pairDrive_cont h cf k S μ)
    fun _ hs => transfer_rate h ⟨hs.1.le, hs.2⟩ k S μ

/-- At a single rate the integral involves the squared norm of the
summed correction. Individual interactions may cancel in this sum. -/
theorem same_rate_square (h : Arc v f L U) (ord : L ≤ U)
    (cf : ∀ q, ContinuousOn (fun s => f s q) (Icc L U))
    (k : Lattice) {S : Finset Lattice} {a : ℝ}
    (ha : ∀ q ∈ S, incomingDecay k q = a) :
    let T := pairTransfer v k S
    let C := pairCorrection v f k S
    (∫ s in L..U, ‖C s‖^2) + a * ‖T L‖^2 =
      (∫ s in L..U, ‖C s - a • T s‖^2) + a^2 * (∫ s in L..U, ‖T s‖^2) +
        a * ‖T U‖^2 := by
  simpa only [pairDrive_of_same_rate k ha] using transfer_square h ord cf k S a

/-- Split the correction between two classes. Multiplying each class
by half the gap before shifting avoids dividing by the gap. At equal
rates only the squared norm of the summed correction remains. -/
theorem two_rates_square (h : Arc v f L U) (ord : L ≤ U)
    (cf : ∀ q, ContinuousOn (fun s => f s q) (Icc L U))
    (k : Lattice) {A B : Finset Lattice} (disj : Disjoint A B)
    {a b : ℝ} (ha : ∀ q ∈ A, incomingDecay k q = a)
    (hb : ∀ q ∈ B, incomingDecay k q = b) :
    let μ := (a+b)/2
    let δ := (b-a)/2
    let T := pairTransfer v k (A ∪ B)
    let C := pairCorrection v f k (A ∪ B)
    let G s := C s + δ • (pairTransfer v k A s - pairTransfer v k B s)
    let P s := δ • pairTransfer v k A s + ((1:ℝ)/2) • C s
    let R s := δ • pairTransfer v k B s - ((1:ℝ)/2) • C s
    2 * (∫ s in L..U, ‖P s‖^2 + ‖R s‖^2) + μ * ‖T L‖^2 =
      (∫ s in L..U, ‖G s - μ • T s‖^2) + (μ^2 + δ^2) * (∫ s in L..U, ‖T s‖^2) +
        μ * ‖T U‖^2 := by
  intro μ δ T C G P R
  have drive_eq : pairDrive v f k (A ∪ B) μ = G := by
    funext s
    rw [pairDrive, Finset.sum_union disj, shift_class k ha, shift_class k hb]
    unfold G C μ δ
    module
  have point (s) : 2 * (‖P s‖^2 + ‖R s‖^2) = δ^2 * ‖T s‖^2 + ‖G s‖^2 := by
    have add : P s + R s = δ • T s := by
      unfold P R T pairTransfer
      rw [Finset.sum_union disj]
      module
    have sub : P s - R s = G s := by unfold P R G; module
    rw [← parallelogram_law_with_norm ℝ, add, sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have balance := transfer_square h ord cf k (A ∪ B) μ
  have cG := pairDrive_cont h cf k (A ∪ B) μ
  rw [drive_eq] at balance cG
  have cT := transfer_cont h k (A ∪ B)
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [point]
  rw [intervalIntegral.integral_add (f := fun s => δ^2 * ‖T s‖^2) (g := fun s => ‖G s‖^2)
    (((cT.norm.pow 2).const_mul _).intervalIntegrable_of_Icc ord)
    ((cG.norm.pow 2).intervalIntegrable_of_Icc ord), intervalIntegral.integral_const_mul]
  linear_combination balance

/-! ### Reading one transported row -/

theorem projected (u : State) (k q : Lattice) (hn : factor q (u.val (k-q)) ≠ 0) :
    projection k (u.val q) = (factor q (u.val (k-q)))⁻¹ • incoming u k q := by
  rw [incoming_eq]
  exact (inv_smul_smul₀ hn (projection k (u.val q))).symm

/-- Transversality at q determines the discarded component along k
when q and k have nonzero inner product. -/
theorem full_row (u : State) (k q : Lattice) (hn : factor q (u.val (k-q)) ≠ 0)
    (hq : inner ℂ (freq q) (freq k) ≠ 0) :
    let w := (factor q (u.val (k-q)))⁻¹ • incoming u k q
    u.val q = w - (inner ℂ (freq q) w / inner ℂ (freq q) (freq k)) • freq k := by
  dsimp only
  rw [← projected u k q hn, projection, inner_sub_right, u.property.1.2.2, zero_sub,
    inner_smul_right, neg_div, mul_div_cancel_right₀ _ hq, neg_smul]
  abel

/-- At a nonzero output perpendicular to q, adding any multiple of k
to the transported vector preserves both transversality at q and the
observed interaction. This concerns one ordered pair. -/
theorem perpendicular (k q : Lattice) (hk : k ≠ 0) (hq : inner ℂ (freq q) (freq k) = 0)
    (x y : CVec) (hy : inner ℂ (freq q) y = 0) (z : ℂ) :
    inner ℂ (freq q) (y + z • freq k) = 0 ∧
      interaction k q x (y + z • freq k) = interaction k q x y := by
  have unit : project k (freq k) = 0 := by
    have size : ‖freq k‖ = length k := by
      simp [length, EuclideanSpace.norm_eq, vector, freq, Fin.sum_univ_three, Complex.norm_intCast]
    have hk' : (length k : ℂ) ≠ 0 := by
      exact_mod_cast (zero_lt_one.trans_le (frequency_gap hk)).ne'
    change projection k _ = 0
    rw [projection, inner_self_eq_norm_sq_to_K, size]
    simp [hk']
  constructor
  · simp [inner_add_right, inner_smul_right, hq, hy]
  · change factor q x • project k (y + z • freq k) = factor q x • project k y
    rw [map_add, map_smul, unit, smul_zero, add_zero]

end
end APulso.FourierProducts
