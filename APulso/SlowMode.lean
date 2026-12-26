import APulso.VerticalReading
import Toromi.FlowEnergy

/-! The slowest unforced Fourier modes have an energy certificate for
their direction. Both endpoints must be attained on the same coast. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Toromi.PeriodicL2 Set Real
noncomputable section

/-- Squared normalized L² norm. There is no factor of one half. -/
def energy (v : State) := FixedReceiver.l2 v.val ^ 2

theorem energy_nn (v : State) : 0 ≤ energy v := sq_nonneg _

/-- Any real measurement of norm at most one on a first-shell row. -/
structure SlowMode where
  k : Lattice
  unit : length k = 1
  read : CVec →L[ℝ] ℝ
  bound : ∀ z, |read z| ≤ ‖z‖

namespace SlowMode
variable {x : State} {s t : ℝ}

def sample (q : SlowMode) (v : State) := q.read (v.val q.k)
def signal (q : SlowMode) (x : State) (t : ℝ) := q.sample (PeriodicIVP.flow.value x t)
def stock (x : State) (t : ℝ) := energy (PeriodicIVP.flow.value x t)

private theorem l2 (v : State) : energy v = ∑' p, ‖v.val p‖^2 :=
  Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)

theorem loss (v : State) : energy v ≤ sizeAt 1 v.val ^ 2 := by
  have h : Summable (fun p => ‖v.val p‖^2) := by
    simpa [regular,profile] using lower_order v.property.1.1 (by decide : 0 ≤ 5) v.property.2
  rw [l2,sizeAt,totalSize,Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))]
  refine h.tsum_le_tsum ?_ (lower_order v.property.1.1 (by decide) v.property.2)
  intro p
  by_cases hp : p = 0
  · simp [hp,v.property.1.1,profile]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (le_mul_of_one_le_left (norm_nonneg _) (by simpa using frequency_gap hp)) _

theorem feedback (q : SlowMode) (v : State) :
    |q.read (bilinear v.val v.val q.k)| ≤ energy v := by
  have h := lower_order v.property.1.1 (by decide : 0 ≤ 5) v.property.2
  have a : Summable (fun p => ‖v.val p‖^2) := by simpa [regular,profile] using h
  have b : Summable (fun p => ‖v.val (q.k-p)‖^2) := (Equiv.subLeft q.k).summable_iff.mpr a
  have c (p : Lattice) : ‖v.val p‖ * ‖v.val (q.k-p)‖ ≤
      (‖v.val p‖^2 + ‖v.val (q.k-p)‖^2) * (1/2) := by
    nlinarith [sq_nonneg (‖v.val p‖ - ‖v.val (q.k-p)‖)]
  have d := (a.add b).mul_right (1/2)
  have sum := Summable.of_nonneg_of_le (fun _ => by positivity) c d
  apply ((q.bound _).trans (LocalH3.pointwise h h v.property.1.2.2 _)).trans
  rw [q.unit,one_mul,l2]
  apply (sum.tsum_le_tsum c d).trans_eq
  have e : (∑' p, ‖v.val (q.k - p)‖^2) = ∑' p, ‖v.val p‖^2 :=
    (Equiv.subLeft q.k).tsum_eq (fun p => ‖v.val p‖^2)
  rw [tsum_mul_right,a.tsum_add b,e]
  ring

private theorem decrease {f d : ℝ → ℝ} (st : s ≤ t)
    (c : ContinuousOn f (Icc s t))
    (h : ∀ r ∈ Ico s t, HasDerivWithinAt f (d r) (Ici r) r)
    (le : ∀ r ∈ Ico s t, d r ≤ 0) : f t ≤ f s :=
  image_le_of_deriv_right_le_deriv_boundary c h
    (B := fun _ => f s) (B' := fun _ => 0) le_rfl continuousOn_const
    (fun r _ => (hasDerivAt_const r _).hasDerivWithinAt) le (right_mem_Icc.mpr st)

private theorem stock_cont (live : t ∈ (flowPrefix x).attained) :
    ContinuousOn (stock x) (Icc 0 t) := by
  have e (v : State) : ‖unweight (hilbert3 v)‖^2 = energy v :=
    congrArg (· ^ 2) (unweight_norm v.property.1.1 (fun _ => rfl))
  exact ((unweight.continuous.comp_continuousOn (Arc.of_coast live).regular).norm.pow 2).congr
    fun _ _ => (e _).symm

private theorem stock_rate (live : t ∈ (flowPrefix x).attained) {r : ℝ} (hr : r ∈ Ico 0 t) :
    HasDerivWithinAt (stock x) (-2 * sizeAt 1 (PeriodicIVP.flow.value x r).val ^ 2) (Ici r) r :=
  FlowEnergy.kinetic_derivative x hr.1 (fun _ h => hr.2.trans (live.2 _ h))

theorem energy_decay (live : t ∈ (flowPrefix x).attained) (hs : 0 ≤ s) (st : s ≤ t) :
    exp (2*t) * stock x t ≤ exp (2*s) * stock x s := by
  apply decrease st (f := fun r => exp (2*r) * stock x r)
    (d := fun r => exp (2*r) * (2*stock x r - 2*sizeAt 1 (PeriodicIVP.flow.value x r).val ^ 2))
    (ContinuousOn.mul (by fun_prop) ((stock_cont live).mono (Icc_subset_Icc_left hs)))
  · intro r hr
    apply (((hasDerivAt_id' r).const_mul 2).exp.hasDerivWithinAt.mul
      (stock_rate live ⟨hs.trans hr.1,hr.2⟩)).congr_deriv
    ring
  intro r _
  exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    (sub_nonpos.mpr (mul_le_mul_of_nonneg_left (loss _) (by norm_num)))

theorem signal_cont (q : SlowMode) (live : t ∈ (flowPrefix x).attained) :
    ContinuousOn (q.signal x) (Icc 0 t) := by
  let get := (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 q.k).comp unweight
  refine ((q.read.comp get).continuous.comp_continuousOn (Arc.of_coast live).regular).congr ?_
  intro r _
  let v := PeriodicIVP.flow.value x r
  exact congrArg q.read (unweight_modes (E := hilbert3 v) v.property.1.1
    (fun _ => rfl) q.k).symm

theorem signal_rate (q : SlowMode) (live : t ∈ (flowPrefix x).attained)
    {r : ℝ} (hr : r ∈ Ico 0 t) :
    let v := PeriodicIVP.flow.value x r
    HasDerivWithinAt (q.signal x)
      (-q.signal x r + q.read (bilinear v.val v.val q.k)) (Ici r) r := by
  apply (q.read.hasFDerivAt.comp_hasDerivWithinAt r
    ((Arc.of_coast live).equation r hr q.k)).congr_deriv
  simp [vectorField,PeriodicStability.laplacian,q.unit,signal,sample]

def center (q : SlowMode) (x : State) (t : ℝ) := exp t * q.signal x t
def radius (x : State) (t : ℝ) := exp t * stock x t

theorem upper (q : SlowMode) (live : t ∈ (flowPrefix x).attained)
    (hs : 0 ≤ s) (st : s ≤ t) :
    q.center x t + radius x t ≤ q.center x s + radius x s := by
  simp only [center,radius,← mul_add]
  let u := PeriodicIVP.flow.value x
  apply decrease st (f := fun r => exp r * (q.signal x r + stock x r))
    (d := fun r => exp r * (q.read (bilinear (u r).val (u r).val q.k) +
      stock x r - 2 * sizeAt 1 (u r).val ^ 2))
    (ContinuousOn.mul (by fun_prop)
      (((q.signal_cont live).add (stock_cont live)).mono (Icc_subset_Icc_left hs)))
  · intro r hr
    have mem : r ∈ Ico 0 t := ⟨hs.trans hr.1,hr.2⟩
    apply ((Real.hasDerivAt_exp r).hasDerivWithinAt.mul
      ((q.signal_rate live mem).add (stock_rate live mem))).congr_deriv
    unfold u
    rw [Pi.add_apply]
    ring
  intro r _
  apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
  change q.read _ + energy (u r) - 2 * _ ≤ 0
  linarith only [(abs_le.mp (q.feedback (u r))).2,loss (u r)]

def opposite (q : SlowMode) : SlowMode :=
  ⟨q.k,q.unit,-q.read,fun v => by simpa using q.bound v⟩

theorem lower (q : SlowMode) (live : t ∈ (flowPrefix x).attained)
    (hs : 0 ≤ s) (st : s ≤ t) :
    q.center x s - radius x s ≤ q.center x t - radius x t := by
  have eq (r : ℝ) : q.opposite.center x r = -q.center x r := by
    simp [opposite,center,signal,sample]
  have h := q.opposite.upper live hs st
  rw [eq,eq] at h
  linarith only [h]

end SlowMode
end
end APulso
