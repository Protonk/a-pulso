import APulso.ShearBand
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Prescribe a finite terminal band and one additional linear reading.
The extra reading must still depend on some rows outside every finite
band. A finite launch suffices, with no bound imposed on its amplitude. -/

namespace APulso.ShearBand
open Set Real
noncomputable section

/-- Each single vertical row can be used as initial data. -/
def Basis (N : ℤ) (a : Line) (s T : ℝ) : Prop :=
  ∀ i : ℤ, ∃ v, Rows N a s T v ∧ ∀ j, v j s = if j = i then 1 else 0

/-- Dependence on some coefficient beyond any proposed finite cutoff. -/
def UnboundedSupport (c : ℤ → ℝ) : Prop :=
  ∀ n : ℕ, ∃ i : ℤ, n < i.natAbs ∧ c i ≠ 0

variable {N : ℤ} {a u v : Line} {s T B t : ℝ} {n : ℕ} {c : ℤ → ℝ}

private abbrev Index (n : ℕ) := ↥(Finset.Icc (-(n:ℤ)) (n:ℤ))

private theorem inside (n : ℕ) (j : ℤ) :
    j ∈ Finset.Icc (-(n:ℤ)) (n:ℤ) ↔ j.natAbs ≤ n := by
  rw [Finset.mem_Icc]
  omega

/-- Start and finish on the same finite set of indices for the projected
map. The actual solution may have a nonzero tail at the terminal date. -/
theorem prescribe_low (ha : Bound N a s T B) (st : s ≤ T) (supply : Basis N a s T)
    (gap : B < (n:ℝ) + 1/2) (target : ℤ → ℝ) :
    ∃ v, Rows N a s T v ∧ (∀ j : ℤ, n < j.natAbs → v j s = 0) ∧
      ∀ j : ℤ, j.natAbs ≤ n → v j T = target j := by
  classical
  choose f hf init using supply
  let z (x : Index n → ℝ) := ∑ i : Index n, x i • f i.val
  have law (x) : Rows N a s T (z x) :=
    Rows.sum ha _ (fun i : Index n => (hf i.val).smul (x i)) Finset.univ
  have start (x) (j : Index n) : z x j.val s = x j := by
    simp only [z,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,init]
    refine (Finset.sum_congr rfl (g := fun i => if j = i then x i else 0) ?_).trans
      (Fintype.sum_ite_eq j x)
    intro i _
    simp
  have high (x) (j : ℤ) (hj : n < j.natAbs) : z x j s = 0 := by
    simp only [z,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,init]
    refine Finset.sum_eq_zero fun i _ => ?_
    have ne : j ≠ i.val := fun e => hj.not_ge (e.symm ▸ (inside _ _).mp i.property)
    simp [ne]
  let P : (Index n → ℝ) →ₗ[ℝ] (Index n → ℝ) :=
    { toFun := fun x i => z x i.val T
      map_add' := by
        intro x y
        funext j
        simp [z,add_smul,Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        funext j
        simp [z,mul_assoc,Finset.mul_sum] }
  have inj : Function.Injective P := by
    intro x y eq
    have lo (j : ℤ) (hj : j.natAbs ≤ n) : z x j T = z y j T :=
      congrFun eq (⟨j,(inside n j).mpr hj⟩ : Index n)
    have same := (law x).low_injective (law y) ha gap
      (fun i hi => (high x i hi).trans (high y i hi).symm) lo
    funext i
    exact (start x i).symm.trans ((same i.val s (left_mem_Icc.mpr st)).trans (start y i))
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective inj (fun j => target j.val)
  exact ⟨z x,law x,high x,fun j hj => congrFun hx (⟨j,(inside _ _).mpr hj⟩ : Index n)⟩

/-- The same launches approximate an arbitrary profile tending to zero.
The statement uses only the uniform tail test for membership in c₀. -/
theorem approximate (ha : Bound N a s T B) (st : s ≤ T) (supply : Basis N a s T)
    (target : ℤ → ℝ) (vanish : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ,
      ∀ j : ℤ, n < j.natAbs → |target j| ≤ ε)
    (n : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∃ J : ℕ, n ≤ J ∧ B < (J:ℝ) + 1/2 ∧ ∃ v, Rows N a s T v ∧
      (∀ j : ℤ, J < j.natAbs → v j s = 0) ∧
      (∀ j : ℤ, j.natAbs ≤ J → v j T = target j) ∧
      ∀ j, |v j T - target j| ≤ ε := by
  obtain ⟨r,small⟩ := vanish (ε/2) (by positivity)
  let U := ε/2 + ∑ i ∈ Finset.Icc (-(r:ℤ)) r, |target i|
  have cap (j : ℤ) : |target j| ≤ U := by
    rcases le_or_gt j.natAbs r with le|gt
    · exact (Finset.single_le_sum (f := fun i => |target i|) (fun _ _ => abs_nonneg _)
        ((inside r j).mpr le)).trans (le_add_of_nonneg_left (by positivity))
    · exact (small j gt).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
  obtain ⟨J,hJ⟩ := exists_nat_gt (max (max (n:ℝ) (r:ℝ)) (max B (B*U/(ε/2))))
  obtain ⟨left,right⟩ := max_lt_iff.mp hJ
  obtain ⟨nj,rj⟩ := max_lt_iff.mp left
  obtain ⟨bj,big⟩ := max_lt_iff.mp right
  have gap : B < (J:ℝ) + 1/2 := by linarith
  obtain ⟨v,hv,high,low⟩ := prescribe_low ha st supply gap target
  refine ⟨J,by exact_mod_cast nj.le,gap,v,hv,high,low,fun j => ?_⟩
  rcases le_or_gt j.natAbs J with le|gt
  · simpa [low j le] using pos.le
  have hi := hv.high_terminal ha st gap high (fun k hk => (low k hk).symm ▸ cap k) j gt
  have cost : B*U / ((J:ℝ)+1/2) ≤ ε/2 := by
    rw [div_le_iff₀' (by positivity)]
    exact (div_le_iff₀ (by positivity : 0 < ε/2)).mp (by linarith only [big])
  have endpt := small j (lt_trans (show r < J by exact_mod_cast rj) gt)
  exact (abs_sub _ _).trans ((add_le_add (hi.trans cost) endpt).trans_eq (add_halves _))

private theorem read_sub {f g : ℤ → ℝ} {M L : ℝ} (hc : Summable c)
    (hf : ∀ j, |f j| ≤ M) (hg : ∀ j, |g j| ≤ L) :
    read c (f - g) = read c f - read c g := by
  simp only [read, Pi.sub_apply, mul_sub]
  exact (read_summable hc hf).tsum_sub (read_summable hc hg)

/-- The finite head can be zero while a given summable reading is exactly
one. Pick a nonzero coefficient beyond the head, approximate that point
mass closely enough for the reading to survive, then rescale. -/
theorem invisible (ha : Bound N a s T B) (st : s ≤ T) (supply : Basis N a s T)
    (hc : Summable c) (tail : UnboundedSupport c) (n : ℕ) :
    ∃ J : ℕ, n ≤ J ∧ B < (J:ℝ) + 1/2 ∧ ∃ v, Rows N a s T v ∧
      (∀ j : ℤ, J < j.natAbs → v j s = 0) ∧
      (∀ j : ℤ, j.natAbs ≤ n → v j T = 0) ∧ read c (slice v T) = 1 := by
  obtain ⟨i,hi,ne⟩ := tail n
  let target (j : ℤ) : ℝ := if j = i then 1 else 0
  have away (j : ℤ) (hj : j ≠ i) : target j = 0 := by simp [target,hj]
  have vanish (ε : ℝ) (pos : 0 < ε) :
      ∃ r : ℕ, ∀ j : ℤ, r < j.natAbs → |target j| ≤ ε := by
    refine ⟨i.natAbs,fun j hj => ?_⟩
    simpa [away j (by omega)] using pos.le
  have cap (j) : |target j| ≤ 1 := by unfold target; split <;> simp
  let C := ∑' j, |c j|
  have nn : 0 ≤ C := tsum_nonneg fun _ => abs_nonneg _
  let ε := |c i| / (C+1)
  have ep : 0 < ε := div_pos (abs_pos.mpr ne) (by positivity)
  obtain ⟨J,nj,gap,v,hv,high,low,close⟩ := approximate ha st supply target vanish n ep
  have nz : read c (slice v T) ≠ 0 := by
    intro zero
    obtain ⟨M,bound⟩ := hv.bounded
    have cost := read_bound hc (v := slice v T - target) (M := ε) close
    have initial : read c target = c i := by
      rw [read,tsum_eq_single i (fun j hj => by rw [away j hj,mul_zero])]
      simp [target]
    rw [read_sub (f := slice v T) hc (fun j => bound j T (right_mem_Icc.mpr st)) cap,zero,initial,
      zero_sub,abs_neg] at cost
    have lt : C * ε < |c i| := by
      calc
        _ < (C+1)*ε := mul_lt_mul_of_pos_right (lt_add_one _) ep
        _ = _ := mul_div_cancel₀ _ (by positivity : C+1 ≠ 0)
    exact lt.not_ge cost
  let r := (read c (slice v T))⁻¹
  refine ⟨J,nj,gap,r • v,hv.smul r,?_,?_,?_⟩
  · intro j hj
    simp [high j hj]
  · intro j hj
    simp [low j (hj.trans nj),away j (by omega)]
  · change read c (r • slice v T) = 1
    rw [read_smul]
    exact inv_mul_cancel₀ nz

/-- Prescribe a whole finite head and the additional reading in one launch.
The invisible solution corrects any error made in the reading by the
solution used for the head. -/
theorem prescribe (ha : Bound N a s T B) (st : s ≤ T) (supply : Basis N a s T)
    (hc : Summable c) (tail : UnboundedSupport c) (n : ℕ) (target : ℤ → ℝ) (value : ℝ) :
    ∃ J : ℕ, n ≤ J ∧ B < (J:ℝ) + 1/2 ∧ ∃ v, Rows N a s T v ∧
      (∀ j : ℤ, J < j.natAbs → v j s = 0) ∧
      (∀ j : ℤ, j.natAbs ≤ n → v j T = target j) ∧ read c (slice v T) = value := by
  obtain ⟨J,nj,gap,q,hq,high,low,unit⟩ := invisible ha st supply hc tail n
  obtain ⟨p,hp,start,last⟩ := prescribe_low ha st supply gap target
  let r := value - read c (slice p T)
  refine ⟨J,nj,gap,p + r • q,hp.add (hq.smul r) ha,?_,?_,?_⟩
  · intro j hj
    simp [start j hj,high j hj]
  · intro j hj
    simp [last j (hj.trans nj),low j hj]
  · obtain ⟨M,cp⟩ := hp.bounded
    obtain ⟨L,cq⟩ := (hq.smul r).bounded
    change read c (slice p T + r • slice q T) = _
    have ct := right_mem_Icc.mpr st
    rw [read_add (v := slice p T) (w := r • slice q T) hc
      (fun j => cp j T ct) (fun j => cq j T ct),read_smul,unit]
    unfold r
    ring

/-- At any earlier or later date on the interval, the larger band that
contains the launch distinguishes any two solutions with the same high
initial rows but different readings. -/
theorem Rows.detect (hu : Rows N a s T u) (hv : Rows N a s T v)
    (ha : Bound N a s T B) (gap : B < (n:ℝ) + 1/2)
    (high : ∀ j : ℤ, n < j.natAbs → u j s = v j s)
    {r : ℝ} (hr : r ∈ Icc s T) (different : read c (slice u r) ≠ read c (slice v r))
    (ht : t ∈ Icc s T) : ∃ j : ℤ, j.natAbs ≤ n ∧ u j t ≠ v j t := by
  have sub : Icc s t ⊆ Icc s T := Icc_subset_Icc_right ht.2
  have hsub : Bound N a s t B :=
    ⟨fun x hx => ha.summable x (sub hx),fun x hx => ha.cap x (sub hx)⟩
  have restrict (w : Line) (h : Rows N a s T w) : Rows N a s t w := by
    obtain ⟨M,hm⟩ := h.bounded
    exact ⟨fun j => (h.cont j).mono sub,⟨M,fun j x hx => hm j x (sub hx)⟩,
      fun j x hx => h.law j x (Ico_subset_Ico_right ht.2 hx)⟩
  by_contra! low
  have eq := (restrict u hu).low_injective (restrict v hv) hsub gap high low
  have init (j) := eq j s (left_mem_Icc.mpr ht.1)
  exact different (congrArg (read c) (funext fun j => hu.unique hv ha init j r hr))

end
end APulso.ShearBand
