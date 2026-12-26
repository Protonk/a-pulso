import APulso.SliceCoast
import APulso.SumState
import APulso.Strips

/-! Several transverse shears coast together by heat alone.
Against an arbitrary vertical perturbation their transport terms add. -/

namespace APulso.Slice
open Toromi Toromi.Sobolev Toromi.GlobalControl Toromi.PeriodicStability
open Toromi.SuccessorProcedure Toromi.Lifetime Set
open scoped InnerProductSpace
noncomputable section

variable {ι : Type} [Fintype ι] {q : ι → ℕ} {b H : ℝ} {u : ℝ → State}

def stream (hq : ∀ i, 0 < q i) (b t : ℝ) : State :=
  sumState (fun i => breeze (hq i) (2*b) t) Finset.univ

theorem stream_plane (hq : ∀ i, 0 < q i) (b t : ℝ) (k : Lattice) (hk : k.2.2 ≠ 0) :
    (stream hq b t).val k = 0 := by
  rw [stream,sumState_val,Finset.sum_apply]
  exact Finset.sum_eq_zero fun _ _ => wind_plane _ _ _ hk

theorem stream_flat (hq : ∀ i, 0 < q i) (b t : ℝ) (k : Lattice) :
    (stream hq b t).val k 2 = 0 := by
  rw [stream,sumState_apply]
  exact Finset.sum_eq_zero fun _ _ => wind_flat _ _ _

theorem stream_off (hq : ∀ i, 0 < q i) (b t : ℝ) (k : Lattice) (hk : k.1 ≠ 0 ∨ k.2.1 = 0) :
    (stream hq b t).val k = 0 := by
  rw [stream,sumState_val,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply Wave.rows_off
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  constructor <;> intro h <;> subst k <;> simp [horizontal,(hq i).ne'] at hk

private theorem parallel (hq : ∀ i, 0 < q i) (b t : ℝ) :
    bilinear (stream hq b t).val (stream hq b t).val = 0 := by
  let v := (stream hq b t).val
  have zero (k p : Lattice) : advectTerm v v k p = 0 := by
    by_cases hx : (k-p).1 = 0
    · have hy : v p 1 = 0 := by
        unfold v
        rw [stream,sumState_apply]
        apply Finset.sum_eq_zero
        intro i _
        simp only [breeze,wind,Wave.cosine,Wave.harmonic,Wave.rows]
        split_ifs <;> simp [horizontal]
      have hz : v p 2 = 0 := stream_flat _ _ _ _
      simp [advectTerm,freq,PiLp.inner_apply,Fin.sum_univ_three,hy,hz,hx]
    · have h : v (k-p) = 0 := stream_off _ _ _ _ (.inl hx)
      simp [advectTerm,h]
  change bilinear v v = _
  funext k
  simp [bilinear,zero,projection]

theorem stream_coast (hq : ∀ i, 0 < q i) (b H : ℝ) :
    Arc (stream hq b) (fun _ => 0) 0 H := by
  constructor
  · apply (continuousOn_finsetSum Finset.univ (fun i _ => (coast (hq i) (2*b) H).regular)).congr
    intro t _
    apply lp.ext
    funext k
    rw [lp.coeFn_sum,Finset.sum_apply]
    change length k^3 • (stream hq b t).val k = ∑ i, length k^3 • (breeze (hq i) (2*b) t).val k
    rw [stream,sumState_val,Finset.sum_apply,Finset.smul_sum]
  · intro t ht k
    have d (i : ι) (_ : i ∈ Finset.univ) := (coast (hq i) (2*b) H).equation t ht k
    have step (i : ι) :
        vectorField 1 (breeze (hq i) (2*b) t).val k =
          (-(length k)^2) • (breeze (hq i) (2*b) t).val k := by
      simp [breeze,wind,vectorField,PeriodicStability.laplacian,Wave.cosine_bilinear]
    have e : vectorField 1 (stream hq b t).val k = (-(length k)^2) • (stream hq b t).val k := by
      simp [vectorField,PeriodicStability.laplacian,parallel]
    rw [e]
    simpa only [step, Pi.zero_apply, add_zero, stream,sumState_val,Finset.sum_apply,
      Finset.smul_sum] using HasDerivWithinAt.fun_sum d

theorem stream_vertical (hq : ∀ i, 0 < q i) (hu : Arc u (fun _ => 0) 0 H)
    (gap : Vertical ((u 0).val - (stream hq b 0).val)) :
    ∀ t ∈ Icc 0 H, Vertical ((u t).val - (stream hq b t).val) :=
  hu.vertical_difference (stream_coast hq b H) (fun _ _ => stream_plane _ _ _)
    (fun _ _ => Vertical.zero.sub Vertical.zero) gap

private theorem sum_transport (f : ι → State) (d : State) (K : ℕ) (j : ℤ) :
    bilinear (sumState f Finset.univ).val d.val (key K 1 j) 2 =
      ∑ i, bilinear (f i).val d.val (key K 1 j) 2 := by
  let k := key K 1 j
  have proj (z : CVec) : projection k z 2 = z 2 := by simp [projection,k,key,freq]
  have conv (i : ι) (_ : i ∈ Finset.univ) : Summable (advectTerm (f i).val d.val k) :=
    convolution_converges (lower_order (f i).property.1.1 (by decide : 0 ≤ 5) (f i).property.2)
      (lower_order d.property.1.1 (by decide : 1 ≤ 5) d.property.2) k
  have sum (p : Lattice) : advectTerm (sumState f Finset.univ).val d.val k p =
      ∑ i, advectTerm (f i).val d.val k p := by
    simp only [advectTerm,sumState_val,Finset.sum_apply,inner_sum,Finset.mul_sum,Finset.sum_smul]
  change bilinear (sumState f Finset.univ).val d.val k 2 = ∑ i, bilinear (f i).val d.val k 2
  simp only [bilinear,proj,sum,Summable.tsum_finsetSum conv]
  exact map_sum (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => ℂ) 2)
    (fun i => ∑' p, advectTerm (f i).val d.val k p) Finset.univ

theorem strip (K : ℕ) (hq : ∀ i, 0 < q i) (hu : Arc u (fun _ => 0) 0 H)
    (gap : Vertical ((u 0).val - (stream hq b 0).val)) :
    Strip (rows K 1 u) q K b H := by
  refine ⟨row_cont K 1 hu, ?_, ?_⟩
  · obtain ⟨M,_,cap⟩ := hu.mass_bound
    refine ⟨M,fun j t ht => ?_⟩
    have sm := (summable_masses (u t).property.1.1
      (lower_order (u t).property.1.1 (by decide : 3 ≤ 5) (u t).property.2)).2.1
    exact (PiLp.norm_apply_le ((u t).val (key K 1 j)) 2).trans
      ((sm.le_tsum _ (fun _ _ => norm_nonneg _)).trans (cap t ht))
  intro j t ht
  have v := stream_vertical hq hu gap t ⟨ht.1,ht.2.le⟩
  have adv := v.nonlinear_eq (stream_plane hq b t)
  rw [parallel, sub_zero] at adv
  let read := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) 2
  apply (read.hasFDerivAt.comp_hasDerivWithinAt t (hu.equation t ht (key K 1 j))).congr_deriv
  change (vectorField 1 (u t).val (key K 1 j) + (0 : CVec)) 2 = _
  simp only [vectorField,adv,add_zero,PeriodicStability.laplacian,one_smul,
    PiLp.add_apply,PiLp.smul_apply,key_sq,Nat.cast_one,mul_one,rows]
  congr 1
  refine (sum_transport (fun i => breeze (hq i) (2*b) t)
    (stateDifference (u t) (stream hq b t)) K j).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [breeze,wind_transport]
  simp only [stateDifference,Pi.sub_apply,PiLp.sub_apply,stream_flat,sub_zero,
    Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast]
  ring

end
end APulso.Slice
