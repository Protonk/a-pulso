import APulso.Bands
import APulso.CurrentBound
import APulso.Primitive
import APulso.StillMirror

/-! The actual unforced solution over an arbitrary smooth shear. -/

namespace APulso.Slice.Band
open Toromi Toromi.Sobolev Toromi.GlobalControl Toromi.PeriodicStability
open Toromi.SuccessorProcedure Toromi.Lifetime Toromi.LocalH3 Set Filter
open scoped InnerProductSpace Topology
noncomputable section

variable {f g : ℤ → ℂ} {x : State} {t : ℝ}

def drift (hf : Band f) (t : ℝ) : State :=
  Primitive.decode (MildRestart.freeState t (Primitive.encode (shear hf)))

theorem drift_val (hf : Band f) (t : ℝ) (k : Lattice) :
    (drift hf t).val k = heatFactor t k • (shear hf).val k := by
  change (length k ^ 5)⁻¹ • (heatFactor t k • (Primitive.encode (shear hf)).val k) = _
  rw [smul_comm]
  exact congrArg (heatFactor t k • ·) (Primitive.read_encode (shear hf) k)

@[simp] theorem drift_zero (hf : Band f) : drift hf 0 = shear hf := by
  apply Subtype.ext
  funext k
  simp [drift_val,heatFactor]

theorem drift_plane (hf : Band f) (t : ℝ) (k : Lattice) (hk : k.2.2 ≠ 0) :
    (drift hf t).val k = 0 := by simp [drift_val,shear,line,hk]

theorem drift_flat (hf : Band f) (t : ℝ) (k : Lattice) :
    (drift hf t).val k 2 = 0 := by simp [drift_val,flat]

theorem parallel (hf : Band f) (t : ℝ) :
    bilinear (drift hf t).val (drift hf t).val = 0 := by
  funext k
  have off (p : Lattice) : advectTerm (drift hf t).val (drift hf t).val k p = 0 := by
    by_cases h : (k-p).1 = 0
    · simp only [advectTerm,drift_val,shear,line]
      split_ifs <;> simp [freq,PiLp.inner_apply,PiLp.single_apply,h]
    change k.1 - p.1 ≠ 0 at h
    simp [advectTerm,drift_val,shear,line,h]
  simp [bilinear,off,projection]

theorem coast (hf : Band f) (H : ℝ) : Arc (drift hf) (fun _ => 0) 0 H := by
  constructor
  · apply Primitive.continuous3
    simp only [drift,Primitive.decode_hilbert5]
    exact (heatMap_continuous _).continuousOn
  intro s hs k
  simp only [vectorField,parallel,one_smul,Pi.zero_apply,add_zero,PeriodicStability.laplacian]
  let a := -(length k)^2
  have eq (w : ℝ) (hw : s ≤ w) :
      (drift hf w).val k = Real.exp (a*w) • (shear hf).val k := by
    rw [drift_val,heatFactor,max_eq_left (hs.1.trans hw),show -w * length k^2 = a*w by
      unfold a; ring]
  apply HasDerivWithinAt.congr_of_mem _ (fun w h => eq w h) self_mem_Ici
  rw [eq s le_rfl,← mul_smul]
  exact ((((hasDerivAt_id' s).const_mul a).exp.smul_const
    ((shear hf).val k)).hasDerivWithinAt).congr_deriv (by rw [mul_one,mul_comm])

theorem advect (hf : Band f) (y : State) (K : ℕ) (j : ℤ) (ht : 0 ≤ t) :
    bilinear (drift hf t).val y.val (key K 1 j) 2 =
    ∑' p : ℤ, (-Complex.I * K * f p) *
      (damp ((p:ℝ)^2) t * y.val (key K 1 (j-p)) 2) := by
  let k := key K 1 j
  have proj (v : CVec) : projection k v 2 = v 2 := by simp [projection,freq,k,key]
  have conv := convolution_converges
    (lower_order (drift hf t).property.1.1 (by decide : 0 ≤ 5) (drift hf t).property.2)
    (lower_order y.property.1.1 (by decide : 1 ≤ 5) y.property.2) k
  have support : Function.support (advectTerm (drift hf t).val y.val k) ⊆
      range (fun p : ℤ => ((0,p,0) : Lattice)) := by
    intro l hl
    by_contra bad
    have h : ¬(l.1 = 0 ∧ l.2.2 = 0) := fun e => bad ⟨l.2.1,by ext <;> simp [e.1,e.2]⟩
    exact hl (by simp [advectTerm,drift_val,shear,line,h])
  let read := PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => ℂ) 2
  rw [bilinear,proj,← (inj 0).tsum_eq support]
  refine (read.map_tsum (conv.comp_injective (inj 0))).trans ?_
  apply tsum_congr
  intro p
  change advectTerm (drift hf t).val y.val k (0,p,0) 2 = _
  rw [advectTerm,drift_val,shear_row,show k - (0,p,0) = key K 1 (j-p) by simp [k,key]]
  have dot : inner ℂ (freq (key K 1 (j-p))) (PiLp.single 2 0 (f p) : CVec) = K * f p := by
    simp [key,freq,PiLp.inner_apply,PiLp.single_apply,mul_comm]
  rw [show heatFactor t (0,p,0) • (PiLp.single 2 0 (f p) : CVec) =
      (heatFactor t (0,p,0) : ℂ) • (PiLp.single 2 0 (f p) : CVec) by rfl,
    inner_smul_right,dot]
  simp only [PiLp.smul_apply,smul_eq_mul,heatFactor,max_eq_left ht,line_sq,
    Int.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_add,damp,
    show -t*(p:ℝ)^2 = -(p:ℝ)^2*t by ring]
  ring


def pair (hf : Band f) (hg : Band g) := addKick (shear hf) (cargo hg)

theorem gap (hf : Band f) (hg : Band g) :
    Vertical ((pair hf hg).val - (drift hf 0).val) := by
  rw [drift_zero]
  simp only [pair,addKick,add_sub_cancel_left]
  exact hg.vertical

theorem init (hf : Band f) (hg : Band g) (K : ℕ) (j : ℤ) :
    rows K 1 (PeriodicIVP.flow.value (pair hf hg)) j 0 = if K = 1 then g j else 0 := by
  simp only [rows,PeriodicIVP.flow.initial,pair,addKick,Pi.add_apply,PiLp.add_apply,flat,
    zero_add,cargo_row]

/-- The same row equation holds for any vertical perturbation of the
shear. The two horizontal Fourier lines need not carry the same profile. -/
theorem current_of_vertical (hf : Band f) (live : 0 < observable x)
    (h : Vertical (x.val - (drift hf 0).val)) (K : ℕ) :
    Current (rows K 1 (PeriodicIVP.flow.value x))
      (fun p => -Complex.I * K * f p) ((K:ℝ)^2) := by
  let u := PeriodicIVP.flow.value x
  have arc (H : ℝ) (hH : 0 ≤ H) : Arc u (fun _ => 0) 0 H :=
    Arc.of_coast ((exactWeight _).global_of_pos live H hH)
  refine ⟨hf.rapid.scale _,?_,?_,?_⟩
  · intro j s hs
    have pos : 0 ≤ s+1 := add_nonneg hs zero_le_one
    apply (row_cont K 1 (arc _ pos) j s ⟨hs,le_add_of_nonneg_right zero_le_one⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_add_one s))]
      with x hx lt using ⟨hx,le_of_lt lt⟩
  · intro H hH
    obtain ⟨M,nn,cap⟩ := (arc _ hH).mass_bound
    refine ⟨M,nn,fun j s hs => ?_⟩
    have sm := (summable_masses (u s).property.1.1
      (lower_order (u s).property.1.1 (by decide : 3 ≤ 5) (u s).property.2)).2.1
    exact (PiLp.norm_apply_le ((u s).val (key K 1 j)) 2).trans
      ((sm.le_tsum _ (fun _ _ => norm_nonneg _)).trans (cap s hs))
  intro j s hs
  have hu := arc (s+1) (by linarith)
  have vd := hu.vertical_difference (hf.coast _) (fun _ _ => hf.drift_plane _)
    (fun _ _ => Vertical.zero.sub Vertical.zero)
    (by simpa only [u,PeriodicIVP.flow.initial] using h)
    s ⟨hs,(lt_add_one _).le⟩
  have eq := vd.nonlinear_eq (hf.drift_plane s)
  rw [parallel,sub_zero] at eq
  let read := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) 2
  apply (read.hasFDerivAt.comp_hasDerivWithinAt s
    (hu.equation s ⟨hs,lt_add_one _⟩ (key K 1 j))).congr_deriv
  change (vectorField 1 (u s).val (key K 1 j) + (0 : CVec)) 2 = _
  have tr := advect hf (stateDifference (u s) (drift hf s)) K j hs
  simp only [stateDifference,Pi.sub_apply,PiLp.sub_apply,drift_flat,sub_zero] at tr
  simp only [vectorField,eq,add_zero,PeriodicStability.laplacian,one_smul,PiLp.add_apply,
    PiLp.smul_apply,key_sq,Nat.cast_one,mul_one,tr,Complex.real_smul,Complex.ofReal_neg,
    Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_intCast,rows,u]

variable {hf : Band f} {hg : Band g}

theorem current (live : 0 < observable (pair hf hg)) (K : ℕ) :
    Current (rows K 1 (PeriodicIVP.flow.value (pair hf hg)))
      (fun p => -Complex.I * K * f p) ((K:ℝ)^2) :=
  current_of_vertical hf live (gap hf hg) K

theorem only (live : 0 < observable (pair hf hg)) (ht : 0 ≤ t) :
    Only 1 (PeriodicIVP.flow.value (pair hf hg) t) := by
  have hu := Arc.of_coast ((exactWeight _).global_of_pos live t ht)
  have v := hu.vertical_difference (hf.coast _) (fun _ _ => hf.drift_plane _)
    (fun _ _ => Vertical.zero.sub Vertical.zero)
    (by simpa only [PeriodicIVP.flow.initial] using gap hf hg) t (right_mem_Icc.mpr ht)
  intro k
  have e : (drift hf t).val (k,0,0) = 0 := by simp [drift_val,shear,line,hf.zero]
  have x := v.first (k,0,0)
  have y := v.second (k,0,0)
  simp only [Pi.sub_apply,e,sub_zero] at x y
  refine ⟨x,y,fun ne => ?_⟩
  simpa [rows,key] using (current live k).silent (sq_nonneg _)
    (fun j => by rw [init,if_neg ne]) 0 ht

end
end APulso.Slice.Band
