import APulso.SliceCoast
import APulso.StripSilence
import APulso.ThreadShape
import APulso.VerticalReplay

/-! The transverse forcing preserves the longitudinal frequencies ±1.
At either frequency, reflecting the unforced neighbors and conjugating
alternate rows preserve the driven equation and its initial data. -/

namespace APulso.Thread
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.GlobalControl
open Toromi.SuccessorProcedure Nine Set Complex
noncomputable section

private def source (K : ℕ) (j : ℤ) (b : ℝ) : ℂ :=
  if K = 1 ∧ j = 0 then (b:ℂ)/2 else 0

private def coupling (K : ℕ) (ε t : ℝ) : ℂ :=
  -I * (K:ℂ) * ((ε:ℂ)/2) * (Real.exp (-t) : ℂ)

private structure Driven (z : ℤ → ℝ → ℂ) (K : ℕ) (b ε H : ℝ) (f : ℝ → ℝ) : Prop where
  cont : ∀ j, ContinuousOn (z j) (Icc 0 H)
  bounded : ∃ M : ℝ, ∀ j, ∀ t ∈ Icc 0 H, ‖z j t‖ ≤ M
  initial : ∀ j, z j 0 = source K j b
  law : ∀ j, ∀ t ∈ Ico 0 H, HasDerivWithinAt (z j)
    ((-((K:ℝ)^2+(j:ℝ)^2)) • z j t +
      coupling K ε t * (z (j-1) t + z (j+1) t) + source K j (f t))
    (Ici t) t

variable {z w : ℤ → ℝ → ℂ} {K : ℕ} {b ε H : ℝ} {f : ℝ → ℝ}

private theorem unique (hz : Driven z K b ε H f) (hw : Driven w K b ε H f) :
    ∀ j, ∀ t ∈ Icc 0 H, z j t = w j t := by
  have strip : Slice.Strip (fun j t => z j t - w j t) (fun _ : Unit => 1) K (ε/2) H := by
    constructor
    · exact fun j => (hz.cont j).sub (hw.cont j)
    · obtain ⟨M,u⟩ := hz.bounded
      obtain ⟨N,v⟩ := hw.bounded
      exact ⟨M+N,fun j t ht => (norm_sub_le _ _).trans (add_le_add (u j t ht) (v j t ht))⟩
    intro j t ht
    apply ((hz.law j t ht).sub (hw.law j t ht)).congr_deriv
    simp [coupling,Complex.real_smul]
    ring
  intro j t ht
  exact sub_eq_zero.mp (strip.silent (fun i => by simp [hz.initial,hw.initial]) j t ht)

private theorem empty (ne : K ≠ 1) : Driven (fun _ _ => 0) K b ε H f := by
  refine ⟨fun _ => continuousOn_const,⟨0,by simp⟩,fun j => by simp [source,ne],?_⟩
  intro j t ht
  simpa [source,ne] using (hasDerivAt_const t (0:ℂ)).hasDerivWithinAt (s := Ici t)

private theorem reflected (hz : Driven z K b ε H f) :
    Driven (fun j t => z (-j) t) K b ε H f := by
  obtain ⟨M,u⟩ := hz.bounded
  refine ⟨fun j => hz.cont _,⟨M,fun j => u _⟩,fun j => by simp [hz.initial,source],?_⟩
  intro j t ht
  apply (hz.law (-j) t ht).congr_deriv
  simp [source,show -(j-1) = -j+1 by omega,show -(j+1) = -j-1 by omega,add_comm]

private theorem conjugated (hz : Driven z K b ε H f) :
    Driven (fun j t => (-1:ℂ)^j * star (z j t)) K b ε H f := by
  have base (j : ℤ) (a : ℝ) : (-1:ℂ)^j * star (source K j a) = source K j a := by
    by_cases eq : j = 0 <;> by_cases h : K = 1 <;> simp [eq,source,h]
  obtain ⟨M,u⟩ := hz.bounded
  constructor
  · exact fun j => continuousOn_const.mul (hz.cont _).star
  · exact ⟨M,fun j t ht => by simpa [norm_zpow] using u j t ht⟩
  · intro j
    rw [hz.initial,base]
  intro j t ht
  have d := conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hz.law j t ht)
  apply (d.const_mul ((-1:ℂ)^j)).congr_deriv
  simp only [ContinuousLinearEquiv.coe_coe,conjCLE_apply,starRingEnd_apply,star_add,
    mul_add,base]
  simp [-Complex.ofReal_exp,Complex.real_smul,coupling,
    zpow_sub₀ (show (-1:ℂ) ≠ 0 by norm_num),zpow_add₀ (show (-1:ℂ) ≠ 0 by norm_num)]
  ring

private theorem source_eq (a : ℝ → ℝ) (t : ℝ) (K : ℕ) (j : ℤ) :
    (ux a t).val (Slice.key K 1 j) 2 = source K j (a t) := by
  by_cases h : K = 1
  · subst K
    simpa [row,key,Slice.key,source] using x_row a t j
  have hk : Slice.key K 1 j ∉ ({xMode.k,-xMode.k} : Finset Sobolev.Lattice) := by
    simp [Slice.key,xMode]
    omega
  simp only [source, h, false_and, if_false, ux, Wave.cosine, Wave.harmonic,
    Wave.rows_off _ _ hk]
  rfl

variable {a g : ℝ → ℝ} {s : ℝ} {v : ℝ → State}

private theorem forced (hv : Transverse a g s H ε v) (K : ℕ) :
    Driven (Slice.rows K 1 (fun t => v (s+t))) K (a s) ε (H-s) (fun t => g (s+t)) := by
  let u (t : ℝ) := v (s+t)
  have hu := hv.path.shift
  constructor
  · intro j
    let read := (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 (Slice.key K 1 j)).comp
      PeriodicL2.unweight
    have h : ContinuousOn (fun t => (u t).val (Slice.key K 1 j)) (Icc 0 (H-s)) := by
      apply (read.continuous.comp_continuousOn hu.regular).congr
      exact fun y _ => (PeriodicL2.unweight_modes (u y).property.1.1 (fun _ => rfl) _).symm
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) 2).continuous.comp_continuousOn h
  · obtain ⟨M,_,cap⟩ := hu.mass_bound
    refine ⟨M,fun j t ht => ?_⟩
    have sm := (summable_masses (u t).property.1.1
      (lower_order (u t).property.1.1 (by decide : 3 ≤ 5) (u t).property.2)).2.1
    exact (PiLp.norm_apply_le ((u t).val (Slice.key K 1 j)) 2).trans
      ((sm.le_tsum _ (fun _ _ => norm_nonneg _)).trans (cap t ht))
  · intro j
    simp only [Slice.rows, add_zero, hv.jump, addKick, Pi.add_apply, PiLp.add_apply,
      kick_flat, source_eq]
  intro j t ht
  have gap := vertical_replay hv.path hv.jump (s+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have adv := gap.nonlinear_eq (kick_plane _)
  rw [carrier,kick, Wave.cosine_bilinear,sub_zero] at adv
  let read := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) 2
  apply (read.hasFDerivAt.comp_hasDerivWithinAt t (hu.equation t ht (Slice.key K 1 j))).congr_deriv
  change (vectorField 1 (u t).val (Slice.key K 1 j) + (ux g (s+t)).val (Slice.key K 1 j)) 2 = _
  have tr := Slice.wind_transport K (show 0 < (1:ℕ) by decide) (speed ε s (s+t))
    ((u t).val - (carrier ε s (s+t)).val) j
  change bilinear (kick _).val _ _ 2 = _ at tr
  simp only [Pi.sub_apply,PiLp.sub_apply,carrier,kick_flat,sub_zero] at tr
  simp only [u,vectorField,adv,PeriodicStability.laplacian,one_smul,Slice.key_sq,
    PiLp.add_apply,PiLp.smul_apply,source_eq,Nat.cast_one,mul_one,Slice.rows]
  congr 2
  refine tr.trans ?_
  simp [speed,coupling,u]
  ring

/-- An independently constructed bounded solution of the driven row
equations agrees with the strong replay. Time in the row system starts
at the push. -/
theorem rows_of_law (hv : Transverse a g 0 H ε v) (ha : a 0 = 0)
    (bound : ∃ M : ℝ, ∀ j t, 0 ≤ t → ‖z j t‖ ≤ M)
    (init : ∀ j, z j 0 = 0)
    (law : ∀ j t, HasDerivAt (z j)
      (-(1+(j:ℂ)^2) * z j t +
        (-I * ((ε:ℂ)/2) * (Real.exp (-t) : ℂ)) * (z (j-1) t + z (j+1) t) +
        if j = 0 then (g t:ℂ)/2 else 0) t) :
    ∀ j, ∀ t ∈ Icc 0 H, row (v t) j = z j t := by
  obtain ⟨M,cap⟩ := bound
  have sol : Driven z 1 (a 0) ε (H-0) (fun t => g (0+t)) := by
    refine ⟨fun j t _ => (law j t).continuousAt.continuousWithinAt,
      ⟨M,fun j t ht => cap j t ht.1⟩,fun j => by simp [init,source,ha],?_⟩
    intro j t _
    apply (law j t).hasDerivWithinAt.congr_deriv
    simp [Complex.real_smul,coupling,source]
  intro j t ht
  simpa [Slice.rows,Slice.key,row,key] using
    unique (forced hv 1) sol j t (by simpa using ht)

theorem shape (hv : Transverse a g s H ε v) (st : s ≤ H) : Shape (v H) := by
  have h : H-s ∈ Icc 0 (H-s) := right_mem_Icc.mpr (sub_nonneg.mpr st)
  have off (K : ℕ) (ne : K ≠ 1) (j : ℤ) : (v H).val (K,j,0) 2 = 0 := by
    simpa [Slice.rows,Slice.key] using unique (forced hv K) (empty ne) j (H-s) h
  have main := forced hv 1
  constructor
  · rintro ⟨k,j,l⟩ (hz|hx)
    · have gap := vertical_replay hv.path hv.jump H (right_mem_Icc.mpr st)
      have e := gap.plane (k,j,l) hz
      rw [Pi.sub_apply,carrier,kick_plane _ _ hz,sub_zero] at e
      rw [e]; rfl
    by_cases hz : l = 0
    · subst l
      change k ≠ 1 ∧ k ≠ -1 at hx
      rcases le_total 0 k with pos | neg
      · simpa [Int.toNat_of_nonneg pos] using off k.toNat (by omega) j
      have z := off (-k).toNat (by omega) (-j)
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ -k)] at z
      have real := congrArg (fun x : CVec => x 2) ((v H).property.1.2.1 (k,j,0))
      simpa [conjVec,z] using real.symm
    have gap := vertical_replay hv.path hv.jump H (right_mem_Icc.mpr st)
    have e := gap.plane (k,j,l) hz
    rw [Pi.sub_apply,carrier,kick_plane _ _ hz,sub_zero] at e
    rw [e]; rfl
  · intro m
    simpa [Slice.rows,Slice.key,row,key] using unique main (reflected main) m (H-s) h
  · intro m
    simpa [Slice.rows,Slice.key,row,key] using unique main (conjugated main) m (H-s) h

end
end APulso.Thread
