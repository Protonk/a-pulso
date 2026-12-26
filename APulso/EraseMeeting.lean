import APulso.EraseBarrier
import APulso.EraseGain
import APulso.EraseSlope

/-! A first merger under the original feedback requires a zero of the
measured amplitude with zero limiting derivative. In a transverse replay
the return signal must therefore vanish at the merger as well. -/

namespace APulso.Feedback
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Nine Set
noncomputable section
local instance : InnerProductSpace ℝ CVec := InnerProductSpace.rclikeToReal ℂ CVec

private theorem loss_bound (v u : State) (k : Lattice) {d : ℝ}
    (hd : 0 < d) (bound : d ≤ Real.sqrt |amplitude v|) :
    weighted 2 ((force v).val - (force u).val) k = 0 ∨ length k ^ 2 = 1 ∧
      -(4 / d * ‖weighted 2 (v.val - u.val) k‖ ^ 2) ≤
        inner ℝ (weighted 2 (v.val - u.val) k) (weighted 2 ((force v).val - (force u).val) k) := by
  by_cases hk : k ∈ ({xMode.k, -xMode.k} : Finset Lattice)
  case neg =>
    exact Or.inl (by simp only [weighted,Pi.sub_apply,force_off v hk,force_off u hk,
      sub_self,smul_zero])
  refine Or.inr ⟨by rw [mode_length hk,one_pow],?_⟩
  let w := v.val k - u.val k
  have h : amplitude v - amplitude u = 2 * (w 2).re := by
    rw [amplitude_mode v hk,amplitude_mode u hk]
    simp [w,mul_sub]
  have low := controller_loss (b := amplitude u) hd bound
  rw [h] at low
  have sq : (w 2).re ^ 2 ≤ ‖w‖ ^ 2 :=
    sq_le_sq.mpr (((Complex.abs_re_le_norm _).trans (PiLp.norm_apply_le w 2)).trans
      (le_abs_self _))
  simp only [weighted,mode_length hk,one_pow,one_smul,Pi.sub_apply,force_mode v hk,force_mode u hk,
    ← sub_smul,← sub_div,← Complex.ofReal_sub]
  change -(4 / d * ‖w‖ ^ 2) ≤ (inner ℂ w
    ((((controller (amplitude v) - controller (amplitude u) : ℝ) : ℂ) / 2) • xMode.v)).re
  rw [project]
  linarith only [low,mul_le_mul_of_nonneg_left sq (show 0 ≤ 4 / d by positivity)]

variable {u v : ℝ → State} {s T c ε : ℝ}

/-- A linear lower envelope on one measured amplitude rules out
extinction of the difference between the two entire fields. -/
theorem Evolves.no_linear_merger (hu : Evolves u s T) (hv : Evolves v s T)
    (st : s ≤ T) (hc : 0 < c) (bound : ∀ x ∈ Ico s T, c*(T-x) ≤ |amplitude (u x)|)
    (terminal : u T = v T) : u s = v s := by
  let z (k : Lattice) (x : ℝ) := weighted 2 ((u x).val - (v x).val) k
  let b (k : Lattice) (x : ℝ) := weighted 2
    (bilinear (u x).val (u x).val - bilinear (v x).val (v x).val) k
  let h (k : Lattice) (x : ℝ) := weighted 2 ((force (u x)).val - (force (v x)).val) k
  have cd : ContinuousOn (fun x => ‖hilbert3 (u x) - hilbert3 (v x)‖ ^ 2) (Icc s T) :=
    ((Arc.regular hu).sub (Arc.regular hv)).norm.pow 2
  obtain ⟨cz,K,hk,cost⟩ := Arc.row_bounds hv hu
  have zero (k : Lattice) : z k T = 0 := by simp [z,terminal,weighted]
  have vanish : ∀ k, z k s = 0 := by
    apply Energy.no_merger (r := fun k => length k ^ 2) (b := b) (h := h)
      (B := 4 / Real.sqrt c) st hk (by positivity) (fun _ => sq_nonneg _) cz cd
      (fun x _ => Arc.dissipation (u x) (v x)) (fun _ hx => Arc.difference_law hv hu hx)
      cost _ zero
    intro x hx k
    have d := Real.sqrt_pos.mpr (mul_pos hc (sub_pos.mpr hx.2))
    rw [← div_mul_eq_div_div,← Real.sqrt_mul hc.le]
    exact loss_bound _ _ _ d (Real.sqrt_le_sqrt (bound x hx))
  apply Subtype.ext
  funext k
  by_cases he : k = 0
  · rw [he,(u s).property.1.1,(v s).property.1.1]
  have pos := zero_lt_one.trans_le (frequency_gap he)
  exact sub_eq_zero.mp ((smul_eq_zero.mp (vanish k)).resolve_left (pow_ne_zero 2 pos.ne'))

/-- At the first coincidence, every continuous extension of the
scalar velocity to the terminal instant vanishes, as does the signal
it differentiates. Only one of the two paths needs such a law. -/
theorem Evolves.first_contact {g : ℝ → ℝ} (hu : Evolves u s T) (hv : Evolves v s T)
    (st : s < T) (apart : ∀ x ∈ Ico s T, u x ≠ v x) (terminal : u T = v T)
    (cg : ContinuousOn g (Icc s T))
    (law : ∀ x ∈ Ico s T, HasDerivWithinAt (fun y => amplitude (u y)) (g x) (Ici x) x) :
    amplitude (u T) = 0 ∧ g T = 0 := by
  have cf : ContinuousOn (fun y => amplitude (u y)) (Icc s T) :=
    (Complex.continuous_re.comp_continuousOn (row_cont hu 0)).const_mul 2
  by_contra! h
  have ne : amplitude (u T) ≠ 0 ∨ g T ≠ 0 := or_iff_not_imp_left.mpr (fun eq => h (not_not.mp eq))
  obtain ⟨r,hr,c',hc,bound⟩ := last_linear st cf cg law ne
  exact apart r hr (Evolves.no_linear_merger (Arc.restrict hu hr.1 le_rfl)
    (Arc.restrict hv hr.1 le_rfl) hr.2.le hc bound terminal)

/-- A transverse return signal obstructs the first merger even if
the measured shear amplitude itself has already reached zero. -/
theorem Evolves.first_contact_silent (hu : Evolves u s T) (hv : Evolves v s T)
    (st : s < T) (apart : ∀ x ∈ Ico s T, u x ≠ v x) (terminal : u T = v T)
    (jump : u s = addKick (Wave.cosine xMode c) (kick ε)) (ne : ε ≠ 0) :
    amplitude (u T) = 0 ∧ test (u T) = 0 := by
  have cf : ContinuousOn (fun y => amplitude (u y)) (Icc s T) :=
    (Complex.continuous_re.comp_continuousOn (row_cont hu 0)).const_mul 2
  have cg : ContinuousOn (fun x => drift (amplitude (u x)) - 2 * speed ε s x * test (u x))
      (Icc s T) := by
    have ct := test_cont hu
    unfold drift speed
    fun_prop
  obtain ⟨zero,der⟩ := hu.first_contact hv st apart terminal cg (hu.amplitude_law jump ne)
  simp only [zero,drift,neg_zero,Real.sqrt_zero,sub_zero,mul_zero,zero_sub,
    neg_eq_zero,speed] at der
  exact ⟨zero,(mul_eq_zero.mp der).resolve_left
    (mul_ne_zero (by norm_num) (mul_ne_zero ne (Real.exp_pos _).ne'))⟩

/-- If two initially different runs ever agree, there was a common
state with zero amplitude and zero return at or before that time. -/
theorem Evolves.merger_requires_silence (hu : Evolves u s T) (hv : Evolves v s T)
    (st : s ≤ T) (apart : u s ≠ v s) (terminal : u T = v T)
    (jump : u s = addKick (Wave.cosine xMode c) (kick ε)) (ne : ε ≠ 0) :
    ∃ x ∈ Ioc s T, u x = v x ∧ amplitude (u x) = 0 ∧ test (u x) = 0 := by
  let d (x : ℝ) := minusOne ((u x).val - (v x).val)
  have cd : ContinuousOn d (Icc s T) :=
    (difference_masses (Arc.regular hu) (Arc.regular hv)).1
  let S := {x | x ∈ Icc s T ∧ d x = 0}
  have compact : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq cd continuousOn_const) (fun _ hx => hx.1)
  obtain ⟨x,first⟩ := compact.exists_isLeast
    ⟨T,right_mem_Icc.mpr st,(minusOne_sub_eq_zero_iff _ _).mpr terminal⟩
  have eq := (minusOne_sub_eq_zero_iff _ _).mp first.1.2
  have sx : s < x := first.1.1.1.lt_of_ne fun h => apart (h.symm ▸ eq)
  have xt := first.1.1.2
  have prior : ∀ y ∈ Ico s x, u y ≠ v y := fun y hy e => hy.2.not_ge
    (first.2 ⟨⟨hy.1,hy.2.le.trans xt⟩,(minusOne_sub_eq_zero_iff _ _).mpr e⟩)
  exact ⟨x,⟨sx,xt⟩,eq,Evolves.first_contact_silent (Arc.restrict hu le_rfl xt)
    (Arc.restrict hv le_rfl xt) sx prior eq jump ne⟩

end
end APulso.Feedback
