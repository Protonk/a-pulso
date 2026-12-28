import APulso.HelpEdge

/-! Five occupied coefficients at launch. The central coefficient is
moving with zero gain, the left neighbour is giving with zero effect,
and even the first derivative of that effect vanishes. -/

namespace APulso.Interference.Cosine.Profile
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open APulso.Brocot APulso.Slice Set Filter Topology
open Complex (I)
noncomputable section

def core (a : ℝ) : Profile where
  c j := (a : ℂ) *
    (if j = -2 then 7 + 2*I else if j = -1 then -2 else if j = 0 then 1
     else if j = 1 then -2 + I else if j = 2 then -7 - 8*I else 0)
  width := 2
  off j h := by split_ifs <;> first | omega | simp

variable {p : Profile} {a : ℝ}

def Agrees (p : Profile) (a : ℝ) := ∀ j : ℤ, j.natAbs ≤ 2 → p.c j = (core a).c j

theorem Agrees.edit (h : p.Agrees a) {r : ℕ} (hr : 2 < r) (w : ℂ) :
    (p.edit r w).Agrees a :=
  fun j hj => (p.unchanged w (hj.trans_lt hr)).trans (h j hj)

theorem Agrees.occupied (h : p.Agrees a) : p.c 0 = (a : ℂ) := by
  simp [h 0 (by decide),core]

theorem Agrees.work (h : p.Agrees a) :
    rowWork p.state (V (-1)) = -4*a^2 ∧ rowWork p.state (V 1) = 22*a^2 := by
  norm_num [Profile.work,h (-2) (by decide),h (-1) (by decide),h 0 (by decide),
    h 1 (by decide),h 2 (by decide),core,Complex.mul_re,Complex.mul_im]
  constructor <;> ring

theorem Agrees.inputs (h : p.Agrees a) :
    p.launch.load 0 = a * (1+4*I) ∧
    (p.launch.mask (Rows.pair (V (-1)))).load 0 = a * (1+2*I) := by
  rw [Launch.load_without,p.load]
  norm_num [Launch.term,launch,h (-1) (by decide),h 1 (by decide),core]
  constructor <;> apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im]
  ring

theorem Agrees.gap (h : p.Agrees a) :
    erasureGap p.state (V (-1)) (V 0) = 12*a^2 := by
  unfold erasureGap inputAt state
  rw [← Launch.masked,Launch.load_eq,Launch.load_eq,h.inputs.1,h.inputs.2,Z_norm,Z_norm]
  rw [Complex.sq_norm,Complex.sq_norm]
  norm_num [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem Agrees.quiet (h : p.Agrees a) : p.order 0 0 = 0 ∧ p.order 1 0 = 0 := by
  simp only [order,terms_zero,terms_succ,layer_step,layer_zero]
  norm_num [h (-2) (by decide),h (-1) (by decide),h 0 (by decide),h 1 (by decide),
    core,Complex.mul_re,Complex.mul_im]
  ring

theorem reads_gain (p : Profile) {t : ℝ} (ht : 0 ≤ t) :
    gain (p.coast t) (V 0) = (star (p.layer 0 0 0 t) * p.layer 1 0 0 t).re := by
  rw [(p.wind ht).centre_gain,Complex.sq_norm,Complex.normSq_apply]
  simp only [layer,Chain.layer,z,trace_eq,contact,coast,Slice.factor]
  norm_num
  ring

theorem Agrees.rates (h : p.Agrees a) :
    p.layer 1 0 0 0 = 4*I*a ∧ p.layer 2 0 0 0 = (-5-10*I)*a := by
  norm_num [layer_step,layer_zero,h (-2) (by decide),h (-1) (by decide),h 0 (by decide),
    h 1 (by decide),h 2 (by decide),core]
  constructor <;> apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im] <;> ring

theorem Agrees.balanced (h : p.Agrees a) :
    gain p.state (V 0) = 0 ∧ effect p.state (V (-1)) p.state.val (V 0) = 0 := by
  have g := p.reads_gain le_rfl
  rw [coast,PeriodicIVP.flow.initial,layer_zero,h.occupied,h.rates.1] at g
  have d := p.reads_effect le_rfl
  rw [coast,PeriodicIVP.flow.initial] at d
  refine ⟨g.trans ?_,d.symm.trans h.quiet.1⟩
  norm_num [Complex.mul_re,Complex.mul_im]

theorem Agrees.gain_rate (h : p.Agrees a) :
    HasDerivWithinAt (fun t => gain (p.coast t) (V 0)) (11*a^2) (Ici 0) 0 := by
  have ht : (0:ℝ) ∈ Ico 0 1 := ⟨le_rfl,one_pos⟩
  have x := Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt 0
    (p.chain.layer_rate 0 0 0 0 ht)
  have y := p.chain.layer_rate 1 0 0 0 ht
  have d := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 0 (x.mul y)
  apply (d.congr (fun t t0 => p.reads_gain t0) (p.reads_gain le_rfl)).congr_deriv
  change (star (p.layer 1 0 0 0) * p.layer 1 0 0 0 +
    star (p.layer 0 0 0 0) * p.layer 2 0 0 0).re = _
  rw [layer_zero,h.occupied,h.rates.1,h.rates.2]
  norm_num [Complex.mul_re,Complex.mul_im]
  ring

def HasDonor (p : Profile) (t : ℝ) : Prop :=
  ∃ k, rowWork (p.coast t) k < 0 ∧ 0 < effect (p.coast t) k (p.coast t).val (V 0)

theorem Agrees.opening (h : p.Agrees a) (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < gain (p.coast t) (V 0) ∧
      rowWork (p.coast t) (V (-1)) < 0 ∧ 0 < rowWork (p.coast t) (V 1) ∧
      (p.HasDonor t ↔ 0 < contact (p.coast t) t (-1)) := by
  have g := positive_after (by rw [coast,PeriodicIVP.flow.initial,h.balanced.1])
    h.gain_rate (by positivity)
  have l : rowWork p.state (V (-1)) < 0 := by rw [h.work.1]; nlinarith
  have r : 0 < rowWork p.state (V 1) := by rw [h.work.2]; positivity
  filter_upwards [g,(opening_work p.state _).eventually_lt_const l,
    (opening_work p.state _).eventually_const_lt r,self_mem_nhdsWithin] with t gt lt rt ht
  exact ⟨gt,lt,rt,(p.wind (le_of_lt ht)).only_left lt rt.le⟩

end
end APulso.Interference.Cosine.Profile
