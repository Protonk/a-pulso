import APulso.BandCoast
import APulso.Prepare

/-! The same separation makes a continuous preparation possible.
Every linear combination of the release field and its Laplacian has
zero self-advection. -/

namespace APulso.Slice.Band
open Toromi Toromi.PeriodicStability Toromi.Sobolev Toromi.SuccessorProcedure Toromi.Lifetime
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {f g : ℤ → ℂ}

theorem parallel_pair (hf : Band f) (hg : Band g) (sep : Apart f g) :
    bilinear (pair hf hg).val (pair hf hg).val = 0 := by
  have eq := (gap hf hg).nonlinear_eq (hf.drift_plane 0)
  rw [parallel,sub_zero,drift_zero] at eq
  rw [eq]
  simp only [pair,addKick,add_sub_cancel_left]
  funext k
  have support : Function.support (advectTerm (shear hf).val (cargo hg).val k) ⊆
      Set.range (fun p : ℤ => ((0,p,0) : Lattice)) := by
    intro l hl
    by_contra bad
    have h : ¬(l.1 = 0 ∧ l.2.2 = 0) := fun e => bad ⟨l.2.1,by ext <;> simp [e.1,e.2]⟩
    exact hl (by simp [advectTerm,shear,line,h])
  let v : CVec :=
    (if k.1 = 1 ∧ k.2.2 = 0 then PiLp.single 2 2 1 else 0) +
    (if k.1 = -1 ∧ k.2.2 = 0 then PiLp.single 2 2 1 else 0)
  have eqv (p : ℤ) : (cargo hg).val (k-(0,p,0)) = g (k.2.1-p) • v := by
    simp only [cargo,line,Pi.add_apply,Prod.fst_sub,Prod.snd_sub,sub_zero,v]
    split_ifs <;> ext i <;> simp [PiLp.single_apply]
  have has := ((sep k.2.1 1).mul_left (-Complex.I * k.1)).smul_const v
  have zero : (∑' p : ℤ, advectTerm (shear hf).val (cargo hg).val k (0,p,0)) = 0 := by
    rw [mul_zero,zero_smul] at has
    refine (has.congr_fun ?_).tsum_eq
    intro p
    have dot : inner ℂ (freq (k-(0,p,0))) (PiLp.single 2 0 (f p) : CVec) = (k.1:ℂ) * f p := by
      simp [freq,PiLp.inner_apply,PiLp.single_apply,mul_comm]
    rw [advectTerm,shear_row,dot,eqv,smul_smul,Polynomial.eval_one]
    congr 1
    ring
  rw [bilinear,← (inj 0).tsum_eq support,zero]
  simp [projection]

private def adjust (f : ℤ → ℂ) (c r s : ℝ) (p : ℤ) :=
  ((r - s * (c + (p:ℝ)^2) : ℝ) : ℂ) * f p

private theorem adjusted (hf : Band f) (c r s : ℝ) : Band (adjust f c r s) := by
  refine ⟨?_,by simp [adjust,hf.zero],fun p => by simp [adjust,hf.real]⟩
  intro n
  let d (p : ℤ) := (1+|(p:ℝ)|)^n
  let M (p : ℤ) := ‖f p‖ * d p * (|r| + |s| * |c|) + ‖f p‖ * (1+|(p:ℝ)|)^(n+2) * |s|
  have sm : Summable M := ((hf.rapid n).mul_right _).add ((hf.rapid (n+2)).mul_right _)
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ sm
  intro p
  have h : |r - s*(c+(p:ℝ)^2)| ≤ |r| + |s| * (|c| + (1+|(p:ℝ)|)^2) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    gcongr
    refine (abs_add_le _ _).trans ?_
    nlinarith [sq_abs (p:ℝ),abs_nonneg (p:ℝ),abs_of_nonneg (sq_nonneg (p:ℝ))]
  rw [adjust,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    (by positivity)).trans_eq ?_
  unfold M d
  rw [pow_add]
  ring

private theorem apart_adjust (sep : Apart f g) (r s : ℝ) :
    Apart (adjust f 0 r s) (adjust g 1 r s) := by
  intro j P
  open Polynomial in
    apply (sep j (P * (C (r:ℂ) - C (s:ℂ) * X^2) *
      (C (r:ℂ) - C (s:ℂ) * (1 + (C (j:ℂ) - X)^2)))).congr_fun
  intro p
  simp only [adjust,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_add,Polynomial.eval_one]
  push_cast
  ring


private theorem adjust_line (k : ℤ) (i : Fin 3) (f : ℤ → ℂ)
    {c : ℝ} (hc : (k:ℝ)^2 = c) (r s : ℝ) (p : Lattice) :
    line k i (adjust f c r s) p = (r - s*length p^2) • line k i f p := by
  by_cases hp : p.1 = k ∧ p.2.2 = 0
  · have len : length p^2 = c + (p.2.1:ℝ)^2 := by
      rcases p with ⟨l,j,z⟩
      change l = k ∧ z = 0 at hp
      obtain ⟨rfl,rfl⟩ := hp
      rw [line_sq,hc]
    ext l
    simp [line,adjust,hp,PiLp.single_apply,len,Complex.real_smul]
  simp [line,hp]

private theorem adjusted_pair (hf : Band f) (hg : Band g) (r s : ℝ) :
    (pair (hf.adjusted 0 r s) (hg.adjusted 1 r s)).val =
      r • (pair hf hg).val + s • PeriodicStability.laplacian (pair hf hg).val := by
  funext p
  simp only [pair,shear,cargo,addKick,Pi.add_apply,Pi.smul_apply,PeriodicStability.laplacian,
    adjust_line 0 0 f (show ((0:ℤ):ℝ)^2 = 0 by norm_num),
    adjust_line 1 2 g (show ((1:ℤ):ℝ)^2 = 1 by norm_num),
    adjust_line (-1) 2 g (show ((-1:ℤ):ℝ)^2 = 1 by norm_num),
    ← smul_add,← mul_smul,← add_smul,mul_neg,sub_eq_add_neg]

theorem scaled (hf : Band f) (hg : Band g) (r : ℝ) :
    (pair (hf.scale r) (hg.scale r)).val = r • (pair hf hg).val := by
  have e (a : ℤ → ℂ) (c : ℝ) : adjust a c r 0 = fun j => (r:ℂ) * a j := by
    funext j; simp [adjust]
  simpa [pair,addKick,shear,cargo,e] using adjusted_pair hf hg r 0

private theorem lap (hf : Band f) (hg : Band g) :
    (pair (hf.adjusted 0 0 1) (hg.adjusted 1 0 1)).val =
      PeriodicStability.laplacian (pair hf hg).val := by
  simpa only [zero_smul,zero_add,one_smul] using adjusted_pair hf hg 0 1

private theorem linear (hf : Band f) (hg : Band g) (sep : Apart f g) :
    vectorField 1 (pair hf hg).val = PeriodicStability.laplacian (pair hf hg).val := by
  funext k
  simp [vectorField,parallel_pair hf hg sep]

theorem preparable (hf : Band f) (hg : Band g) (sep : Apart f g) :
    Preparable (pair hf hg) := by
  let v := pair (hf.adjusted 0 0 1) (hg.adjusted 1 0 1)
  let w := pair ((hf.adjusted 0 0 1).adjusted 0 0 1) ((hg.adjusted 1 0 1).adjusted 1 0 1)
  let F (p : ℝ × ℝ) := addKick (rescale v p.1) (rescale w p.2)
  have hv : v.val = PeriodicStability.laplacian (pair hf hg).val := lap _ _
  have hw : w.val = PeriodicStability.laplacian v.val := lap _ _
  refine ⟨v,hv.trans (linear _ _ sep).symm,F,?_,?_⟩
  · intro p
    rw [hv,← adjusted_pair hf hg,linear _ _ (apart_adjust sep _ _),adjusted_pair hf hg]
    funext k
    simp only [F,addKick,rescale,Pi.add_apply,Pi.smul_apply,hw,hv,PeriodicStability.laplacian]
    module
  have eq (p : ℝ × ℝ) : hilbert5 (F p) = p.1 • hilbert5 v + p.2 • hilbert5 w := by
    apply lp.ext
    funext k
    change length k^5 • (p.1 • v.val k + p.2 • w.val k) =
      p.1 • length k^5 • v.val k + p.2 • length k^5 • w.val k
    module
  simp only [eq]
  fun_prop

end
end APulso.Slice.Band
