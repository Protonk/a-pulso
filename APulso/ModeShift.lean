import APulso.BoxDerivative
import APulso.ExtractMode
import APulso.Rapid
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Recover rapid Fourier bounds from joint smoothness of the given fields.
Read one coefficient after arbitrary translations. Derivatives of that
identity in space multiply by a frequency. Derivatives in time read the
corresponding coefficient of the derivative. Only the original field
needs an absolutely convergent Fourier expansion. -/

namespace APulso.Extract
open Toromi Toromi.Sobolev Toromi.TorusSeries Set
open scoped ContDiff
noncomputable section

abbrev SpaceTime := ℝ × Point
private abbrev region (s H : ℝ) := Icc s H ×ˢ (univ : Set Point)
private abbrev Field := SpaceTime → ℂ

private def sample (F : Field) (z : SpaceTime) : C(↥cube, ℂ) := by
  classical
  exact if h : Continuous (fun w : ↥cube => F (z + (0, w.val))) then
    ⟨_,h⟩ else 0

private def partialField (s H : ℝ) (F : Field) (p z : SpaceTime) :=
  fderivWithin ℝ F (region s H) z p

variable {s H : ℝ} {F : Field} {a : ℝ → Lattice → ℂ}

private theorem sample_val (c : ContinuousOn F (region s H)) {z : SpaceTime}
    (hz : z ∈ region s H) (w : ↥cube) : sample F z w = F (z + (0,w.val)) := by
  have cont : Continuous (fun w : ↥cube => F (z + (0,w.val))) :=
    c.comp_continuous (by fun_prop) (fun w => ⟨by simpa using hz.1,mem_univ _⟩)
  simp [sample, cont]

private theorem partial_smooth (st : s < H) (c : ContDiffOn ℝ ∞ F (region s H))
    (p : SpaceTime) : ContDiffOn ℝ ∞ (partialField s H F p) (region s H) :=
  ((contDiffOn_succ_iff_fderiv_apply (n := ∞)
    ((uniqueDiffOn_Icc st).prod uniqueDiffOn_univ)).mp c).2.2 p

variable {l r : ℝ} {z : ℝ → SpaceTime} {p : SpaceTime}

private theorem sample_cont (c : ContinuousOn F (region s H)) (cz : ContinuousOn z (Icc l r))
    (range : MapsTo z (Icc l r) (region s H)) :
    ContinuousOn (fun y : ℝ × ↥cube => sample F (z y.1) y.2) (Icc l r ×ˢ univ) := by
  have e : ContinuousOn (fun y : ℝ × ↥cube => z y.1 + (0,y.2.val)) (Icc l r ×ˢ univ) :=
    (cz.comp continuousOn_fst mapsTo_fst_prod).add
      (continuousOn_const.prodMk (continuous_subtype_val.comp continuous_snd).continuousOn)
  apply (c.comp e (fun y hy => ⟨by simpa using (range hy.1).1, mem_univ _⟩)).congr
  exact fun y hy => sample_val c (range hy.1) y.2

private theorem curve (st : s < H) (c : ContDiffOn ℝ ∞ F (region s H))
    (range : MapsTo z (Icc l r) (region s H))
    (dz : ∀ t ∈ Icc l r, HasDerivWithinAt z p (Icc l r) t)
    (k : Lattice) (t : ℝ) (ht : t ∈ Icc l r) :
    HasDerivWithinAt (fun y => read k (sample F (z y)))
      (read k (sample (partialField s H F p) (z t))) (Icc l r) t := by
  have cz : ContinuousOn z (Icc l r) := fun y hy => (dz y hy).continuousWithinAt
  have C := (partial_smooth st c p).continuousOn
  apply (read k).hasFDerivAt.comp_hasDerivWithinAt t
  refine box_derivative (f := fun y => sample F (z y))
    (g := fun y => sample (partialField s H F p) (z y))
    (sample_cont c.continuousOn cz range) (sample_cont C cz range) ?_ t ht
  intro y hy w
  have maps : MapsTo (fun x => z x + (0,w.val)) (Icc l r) (region s H) :=
    fun x hx => ⟨by simpa using (range hx).1,mem_univ _⟩
  rw [sample_val C (range hy)]
  exact (((c.differentiableOn (by simp) _ (maps hy)).hasFDerivWithinAt).comp_hasDerivWithinAt y
    ((dz y hy).add_const (0,w.val)) maps).congr
      (fun x hx => sample_val c.continuousOn (range hx) w)
      (sample_val c.continuousOn (range hy) w)

private structure Represents (s H : ℝ) (a : ℝ → Lattice → ℂ) (F : Field) : Prop where
  smooth : ContDiffOn ℝ ∞ F (region s H)
  shift : ∀ t ∈ Icc s H, ∀ x k, read k (sample F (t,x)) = character k x * a t k

private theorem Represents.zero (h : Represents s H a F) (t : ℝ) (ht : t ∈ Icc s H) (k) :
    read k (sample F (t,0)) = a t k := by
  simpa [character,angle] using h.shift t ht 0 k

private theorem Represents.space (h : Represents s H a F) (st : s < H) (j : Fin 3) :
    Represents s H (fun t k => symbol j k * a t k)
      (partialField s H F (0,Pi.single j 1)) := by
  refine ⟨partial_smooth st h.smooth _, ?_⟩
  intro t ht x k
  let z (r : ℝ) : SpaceTime := (t, line x j r)
  have dz (r : ℝ) : HasDerivAt z (0,Pi.single j 1) r := by
    have e : line x j = (fun y : ℝ => x + y • (Pi.single j 1 : Point)) := by
      funext y i
      simp [line, Pi.single_apply]
    apply (hasDerivAt_const r t).prodMk
    rw [e]
    simpa using ((hasDerivAt_id' r).smul_const (Pi.single j 1 : Point)).const_add x
  have ez : z 0 = (t,x) := by
    have eq : line x j 0 = x := by funext i; simp [line]
    simp [z,eq]
  have left := curve (l := -1) (r := 1) (z := z) st h.smooth
    (fun _ _ => ⟨ht,mem_univ _⟩) (fun r _ => (dz r).hasDerivWithinAt) k 0 (by constructor <;> norm_num)
  rw [ez] at left
  have e (r : ℝ) : read k (sample F (z r)) = character k (line x j r) * a t k :=
    h.shift t ht _ _
  have shift (r : ℝ) : angle k (line x j r) = angle k x + vector k j * r := by
    simp [angle,line,mul_add,Finset.sum_add_distrib,mul_ite]
  have de : HasDerivAt (fun r : ℝ => angle k x + vector k j * r) (vector k j) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).const_mul (vector k j)).const_add (angle k x))
  apply (left.hasDerivAt (Icc_mem_nhds (by norm_num) (by norm_num))).unique
  simp_rw [e, character, shift]
  simpa [symbol,mul_assoc] using ((de.ofReal_comp.const_mul Complex.I).cexp.mul_const (a t k))

private theorem Represents.time (h : Represents s H a F) (st : s < H) :
    ∃ b : ℝ → Lattice → ℂ, Represents s H b (partialField s H F (1,0)) ∧
      ∀ t ∈ Icc s H, ∀ k, HasDerivWithinAt (fun r => a r k) (b t k) (Icc s H) t := by
  let b t k := read k (sample (partialField s H F (1,0)) (t,0))
  have d (t : ℝ) (ht : t ∈ Icc s H) (k : Lattice) (x : Point) :=
    curve (l := s) (r := H) (z := fun r => (r,x)) st h.smooth
      (fun _ hr => ⟨hr,mem_univ _⟩)
      (fun r _ => ((hasDerivAt_id' r).prodMk (hasDerivAt_const r x)).hasDerivWithinAt) k t ht
  have db (t) (ht : t ∈ Icc s H) (k) :
      HasDerivWithinAt (fun r => a r k) (b t k) (Icc s H) t :=
    (d t ht k 0).congr (fun r hr => (h.zero r hr k).symm) (h.zero t ht k).symm
  refine ⟨b,⟨partial_smooth st h.smooth _, ?_⟩,db⟩
  intro t ht x k
  exact (uniqueDiffOn_Icc st t ht).eq_deriv _ (d t ht k x)
    (((db t ht k).const_mul (character k x)).congr (fun r hr => h.shift r hr x k) (h.shift t ht x k))

private theorem Represents.rapid (h : Represents s H a F) (st : s < H) : Rapid (Icc s H) a := by
  intro n
  induction n generalizing F a with
  | zero =>
    have c : ContinuousOn (fun t => sample F (t,0)) (Icc s H) :=
      box_continuous (sample_cont (z := fun r => (r,0)) h.smooth.continuousOn
        (continuousOn_id.prodMk continuousOn_const) (fun r hr => ⟨hr,mem_univ _⟩))
    obtain ⟨B,b⟩ := isCompact_Icc.bddAbove_image c.norm
    refine ⟨B, fun t ht k => ?_⟩
    rw [pow_zero,one_mul,← h.zero t ht k]
    exact (bound k _).trans (b (mem_image_of_mem _ ht))
  | succ n ih =>
    choose C le using fun j => ih (h.space st j)
    obtain ⟨M,cap⟩ := Finite.bddAbove_range C
    refine ⟨3 * M, fun t ht k => ?_⟩
    have coord (j) : length k ^ n * ‖a t k‖ * ‖vector k j‖ ≤ M := by
      have e := (le j t ht k).trans (cap (mem_range_self j))
      simpa only [norm_mul, symbol, Complex.norm_I, one_mul, Complex.norm_real, mul_assoc,
        mul_comm ‖a t k‖] using e
    have tri : length k ≤ ∑ j, ‖vector k j‖ := by
      rw [length, EuclideanSpace.norm_eq]
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      nlinarith [mul_nonneg (norm_nonneg (vector k 0)) (norm_nonneg (vector k 1)),
        mul_nonneg (norm_nonneg (vector k 0)) (norm_nonneg (vector k 2)),
        mul_nonneg (norm_nonneg (vector k 1)) (norm_nonneg (vector k 2))]
    rw [pow_succ, mul_right_comm]
    apply (mul_le_mul_of_nonneg_left tri
      (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))).trans
    rw [Finset.mul_sum]
    simpa only [length, Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => coord j)

private theorem Represents.rows (h : Represents s H a F) (st : s < H) :
    ∀ n, Rows (Icc s H) n a := by
  intro n
  induction n generalizing F a with
  | zero =>
    obtain ⟨_,_,d⟩ := h.time st
    exact ⟨h.rapid st, fun k t ht => (d t ht k).continuousWithinAt⟩
  | succ n ih =>
    obtain ⟨_,r,d⟩ := h.time st
    exact ⟨h.rapid st,_,ih r,d⟩

end
end APulso.Extract

namespace APulso
open Toromi Toromi.Sobolev Toromi.TorusSeries Set Extract
open scoped ContDiff

/-- The translation law alone gives spatial decay before summability
or pointwise Fourier inversion has been established. -/
theorem rapid_of_translated_read {F : Point → ℂ} {a : Lattice → ℂ}
    (smooth : ContDiff ℝ ∞ F)
    (shift : ∀ x k (f : C(↥Extract.cube, ℂ)), (∀ w, f w = F (x + w.val)) →
      read k f = character k x * a k) :
    Rapid (Icc 0 1) (fun _ => a) := by
  have sm : ContDiffOn ℝ ∞ (fun z : ℝ × Point => F z.2) (region 0 1) :=
    (smooth.comp contDiff_snd).contDiffOn
  apply Represents.rapid (F := fun z => F z.2) _ zero_lt_one
  refine ⟨sm, fun t ht x k => shift x k _ ?_⟩
  intro w
  rw [sample_val sm.continuousOn (show (t,x) ∈ region 0 1 from ⟨ht,mem_univ _⟩)]
  rfl

theorem smooth_coefficients {s H : ℝ} {a : ℝ → Lattice → ℂ} (st : s < H)
    (sm : ∀ t ∈ Icc s H, Summable (fun k => ‖a t k‖))
    (phys : ContDiffOn ℝ ∞ (fun z : ℝ × Point => series (a z.1) z.2) (Icc s H ×ˢ univ)) :
    ∀ n, Rows (Icc s H) n a := by
  apply Represents.rows (F := fun z => series (a z.1) z.2) _ st
  refine ⟨phys, fun t ht x k => shifted (sm t ht) k x _ ?_⟩
  intro w
  rw [sample_val phys.continuousOn (show (t,x) ∈ region s H from ⟨ht,mem_univ _⟩)]
  simp

end APulso
