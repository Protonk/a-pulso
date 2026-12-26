import APulso.VerticalReading

/-! A purely horizontal field supported on the horizontal plane stays
there. Consequently the strict vertical comparison needs only opening
data, with no support test on the subsequent coast. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.GlobalControl
open Toromi.SuccessorProcedure Toromi.Lifetime Set
noncomputable section

structure Planar (u : Coeffs) : Prop where
  plane : ∀ k : Lattice, k.2.2 ≠ 0 → u k = 0
  flat : ∀ k, u k 2 = 0

namespace Planar

theorem nonlinear {a : State} (ha : Planar a.val) : Planar (bilinear a.val a.val) := by
  have off (k : Lattice) (hk : k.2.2 ≠ 0) : bilinear a.val a.val k = 0 := by
    have vanish (p : Lattice) : advectTerm a.val a.val k p = 0 := by
      by_cases hp : p.2.2 = 0
      · have h : (k-p).2.2 ≠ 0 := by simpa [hp] using hk
        simp [advectTerm, ha.plane _ h]
      · simp [advectTerm, ha.plane _ hp]
    simp [bilinear, vanish, projection]
  refine ⟨off, ?_⟩
  intro k
  by_cases hk : k.2.2 = 0
  · have conv := convolution_converges (lower_order a.property.1.1 (by decide) a.property.2)
      (lower_order a.property.1.1 (by decide) a.property.2) k
    let read := PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => ℂ) 2
    have hz : (∑' p, advectTerm a.val a.val k p) 2 = 0 := by
      change read (∑' p, advectTerm a.val a.val k p) = 0
      rw [read.map_tsum conv]
      change (∑' p, advectTerm a.val a.val k p 2) = 0
      simp [advectTerm, ha.flat]
    simp [bilinear, projection, freq, hk, hz]
  · simp [off k hk]

private def keep (k : Lattice) : CVec →L[ℝ] CVec :=
  if k.2.2 = 0 then Vertical.remainder k else 0

private theorem keep_on {k : Lattice} (hk : k.2.2 = 0) (v : CVec) :
    keep k v = WithLp.toLp 2 ![v 0, v 1, 0] := by
  rw [keep, if_pos hk]
  change (if k.2.2 = 0 then WithLp.toLp 2 ![v 0, v 1, 0] else v) = _
  rw [if_pos hk]

private theorem fixed {f : Coeffs} (hf : Planar f) (k : Lattice) : keep k (f k) = f k := by
  by_cases hk : k.2.2 = 0
  · rw [keep_on hk]
    ext i; fin_cases i <;> simp [hf.flat]
  · rw [hf.plane k hk, map_zero]

private theorem keep_bound (k : Lattice) (v : CVec) : ‖keep k v‖ ≤ ‖v‖ := by
  unfold keep
  split
  · exact Vertical.remainder_norm _ _
  · simp

private theorem error_bound (k : Lattice) (v : CVec) : ‖v - keep k v‖ ≤ ‖v‖ := by
  by_cases hk : k.2.2 = 0
  · rw [keep_on hk, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    simp [Fin.sum_univ_three]
    positivity
  · simp [keep, hk]

private def part (a : State) : State := by
  refine ⟨fun k => keep k (a.val k), ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [a.property.1.1, map_zero]
  · intro k
    by_cases h : k.2.2 = 0
    · simp only [keep, Prod.snd_neg, h, neg_zero, if_true]
      exact (Vertical.residual a).property.1.2.1 k
    · ext i; simp [keep, h, conjVec]
  · intro k
    by_cases h : k.2.2 = 0
    · simp only [keep, if_pos h]
      exact (Vertical.residual a).property.1.2.2 k
    · simp [keep, h]
  · apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ a.property.2
    intro k
    exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (keep_bound k _) (pow_nonneg (norm_nonneg _) _)) _

private theorem projected (a : State) : Planar (part a).val := by
  constructor
  · intro k hk
    change keep k _ = 0
    simp [keep, hk]
  · intro k
    change keep k _ 2 = 0
    by_cases hk : k.2.2 = 0
    · simp [keep_on hk]
    · simp [keep, hk]

private theorem part_cont {u : ℝ → State} {I : Set ℝ}
    (cu : ContinuousOn (fun t => hilbert3 (u t)) I) :
    ContinuousOn (fun t => hilbert3 (part (u t))) I := by
  let P : Hilbert →L[ℝ] Hilbert := lp.mapCLM 2 keep zero_le_one
    (fun k => (keep k).opNorm_le_bound zero_le_one (fun x => (keep_bound _ _).trans_eq (one_mul _).symm))
  apply (P.continuous.comp_continuousOn cu).congr
  intro t _
  exact lp.ext (funext fun k => ((keep k).map_smul (length k ^ 3) ((u t).val k)).symm)

private def defect (u : State) (k : Lattice) : CVec :=
  let n := bilinear u.val u.val k
  n - keep k n

private theorem price (u : State) :
    let e := u.val - (part u).val
    NegativeBound (defect u) ((wiener (part u).val + wiener e / 2) * wiener e) := by
  intro e S
  have bound := wiener_difference u (part u)
  refine le_trans ?_ (le_trans (NegativeBound.of_sum bound.1 bound.2 S) ?_)
  · apply Finset.sum_le_sum
    intro k _
    have h := error_bound k (bilinear u.val u.val k - bilinear (part u).val (part u).val k)
    rw [map_sub, (projected u).nonlinear.fixed, sub_sub_sub_cancel_right] at h
    exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (norm_nonneg _))
  · exact le_of_eq (by unfold e; ring)

end Planar
open Planar

/-- Planar initial data and a planar source give a planar velocity
at every time of a regular arc. -/
theorem Arc.planar {u : ℝ → State} {f : ℝ → Coeffs} {s t : ℝ} (hu : Arc u f s t)
    (init : Planar (u s).val) (src : ∀ x ∈ Ico s t, Planar (f x)) :
    ∀ x ∈ Icc s t, Planar (u x).val := by
  let q x := part (u x)
  let e x := stateDifference (u x) (q x)
  have cq := part_cont hu.regular
  have ce := difference_cont hu.regular cq
  have we := (difference_masses hu.regular cq).2.1
  have wq := (path_masses cq (fun x _ => (q x).property.1.1) (fun _ _ _ => rfl)).2.1
  obtain ⟨K, upper⟩ := isCompact_Icc.bddAbove_image (wq.add (we.div_const 2))
  have zero : ∀ x ∈ Icc s t, minusOne (e x).val = 0 := by
    apply heat_error_zero (n := fun y => Planar.defect (u y)) (K := K) ce
    · intro x hx k
      have d := hu.equation x hx k
      have de := d.sub ((keep k).hasFDerivAt.comp_hasDerivWithinAt x d)
      convert! de using 1
      change (-(length k)^2) • ((u x).val k - keep k ((u x).val k)) + _ = _
      simp only [Planar.defect, vectorField, PeriodicStability.laplacian, one_smul, map_add,
        map_smul, (src x hx).fixed, smul_sub]
      abel
    · intro x hx
      apply (price (u x)).mono
      exact mul_le_mul_of_nonneg_right (upper (mem_image_of_mem _ ⟨hx.1, hx.2.le⟩))
        (tsum_nonneg (fun _ => norm_nonneg _))
    · exact funext (fun k => sub_eq_zero.mpr (init.fixed k).symm)
  intro x hx
  have eq : u x = q x := (minusOne_sub_eq_zero_iff _ _).mp (zero x hx)
  rw [eq]
  exact projected _

/-- The support conditions on the opening field alone suffice for
strict comparison whenever the reference reading is positive. -/
theorem observable_lt_of_planar {a b : State} (hb : 0 < observable b)
    (plane : ∀ k : Lattice, k.2.2 ≠ 0 → b.val k = 0) (flat : ∀ k, b.val k 2 = 0)
    (gap : Vertical (a.val - b.val)) (ne : a ≠ b) : observable a < observable b := by
  have persists (t : ℝ) (live : t ∈ (flowPrefix b).attained) :
      Planar (PeriodicIVP.flow.value b t).val :=
    (Arc.of_coast live).planar (by rw [PeriodicIVP.flow.initial]; exact ⟨plane, flat⟩)
      (fun _ _ => ⟨fun _ _ => rfl, fun _ => rfl⟩) t (right_mem_Icc.mpr live.1)
  exact observable_lt_of_vertical hb (fun t ht => (persists t ht).plane)
    (fun t ht => (persists t ht).flat) gap ne

end
end APulso
