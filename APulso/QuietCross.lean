import APulso.ReverseOrders
import APulso.ThinPlane

/-! Two pairs with the same output and decay rate. If all four pairs
formed by crossing the two representations have zero projected sum,
a pair of unequal lengths has zero projected sum too. -/

namespace APulso.FourierProducts
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open APulso.ThinPlane
open scoped InnerProductSpace
noncomputable section

variable {u : State} {p q r s : Lattice}

/-- At unequal lengths and with both rows occupied, silence forces
both transporting factors to vanish. -/
theorem quiet_iff (hp : u.val p ≠ 0) (hq : u.val q ≠ 0)
    (gap : length p ^ 2 ≠ length q ^ 2) :
    combined u p q = 0 ↔
      inner ℂ (freq q) (u.val p) = 0 ∧ inner ℂ (freq p) (u.val q) = 0 := by
  constructor
  · intro h
    have z := recover_both u p q gap
    rw [h] at z
    simp only [inner_zero_right, zero_div, zero_smul, sub_self] at z
    have dot := (both_dot u p q).1
    rw [z, inner_zero_right, eq_comm, mul_eq_zero, mul_eq_zero] at dot
    simp only [both, factor, smul_apply, innerSL_apply_apply, smul_eq_mul] at z
    rcases dot with (bad | a) | b
    · exact (neg_ne_zero.mpr Complex.I_ne_zero bad).elim
    · exact ⟨a, by simpa [a, hp] using z⟩
    · exact ⟨by simpa [b, hq] using z, b⟩
  · rintro ⟨a,b⟩
    simp [combined_eq, both, factor, a, b, projection]

private def dot (p q : Lattice) : ℤ := p.1*q.1 + p.2.1*q.2.1 + p.2.2*q.2.2

private theorem norm_sq (p : Lattice) : (dot p p : ℝ) = length p ^ 2 := by
  norm_num [dot, length, EuclideanSpace.real_norm_sq_eq, vector, Fin.sum_univ_three,
    Matrix.cons_val_two]
  ring

private theorem dot_ne {p : Lattice} (h : p ≠ 0) : dot p p ≠ 0 := by
  have e : (dot p p : ℝ) ≠ 0 := by
    rw [norm_sq]
    exact pow_ne_zero _ (zero_lt_one.trans_le (frequency_gap h)).ne'
  exact_mod_cast e

private theorem half_chord (pr : length p ^ 2 = length r ^ 2) :
    2 * dot (p-r) p = dot (p-r) (p-r) := by
  rw [← norm_sq, ← norm_sq] at pr
  have eq : dot p p = dot r r := by exact_mod_cast pr
  simp only [dot, Prod.fst_sub, Prod.snd_sub] at eq ⊢
  linear_combination eq

/-- The nonzero chord p-r = s-q has the same nonzero dot product
with p and s. Parallel p and s would therefore coincide. -/
private theorem independent (sum : p+q = r+s) (diff : p ≠ r)
    (pr : length p ^ 2 = length r ^ 2) (sq : length s ^ 2 = length q ^ 2)
    (gap : length p ^ 2 ≠ length s ^ 2) :
    det p s (cross p s) ≠ 0 := by
  have chord : p-r = s-q := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm s r, sum]
  have e := half_chord sq
  rw [← chord] at e
  have same : dot (p-r) s = dot (p-r) p := by linarith only [e, half_chord pr]
  have ne : dot (p-r) p ≠ 0 := by
    intro zero
    exact dot_ne (sub_ne_zero.mpr diff) (by rw [← half_chord pr, zero, mul_zero])
  have nz : cross p s ≠ 0 := by
    intro zero
    have triple (d : Lattice) :
        dot (cross d (cross p s)) (p+s) =
          dot d s * (dot p p + dot p s) - dot d p * (dot s s + dot p s) := by
      simp [dot, cross]
      ring
    have h := triple (p-r)
    rw [same, ← mul_sub, add_sub_add_right_eq_sub, zero] at h
    have h0 : dot (p-r) p * (dot p p - dot s s) = 0 := by
      rw [← h]
      simp [dot, cross]
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left ne)
    exact gap (by rw [← norm_sq, ← norm_sq, eq])
  rw [show det p s (cross p s) = dot (cross p s) (cross p s) by
    simp [det, cross, dot]; ring]
  exact dot_ne nz

private theorem proportional (hp : u.val p ≠ 0) (hs : u.val s ≠ 0)
    (ind : det p s (cross p s) ≠ 0)
    (zero : inner ℂ (freq s) (u.val p) = 0 ∧ inner ℂ (freq p) (u.val s) = 0) :
    ∃ a : ℂ, a ≠ 0 ∧ u.val s = a • u.val p := by
  have ne : (det p s (cross p s) : ℂ) ≠ 0 := by exact_mod_cast ind
  have normal (v : CVec) (a : inner ℂ (freq p) v = 0) (b : inner ℂ (freq s) v = 0) :
      ∃ c : ℂ, v = c • freq (cross p s) := by
    have h := cofactor p s (cross p s) v
    rw [a, b, zero_smul, zero_smul, zero_add, zero_add] at h
    exact ⟨_, by rw [← inv_smul_smul₀ ne v, h, smul_smul]⟩
  obtain ⟨a,ha⟩ := normal _ (u.property.1.2.2 p) zero.1
  obtain ⟨b,hb⟩ := normal _ zero.2 (u.property.1.2.2 s)
  have an : a ≠ 0 := fun h => hp (by rw [ha,h,zero_smul])
  have bn : b ≠ 0 := fun h => hs (by rw [hb,h,zero_smul])
  exact ⟨b/a, div_ne_zero bn an, by rw [ha,hb,smul_smul,div_mul_cancel₀ _ an]⟩

private theorem add_freq (p q : Lattice) : freq (p+q) = freq p + freq q := by
  ext i
  fin_cases i <;> simp [freq]

private theorem switch (sum : p+q = r+s) (zero : inner ℂ (freq s) (u.val p) = 0) :
    inner ℂ (freq r) (u.val p) = inner ℂ (freq q) (u.val p) := by
  have h := congrArg (fun k => inner ℂ (freq k) (u.val p)) sum
  simpa only [add_freq, inner_add_left, u.property.1.2.2, zero, zero_add, add_zero]
    using h.symm

/-- If the second input is replaced by a proportional row with the
same contraction in the first, the unprojected sum scales with it. -/
private theorem scale_second {b : ℂ} (br : u.val r = b • u.val q)
    (eq : inner ℂ (freq r) (u.val p) = inner ℂ (freq q) (u.val p)) :
    both u p r = b • both u p q := by
  rw [both, both, br, map_smul, smul_add, smul_comm b, smul_smul]
  simp [factor, eq, smul_smul]

private theorem output_line {b : ℂ} {Z : CVec} (ne : Z ≠ 0) (bn : b ≠ 0)
    (eq : both u p r = b • Z) (quiet : combined u p r = 0) :
    ∃ a : ℂ, freq (p+r) = a • Z := by
  rw [combined_eq, projection, sub_eq_zero, eq] at quiet
  generalize (inner ℂ (freq (p + r)) (b • Z) / (length (p + r) : ℂ) ^ 2) = c at quiet
  have cn : c ≠ 0 := by
    intro h
    rw [h, zero_smul] at quiet
    exact ne ((smul_eq_zero.mp quiet).resolve_left bn)
  exact ⟨c⁻¹ * b, by rw [mul_smul, quiet, inv_smul_smul₀ cn]⟩

/-- The two same-length crosses point along the same unprojected
vector. If both vanish after projection, that vector must also be
parallel to the original output. Its other contraction rules this out. -/
theorem quiet_cross_matched (hp : u.val p ≠ 0) (hq : u.val q ≠ 0)
    (hr : u.val r ≠ 0) (hs : u.val s ≠ 0)
    (sum : p+q = r+s) (pr : length p ^ 2 = length r ^ 2)
    (qs : length q ^ 2 = length s ^ 2) (gap : length p ^ 2 ≠ length q ^ 2)
    (hpr : combined u p r = 0) (hps : combined u p s = 0)
    (hqr : combined u q r = 0) (hqs : combined u q s = 0) :
    combined u p q = 0 := by
  by_cases e : p = r
  · subst r
    rwa [add_left_cancel sum]
  have sum' : q+p = s+r := by rw [add_comm q, sum, add_comm r]
  have e' : q ≠ s := fun h => e (add_right_cancel (sum.trans (by rw [h])))
  have ps : length p ^ 2 ≠ length s ^ 2 := by rwa [← qs]
  have qr : length q ^ 2 ≠ length r ^ 2 := by rw [← pr]; exact gap.symm
  have ac := (quiet_iff hp hs ps).mp hps
  have bd := (quiet_iff hq hr qr).mp hqr
  obtain ⟨a,an,ha⟩ := proportional hp hs (independent sum e pr qs.symm ps) ac
  obtain ⟨b,bn,hb⟩ := proportional hq hr (independent sum' e' qs pr.symm qr) bd
  suffices z : both u p q = 0 by simp [combined_eq, z, projection]
  by_contra nz
  have left := scale_second hb (switch sum ac.1)
  have right := scale_second ha (switch sum' bd.1)
  rw [show both u q p = both u p q by rw [both,both,add_comm]] at right
  obtain ⟨x,hx⟩ := output_line nz bn left hpr
  obtain ⟨y,hy⟩ := output_line nz an right hqs
  have twice : freq (p+r) + freq (q+s) = freq (p+q) + freq (p+q) := by
    rw [← add_freq, show p+r+(q+s) = p+q+(r+s) by abel, ← sum, add_freq]
  have h := congrArg (inner ℂ (freq p - freq q)) twice
  simp only [hx, hy, inner_add_right, inner_smul_right, (both_dot u p q).2,
    mul_zero, add_zero] at h
  have d : inner ℂ (freq p - freq q) (freq (p+q)) =
      ((length p ^ 2 - length q ^ 2 : ℝ) : ℂ) := by
    rw [← norm_sq, ← norm_sq]
    simp [dot, freq, PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_two]
    ring
  rw [d, ← two_mul] at h
  exact gap (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp
    ((mul_eq_zero.mp h.symm).resolve_left (by norm_num))))

/-- Two representations of one output at one decay rate. If the
original pair is active and either pair has unequal lengths, at least one of
the four crosses must be active, regardless of the polarizations. -/
theorem quiet_cross (hp : u.val p ≠ 0) (hq : u.val q ≠ 0)
    (hr : u.val r ≠ 0) (hs : u.val s ≠ 0)
    (sum : p+q = r+s)
    (rate : length p ^ 2 + length q ^ 2 = length r ^ 2 + length s ^ 2)
    (diff : length p ^ 2 ≠ length q ^ 2 ∨ length r ^ 2 ≠ length s ^ 2)
    (hpr : combined u p r = 0) (hps : combined u p s = 0)
    (hqr : combined u q r = 0) (hqs : combined u q s = 0) :
    combined u p q = 0 := by
  by_cases pr : length p ^ 2 = length r ^ 2
  · exact quiet_cross_matched hp hq hr hs sum pr (by linarith only [rate,pr])
      (by rcases diff with d|d <;> intro e <;> apply d <;> linarith) hpr hps hqr hqs
  by_cases ps : length p ^ 2 = length s ^ 2
  · exact quiet_cross_matched hp hq hs hr (sum.trans (add_comm r s)) ps
      (by linarith only [rate,ps])
      (by rcases diff with d|d <;> intro e <;> apply d <;> linarith) hps hpr hqs hqr
  have qr : length q ^ 2 ≠ length r ^ 2 := fun h => ps (by linarith only [rate,h])
  have qs : length q ^ 2 ≠ length s ^ 2 := fun h => pr (by linarith only [rate,h])
  have sum' : q+p = r+s := (add_comm q p).trans sum
  have a : inner ℂ (freq q) (u.val p) = 0 := by
    rw [← switch sum ((quiet_iff hp hs ps).mp hps).1]
    exact ((quiet_iff hp hr pr).mp hpr).1
  have b : inner ℂ (freq p) (u.val q) = 0 := by
    rw [← switch sum' ((quiet_iff hq hs qs).mp hqs).1]
    exact ((quiet_iff hq hr qr).mp hqr).1
  simp [combined_eq, both, factor, a, b, projection]

end
end APulso.FourierProducts
