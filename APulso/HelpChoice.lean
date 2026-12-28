import APulso.HelpBalance

/-! Prescribe a finite list of derivatives without changing the central
velocity. For the last derivative even the magnitudes of the outer
coefficients can be fixed. Only their common phase varies. -/

namespace APulso.Interference.Cosine.Profile
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open APulso.Brocot Set Filter Topology
noncomputable section

variable {a : ℝ} {n : ℕ}

/-- Each new pair preserves all the choices made so far. -/
theorem prescribe (ha : 0 < a) (hn : 2 ≤ n) (f : ℕ → ℝ) :
    ∃ p : Profile, p.width ≤ n ∧ p.Agrees a ∧
      (∀ t, 0 ≤ t → (p.coast t).val (V 0) = ((core a).coast t).val (V 0)) ∧
      ∀ l, 2 ≤ l → l < n → p.order l 0 = f l := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨core a,le_rfl,fun _ _ => rfl,fun _ _ => rfl,by intros; omega⟩
  | succ n hn ih =>
    obtain ⟨p,w,h,movie,early⟩ := ih
    let z := p.correction n (f n - p.order n 0)
    refine ⟨p.edit (n+1) z,max_le (by omega) le_rfl,h.edit (by omega) z,
      fun t ht => (p.edit_film _ z t ht).trans (movie t ht),?_⟩
    intro l lo hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact (p.lower_orders _ _ _ lt).trans (early l lo lt)
    unfold z
    rw [p.correction_add _ (by rw [h.occupied]; exact_mod_cast ha.ne')]
    ring

variable (p : Profile) (n : ℕ)

/-- The numerator runs along a semicircle with real part r minus
the contribution already made by the inner rows. -/
def arc (r : ℝ) : ℂ :=
  let x := r - p.order n 0
  let R := |p.order n 0| + 1
  ((x : ℂ) + Real.sqrt (R^2 - x^2) * Complex.I) / (star (p.c 0) * (-Complex.I)^(n+1))

theorem arc_cont : Continuous (p.arc n) := by
  unfold arc
  fun_prop

theorem arc_norm {r : ℝ} (hr : |r| ≤ 1) :
    ‖p.arc n r‖ = (|p.order n 0| + 1) / ‖p.c 0‖ := by
  have bound : |r - p.order n 0| ≤ |p.order n 0| + 1 :=
    (abs_sub _ _).trans (by linarith)
  have sq := sub_nonneg.mpr (sq_le_sq.mpr (bound.trans (le_abs_self _)))
  unfold arc
  dsimp only
  rw [norm_div,norm_mul,norm_pow,norm_neg,Complex.norm_I,one_pow,mul_one,norm_star]
  congr 1
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [Complex.mul_re,Complex.mul_im,Real.mul_self_sqrt sq]
  ring

def vary (r : ℝ) := p.edit (n+1) (p.arc n r)

theorem vary_order (h : p.c 0 ≠ 0) (r : ℝ) : (p.vary n r).order n 0 = r := by
  rw [vary,next_order,← mul_assoc]
  unfold arc
  dsimp only
  rw [mul_div_cancel₀ _ (by simp [h])]
  simp [Complex.mul_re]

theorem vary_norm (hw : p.width ≤ n) {r s : ℝ} (hr : |r| ≤ 1) (hs : |s| ≤ 1) (k : Lattice) :
    ‖(p.vary n r).state.val k‖ = ‖(p.vary n s).state.val k‖ :=
  p.edit_norm (Nat.lt_succ_of_le hw) ((p.arc_norm n hr).trans (p.arc_norm n hs).symm) k

theorem decision {u : Profile} {r : ℝ} (ha : 0 < a) (five : u.Agrees a)
    (start : ∀ l < n, u.order l 0 = 0) (hit : u.order n 0 = r) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < gain (u.coast t) (V 0) ∧
      rowWork (u.coast t) (V (-1)) < 0 ∧
      (0 < r → u.HasDonor t) ∧ (r < 0 → ¬u.HasDonor t) := by
  rcases lt_trichotomy r 0 with neg|zero|pos
  · filter_upwards [five.opening ha,u.negative start (hit.trans_lt neg)] with t o d
    exact ⟨o.1,o.2.1,fun h => (neg.not_gt h).elim,fun _ h => d.not_gt (o.2.2.2.mp h)⟩
  · filter_upwards [five.opening ha] with t o
    exact ⟨o.1,o.2.1,fun h => (zero.not_gt h).elim,fun h => (zero.not_lt h).elim⟩
  · filter_upwards [five.opening ha,u.positive start (pos.trans_eq hit.symm)] with t o d
    exact ⟨o.1,o.2.1,fun _ => o.2.2.2.mpr d,fun h => (pos.not_gt h).elim⟩

/-- Zero is included. At that parameter we assert one further vanishing
derivative and draw no conclusion about a later sign. -/
theorem fixed_centre (ha : 0 < a) (hn : 2 ≤ n) :
    ∃ b : Profile, b.width ≤ n ∧
      ∀ r : ℝ, let u := b.vary n r
        u.Agrees a ∧
        (∀ t, 0 ≤ t → (u.coast t).val (V 0) = ((core a).coast t).val (V 0)) ∧
        (∀ l < n, u.order l 0 = 0) ∧ u.order n 0 = r ∧
        ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < gain (u.coast t) (V 0) ∧
          rowWork (u.coast t) (V (-1)) < 0 ∧
          (0 < r → u.HasDonor t) ∧ (r < 0 → ¬u.HasDonor t) := by
  obtain ⟨b,w,h,movie,early⟩ := prescribe ha hn (fun _ => 0)
  refine ⟨b,w,?_⟩
  intro r
  let u := b.vary n r
  have five : u.Agrees a := h.edit (by omega) _
  have start : ∀ l < n, u.order l 0 = 0 := by
    intro l hl
    refine (b.lower_orders n _ l hl).trans ?_
    by_cases lo : 2 ≤ l
    · exact early l lo hl
    interval_cases l
    · exact h.quiet.1
    · exact h.quiet.2
  have hit : u.order n 0 = r :=
    b.vary_order n (by rw [h.occupied]; exact_mod_cast ha.ne') r
  refine ⟨five,fun t ht => (b.edit_film _ _ _ ht).trans (movie t ht),start,hit,?_⟩
  exact decision n ha five start hit

end
end APulso.Interference.Cosine.Profile
