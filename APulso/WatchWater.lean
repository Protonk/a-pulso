import APulso.Excursion

/-! Four pairs at the same Laplacian eigenvalue. The clock used by
the action, and even the switch-off observable at every instant, see
only the sum of the four absolute amplitudes. -/

namespace APulso.WatchWater
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Toromi.GlobalControl Set Real
open scoped InnerProductSpace
noncomputable section

abbrev Amplitudes := Fin 4 → ℝ

def key : Fin 4 → Lattice := ![(1,2,0), (1,-2,0), (2,1,0), (2,-1,0)]

def mode (i : Fin 4) : Wave.Mode where
  k := key i
  nz := by revert i; decide
  v := Nine.xMode.v
  real := Nine.xMode.real
  div := by fin_cases i <;> simp [key, Nine.xMode, freq, PiLp.inner_apply, Fin.sum_univ_three]

theorem radius (i : Fin 4) : length (key i) = √5 := by
  fin_cases i <;> norm_num [key, length, vector, EuclideanSpace.norm_eq, Fin.sum_univ_three,
    Matrix.cons_val_two]

def signed (p : Fin 4 × Bool) := if p.2 then key p.1 else -key p.1

theorem distinct : Function.Injective signed := by
  intro p q
  revert p q
  decide

def water (a : Amplitudes) : State :=
  addKick (addKick (addKick (Wave.cosine (mode 0) (a 0)) (Wave.cosine (mode 1) (a 1)))
    (Wave.cosine (mode 2) (a 2))) (Wave.cosine (mode 3) (a 3))

theorem rows (a : Amplitudes) (k : Lattice) :
    (water a).val k = ∑ i, (Wave.cosine (mode i) (a i)).val k := by
  rw [Fin.sum_univ_four]
  rfl

theorem on_key (a : Amplitudes) (p : Fin 4 × Bool) :
    (water a).val (signed p) = a p.1 • (Wave.cosine (mode p.1) 1).val (signed p) := by
  rw [rows, Finset.sum_eq_single p.1]
  · rw [Wave.cosine_scaled, Pi.smul_apply]
  · intro j _ ne
    apply Wave.rows_off
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => ne (congrArg Prod.fst (distinct (show signed p = signed (j,true) from h))).symm,
      fun h => ne (congrArg Prod.fst (distinct (show signed p = signed (j,false) from h))).symm⟩
  · simp

theorem off_key (a : Amplitudes) (k : Lattice) (off : ∀ p, signed p ≠ k) :
    (water a).val k = 0 := by
  rw [rows]
  apply Finset.sum_eq_zero
  intro i _
  apply Wave.rows_off
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨(off (i,true)).symm, (off (i,false)).symm⟩

theorem pair_norm (a : Amplitudes) (p : Fin 4 × Bool) :
    ‖(water a).val (signed p)‖ = |a p.1|/2 := by
  rw [on_key, norm_smul, Real.norm_eq_abs]
  obtain ⟨i,b⟩ := p
  cases b
  · change |a i| * ‖Wave.rows (mode i) ((1:ℂ)/2) (-(mode i).k)‖ = |a i|/2
    rw [Wave.rows_neg, norm_smul, norm_star, show ‖(mode i).v‖ = 1 from Nine.xNorm]
    norm_num; ring
  · change |a i| * ‖Wave.rows (mode i) ((1:ℂ)/2) (mode i).k‖ = |a i|/2
    rw [Wave.rows_pos, norm_smul, show ‖(mode i).v‖ = 1 from Nine.xNorm]
    norm_num; ring

theorem mass (a : Amplitudes) : wiener (water a).val = ∑ i, |a i| := by
  change (∑' k, ‖(water a).val k‖) = _
  rw [tsum_eq_sum (s := Finset.univ.image signed), Finset.sum_image distinct.injOn]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fintype.sum_bool, pair_norm, add_halves]
  · intro k hk
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hk
    exact norm_eq_zero.mpr (off_key a k hk)
private theorem transverse (p : Fin 4 × Bool) (a : Amplitudes) (k : Lattice) :
    inner ℂ (freq (signed p)) ((water a).val k) = 0 := by
  have zero : inner ℂ (freq (signed p)) Nine.xMode.v = 0 := by
    obtain ⟨i,b⟩ := p
    cases b
    · change inner ℂ (freq (-key i)) Nine.xMode.v = 0
      rw [Wave.freq_neg, inner_neg_left, show inner ℂ (freq (key i)) Nine.xMode.v = 0
        from (mode i).div, neg_zero]
    · exact (mode i).div
  rw [rows, inner_sum]
  apply Finset.sum_eq_zero
  intro i _
  change inner ℂ _ (Wave.rows (mode i) _ k) = 0
  unfold Wave.rows
  split_ifs <;> simp [inner_smul_right, show (mode i).v = Nine.xMode.v from rfl, zero]

theorem eigen (a : Amplitudes) :
    vectorField 1 (water a).val = (-(√5)^2) • (water a).val := by
  have vanish : bilinear (water a).val (water a).val = 0 := by
    funext k
    have zero (l : Lattice) : advectTerm (water a).val (water a).val k l = 0 := by
      rw [advectTerm]
      by_cases ex : ∃ p, signed p = k-l
      · obtain ⟨p,h⟩ := ex
        rw [← h, transverse, mul_zero, zero_smul]
      · rw [off_key a _ (not_exists.mp ex), smul_zero]
    simp [bilinear, zero, projection]
  funext k
  rw [vectorField, vanish, Pi.zero_apply, add_zero, one_smul, PeriodicStability.laplacian,
    Pi.smul_apply]
  by_cases ex : ∃ p, signed p = k
  · obtain ⟨⟨i,b⟩, rfl⟩ := ex
    cases b <;> simp [signed, MildState.length_neg, radius]
  · rw [off_key a _ (not_exists.mp ex), smul_zero, smul_zero]

theorem reading (a : Amplitudes) :
    observable (water a) = exp (-((wiener (water a).val / √5)^2)/2) := by
  have heat : HeatLine (√5) (water a) (fun c => water (fun i => c * a i))
      (wiener (water a).val / √5) := by
    refine ⟨by positivity, ?_, fun _ => eigen _, ?_⟩
    · intro c
      funext k
      rw [Pi.smul_apply, rows, rows, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Wave.cosine_scaled _ (c * a i), Pi.smul_apply, mul_smul, Wave.cosine_scaled _ (a i),
        Pi.smul_apply]
    · field_simp
  exact heat.reading
private theorem h3 (a : ℝ → Amplitudes) (ca : ∀ i, Continuous (fun t => a t i)) :
    Continuous (fun t => hilbert3 (water (a t))) := by
  have one (i : Fin 4) : Continuous (fun t => hilbert3 (Wave.cosine (mode i) (a t i))) := by
    apply ((ca i).smul (continuous_const (y := hilbert3 (Wave.cosine (mode i) 1)))).congr
    intro t
    apply lp.ext
    funext k
    change a t i • length k ^ 3 • (Wave.cosine (mode i) 1).val k =
      length k ^ 3 • (Wave.cosine (mode i) (a t i)).val k
    rw [Wave.cosine_scaled _ (a t i), Pi.smul_apply, smul_comm]
  have add (u v : State) : hilbert3 (addKick u v) = hilbert3 u + hilbert3 v := by
    apply lp.ext
    funext k
    exact smul_add (length k ^ 3) (u.val k) (v.val k)
  simp only [water, add]
  exact (((one 0).add (one 1)).add (one 2)).add (one 3)

theorem h5 (a : ℝ → Amplitudes) (ca : ∀ i, Continuous (fun t => a t i)) :
    Continuous (fun t => hilbert5 (water (a t))) := by
  have one (i : Fin 4) := Nine.cosine_cont (mode i) (ca i)
  have add (u v : State) : hilbert5 (addKick u v) = hilbert5 u + hilbert5 v := by
    apply lp.ext
    funext k
    exact smul_add (length k ^ 5) (u.val k) (v.val k)
  simp only [water, add]
  exact (((one 0).add (one 1)).add (one 2)).add (one 3)

/-- A prescribed differentiable motion of the four amplitudes
is an actual forced arc. -/
theorem arc (a da : ℝ → Amplitudes)
    (d : ∀ i t, HasDerivAt (fun x => a x i) (da t i) t) (s T : ℝ) :
    Arc (fun t => water (a t)) (fun t => (water (fun i => da t i + 5*a t i)).val) s T := by
  refine ⟨(h3 a (fun i => continuous_iff_continuousAt.mpr fun t =>
    (d i t).continuousAt)).continuousOn, ?_⟩
  intro t _ k
  rw [eigen, Pi.smul_apply, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  by_cases ex : ∃ p, signed p = k
  · obtain ⟨p,rfl⟩ := ex
    simp only [on_key, smul_smul, ← add_smul]
    rw [show -(5:ℝ) * a t p.1 + (da t p.1 + 5 * a t p.1) = da t p.1 by ring]
    exact ((d p.1 t).smul_const _).hasDerivWithinAt
  · simp only [fun b => off_key b k (not_exists.mp ex), smul_zero, add_zero]
    exact (hasDerivAt_const t (0 : CVec)).hasDerivWithinAt

end
end APulso.WatchWater
