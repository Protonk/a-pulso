import APulso.OrderDerivative
import APulso.RowLimits
import APulso.RowSeed
import APulso.RowTuning

/-! Three temporal derivatives of one pulse give independent columns.
Closing the direct response makes the cubic term visible in row one. -/

namespace APulso.Nine
open Toromi Toromi.SuccessorProcedure DrivenRows Filter Real Set
open scoped Topology ContDiff
noncomputable section

variable {a : ℝ → ℝ}

theorem ClosedDrive.diff (h : ClosedDrive a) (t : ℝ) :
    HasDerivAt a (deriv a t) t := (h.smooth.differentiable (by simp) t).hasDerivAt

theorem ClosedDrive.cont (h : ClosedDrive a) : Continuous (deriv a) :=
  (ContDiff.deriv' (n := ∞) (by simpa using h.smooth)).continuous

/-- Differentiating the drive shifts the three leading readings by a
triangular matrix. Its repeated diagonal entry carries a coupling from
row zero back into the driven row. -/
theorem column_deriv {s H : ℝ} (ha : ContDiff ℝ ∞ a) (h : a s = 0)
    (zero : response 2 s H (input a s) = 0) :
    order (deriv a) s 2 1 H = order a s 2 1 H +
      exp (-(H-s)) * (order a s 1 0 H + order a s 1 2 H) / 2 ∧
    order (deriv a) s 1 0 H = order a s 1 0 H ∧
    order (deriv a) s 1 2 H = -3 * order a s 1 2 H := by
  have step := order_deriv_step (fun x => (ha.differentiable (by simp) x).hasDerivAt)
    (ContDiff.deriv' (n := ∞) (by simpa using ha)).continuous h
  refine ⟨?_,?_,?_⟩
  · rw [step 1 1 H]
    norm_num [transfer]
    ring
  · rw [step 0 0 H]
    norm_num [transfer,order,zero]
  · rw [step 0 2 H]
    norm_num [transfer,order,zero]

private theorem seed_pos (ca : Continuous a)
    (nn : ∀ t, 0 ≤ response 2 (1/2) t (input a (1/2)))
    (live : 0 < response 2 (1/2) (3/4) (input a (1/2))) :
    0 < order a (1/2) 1 0 1 ∧ 0 < order a (1/2) 1 2 1 := by
  have pos (m : ℤ) (hm : m = 0 ∨ m = 2) : 0 < order a (1/2) 1 m 1 := by
    rw [order,response]
    have ct := transfer_cont (s := 1/2) (order_cont ca (1/2) 0) m
    apply intervalIntegral.integral_pos (by norm_num) (by fun_prop)
    · intro t _
      have ht := nn t
      rcases hm with rfl|rfl <;> norm_num [transfer,order] <;> positivity
    · refine ⟨3/4, by norm_num, ?_⟩
      rcases hm with rfl|rfl <;> norm_num [transfer,order] <;> positivity
  exact ⟨pos _ (.inl rfl), pos _ (.inr rfl)⟩

def column (a : ℝ → ℝ) :=
  (order a (1/2) 2 1 1, order a (1/2) 1 0 1, order a (1/2) 1 2 1)

theorem ClosedDrive.family (h : ClosedDrive a) :
    ∃ v : ℝ → ℝ → State,
      (∀ᶠ ε in 𝓝[≠] (0:ℝ), RowSystem (change (v ε) a ε) a ε (1/2) 1) ∧
      Tendsto (fun ε => (scaledF ε (v ε 1), scaledK ε (v ε 1), scaledJ ε (v ε 1)))
        (𝓝[≠] 0) (𝓝 (column a)) := by
  have st : (1/2:ℝ) ≤ 1 := by norm_num
  obtain ⟨v,hv⟩ := small_transverse h.diff h.cont (by norm_num : (0:ℝ) ≤ 1/2) st
  obtain ⟨F,K,J⟩ := row_limits h.diff hv st (h.after _ le_rfl).1 h.direct
  refine ⟨v,?_, F.prodMk_nhds (K.prodMk_nhds J)⟩
  filter_upwards [hv, small_feedback (1/2) 1] with ε x he
  exact change_system (x_arc _ _ h.diff _ _) x.path x.jump he.1

/-- The same three profiles work for all sufficiently small nonzero kicks.
The last coefficient is read at the physical frequency (1,2,0). -/
theorem row_basis :
    ∃ a b d : ℝ → ℝ, ClosedDrive a ∧ ClosedDrive b ∧ ClosedDrive d ∧
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ ε in 𝓝[≠] 0,
      ∃ p q r : ℝ, |p| ≤ δ ∧ |q| ≤ δ ∧ |r| ≤ δ ∧
      ∀ ρ : ℝ, 0 < ρ → ∀ v : ℝ → State,
        let u := mix 1 (ρ*r) (mix (ρ*p) (ρ*q) a b) d
        RowSystem (change v u ε) u ε (1/2) 1 →
        test (v 1) = 0 ∧ (row (v 1) 0).re = 0 ∧ (row (v 1) 2).re = ρ * c * ε^2 := by
  obtain ⟨g,cg,off,_,zero,nn,live,ha,hb,hd⟩ := row_seed
  refine ⟨_,_,_,ha,hb,hd,fun δ hδ => ?_⟩
  let a := deriv g
  let b := deriv a
  let d := deriv b
  let P := exp (-(1 - 1/2))
  let F := order a (1/2) 2 1 1
  let K := order a (1/2) 1 0 1
  let J := order a (1/2) 1 2 1
  obtain ⟨k,j⟩ := seed_pos cg.continuous nn live
  obtain ⟨_,K0,J0⟩ := column_deriv cg (off _ le_rfl) zero
  have kp : 0 < K := k.trans_eq K0.symm
  have jn : J ≠ 0 := J0.trans_ne (mul_ne_zero (by norm_num) j.ne')
  obtain ⟨F1,K1,J1⟩ := column_deriv ha.smooth (ha.before _ le_rfl).1 ha.direct
  obtain ⟨F2,K2,J2⟩ := column_deriv hb.smooth (hb.before _ le_rfl).1 hb.direct
  have first : column b = (F + P*(K+J)/2,K,-3*J) := by
    unfold column b a
    rw [F1,K1,J1]
  have second : column d = (F + P*(K+J)/2 + P*(K-3*J)/2,K,9*J) := by
    unfold column d b a
    rw [F2,K2,J2,F1,K1,J1]
    unfold F K J P a
    congr 2 <;> ring
  obtain ⟨x,hx,lx⟩ := ha.family
  obtain ⟨y,hy,ly⟩ := hb.family
  obtain ⟨z,hz,lz⟩ := hd.family
  rw [first] at ly
  rw [second] at lz
  obtain ⟨p,q,r,c,hc,tune⟩ := tune_rows (x := fun ε => x ε 1) (y := fun ε => y ε 1)
    (z := fun ε => z ε 1) (f := F) (p := P) (exp_pos _) kp jn hδ lx ly lz
  refine ⟨c,hc,?_⟩
  filter_upwards [hx,hy,hz,tune,small_feedback (1/2) 1] with ε X Y Z T he
  refine ⟨p ε,q ε,r ε,T.1,T.2.1,T.2.2.1,?_⟩
  intro ρ hρ v u hv
  apply T.2.2.2 ρ hρ (v 1)
  intro i
  have eq := hv.unique ((X.combine Y (ρ*p ε) (ρ*q ε)).combine Z 1 (ρ*r ε))
    (by norm_num) he.2 i
  have end_u : u 1 = 0 := by
    simp [u, mix, (ha.after _ le_rfl).1, (hb.after _ le_rfl).1, (hd.after _ le_rfl).1]
  simp only [change, row_rest end_u, row_rest (ha.after _ le_rfl).1,
    row_rest (hb.after _ le_rfl).1, row_rest (hd.after _ le_rfl).1,
    sub_zero, one_smul, Complex.real_smul, ← mul_div_assoc, ← add_div] at eq
  exact (div_left_inj' (show (ε:ℂ) ≠ 0 by exact_mod_cast he.1)).mp eq

end
end APulso.Nine
