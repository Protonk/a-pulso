import APulso.CompanyRates

/-! Set aside four lots of at most Z/32. Bounding U/v before the
time integrations lets us compare the common readings with the original
rectangle point by point. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

open Real

private theorem trim_one {F : Finset Lattice} {q f : Lattice → ℝ} {Z c : ℝ}
    (cp : 0 < c) (nn : ∀ i ∈ F, 0 ≤ f i) (bill : (∑ i ∈ F, f i) ≤ c*(Z/32)) :
    ∃ G ⊆ F, (∀ p ∈ G, f p ≤ c*q p) ∧ (∑ p ∈ F, q p) ≤ (∑ p ∈ G, q p) + Z/32 := by
  refine retain_rows F q (fun p => f p ≤ c*q p) _ ?_
  intro G sub bad
  apply le_of_mul_le_mul_left _ cp
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun i hi => (lt_of_not_ge (bad i hi)).le).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => nn i hi)).trans bill)

theorem company_trim {F : Finset Lattice} {q v U Y : Lattice → ℝ}
    {σ C K L N Z D h : ℝ}
    (sp : 0 < σ) (cp : 0 < C) (lp : 0 < L) (np : 0 < N) (zp : 0 < Z) (dp : 0 < D)
    (hp : 0 < h) (size : (F.card : ℝ) ≤ (5*N)^3)
    (vp : ∀ i ∈ F, 0 < v i) (qp : ∀ i ∈ F, 0 < q i) (up : ∀ i ∈ F, 0 < U i)
    (yn : ∀ i ∈ F, 0 ≤ Y i) (mass : Z/4 ≤ ∑ i ∈ F, q i) (moment : (∑ i ∈ F, q i^2/v i) ≤ D)
    (bill : (∑ i ∈ F, U i^2/v i) ≤ (4*C^2+4*C*K^2)*L^2*N)
    (cost : (∑ i ∈ F, Y i/v i) ≤ h*(4*C*L^2*N^3)) :
    let M := 32*√(D*((4*C^2+4*C*K^2)*L^2*N))/Z
    let B := (512*C/σ)*h*L^2*N^3/Z
    ∃ J ⊆ F, Z/8 ≤ (∑ i ∈ J, q i) ∧ (∀ i ∈ J, q i ≤ 32*(D/Z)*v i) ∧
      (∀ i ∈ J, Z ≤ 128000*(D/Z)*N^3*v i) ∧ (∀ i ∈ J, U i ≤ M*v i) ∧
      ∀ i ∈ J, Y i/v i ≤ σ/4*B*q i := by
  let M := 32*√(D*((4*C^2+4*C*K^2)*L^2*N))/Z
  let B := (512*C/σ)*h*L^2*N^3/Z
  have bp : 0 < B := by unfold B; positivity
  have mp : 0 < M := by unfold M; positivity
  obtain ⟨S,sf,ratio,h₁⟩ := trim_one (q := q) (f := fun i => q i^2/v i) (Z := Z)
    (by positivity : 0 < 32*(D/Z)) (fun i hi => div_nonneg (sq_nonneg _) (vp i hi).le)
    (moment.trans_eq (by field_simp))
  have rel (i) (hi : i ∈ S) : q i ≤ 32*(D/Z)*v i := by
    apply le_of_mul_le_mul_right _ (qp i (sf hi))
    rw [← sq]
    exact ((div_le_iff₀ (vp i (sf hi))).mp (ratio i hi)).trans_eq (by ring)

  have count : (∑ _i ∈ S, (1:ℝ)) ≤ 4000*N^3/Z*(Z/32) := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_one]
    exact ((Nat.cast_le.mpr (Finset.card_le_card sf)).trans size).trans_eq (by field_simp; ring)
  obtain ⟨T,ts,lo,h₂⟩ := trim_one (q := q) (f := fun _ => 1) (Z := Z)
    (by positivity : 0 < 4000*N^3/Z) (fun _ _ => zero_le_one) count
  have cs : (∑ i ∈ T, q i*U i/v i)^2 ≤ D*((4*C^2+4*C*K^2)*L^2*N) := by
    have tf := ts.trans sf
    have nn (i) (hi : i ∈ F) := div_nonneg (sq_nonneg (q i)) (vp i hi).le
    have nn' (i) (hi : i ∈ F) := div_nonneg (sq_nonneg (U i)) (vp i hi).le
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul T (fun i hi => nn i (tf hi))
      (fun i hi => nn' i (tf hi)) (fun _ _ => by rw [div_pow,mul_pow,div_mul_div_comm,← sq])).trans ?_
    exact mul_le_mul ((Finset.sum_le_sum_of_subset_of_nonneg tf (fun i hi _ => nn i hi)).trans moment)
      ((Finset.sum_le_sum_of_subset_of_nonneg tf (fun i hi _ => nn' i hi)).trans bill)
      (Finset.sum_nonneg fun i hi => nn' i (tf hi)) dp.le
  obtain ⟨E,et,norm,h₃⟩ := trim_one (q := q) (f := fun i => q i*U i/v i) (Z := Z) mp
    (fun i hi => div_nonneg (mul_nonneg (qp i (sf (ts hi))).le (up i (sf (ts hi))).le)
      (vp i (sf (ts hi))).le)
    ((Real.le_sqrt_of_sq_le cs).trans_eq (by unfold M; field_simp))
  have ef := (et.trans ts).trans sf
  have yn' (i) (hi : i ∈ F) := div_nonneg (yn i hi) (vp i hi).le
  obtain ⟨J,je,cap,h₄⟩ := trim_one (q := q) (f := fun i => Y i/v i) (Z := Z)
    (by positivity : 0 < σ/4*B) (fun i hi => yn' i (ef hi))
    ((Finset.sum_le_sum_of_subset_of_nonneg ef (fun i hi _ => yn' i hi)).trans
      (cost.trans_eq (by unfold B; field_simp; ring)))

  refine ⟨J,je.trans ef,by linarith only [mass,h₁,h₂,h₃,h₄],
    fun i hi => rel i (ts (et (je hi))),?_,?_,cap⟩
  · intro i hi
    have bound := (lo i (et (je hi))).trans (mul_le_mul_of_nonneg_left
      (rel i (ts (et (je hi)))) (by positivity))
    exact (one_mul Z).symm.le.trans ((mul_le_mul_of_nonneg_right bound zp.le).trans_eq
      (by field_simp; ring))
  · intro i hi
    apply le_of_mul_le_mul_left _ (qp i (ef (je hi)))
    exact ((div_le_iff₀ (vp i (ef (je hi)))).mp (norm i (je hi))).trans_eq (by ring)

end
end APulso.CutFlow
