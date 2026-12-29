import APulso.ReturnQuota

/-! Joint cost of keeping any parts of prescribed cosets modulo each
output. The choices at different outputs do not have to agree. -/

namespace APulso.ReturnQuota
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime FourierProducts Brocot Finset Filter
open scoped InnerProductSpace Classical
noncomputable section

theorem at_output (u : State) (k q : Lattice) :
    ‖incoming u k q‖ ≤ length k * (‖u.val q‖ * ‖u.val (k-q)‖) := by
  have fk : freq (k-q) + freq q = freq k := by
    ext i
    fin_cases i <;> simp [freq]
  have size : ‖freq k‖ = length k := by
    simp [length, EuclideanSpace.norm_eq, vector, freq, Fin.sum_univ_three, Complex.norm_intCast]
  have bound := norm_inner_le_norm (𝕜 := ℂ) (freq k) (u.val (k-q))
  rw [size, ← fk, inner_add_left, u.property.1.2.2, zero_add] at bound
  refine (LocalH3.projection_norm _ _).trans ?_
  rw [advectTerm, sub_sub_cancel, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul,
    mul_comm ‖u.val q‖, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right bound (norm_nonneg _)

def cost (u : State) (k : Lattice) (s : Set Lattice) : ℝ :=
  (∑' q, if q ∈ s then ‖incoming u k q‖ else (0 : ℝ)) / length k ^ 2

theorem series (u : State) (k : Lattice) (s : Set Lattice) :
    Summable (fun q => if q ∈ s then ‖incoming u k q‖ else (0 : ℝ)) := by
  exact Summable.of_nonneg_of_le (fun q => by split <;> simp)
    (fun q => by split <;> simp) (incoming_sum u k).summable.norm

theorem cost_sq (u : State) {k : Lattice} (hk : k ≠ 0) (s : Set Lattice) (R : Finset Lattice)
    (cover : ∀ q ∈ s, ∃ a ∈ R, ∃ j : ℤ, q = a + j • k) :
    cost u k s ^ 2 ≤ (16 * (R.card : ℝ) / length k ^ 4) * inputSquares u k := by
  have pos : 0 < length k := zero_lt_one.trans_le (frequency_gap hk)
  have conv := (series u k s).hasSum
  unfold cost
  refine le_of_tendsto ((conv.div_const (length k ^ 2)).pow 2) (Eventually.of_forall ?_)
  intro S
  change (∑ q ∈ S, (if q ∈ s then ‖incoming u k q‖ else (0:ℝ)) / length k ^ 2) ^ 2 ≤ _
  rw [← sum_div, ← sum_filter]
  let T := S.filter (· ∈ s)
  have h := local_bound u hk T R (fun q hq => cover q (mem_filter.mp hq).2)
  have le : ∑ q ∈ T, ‖incoming u k q‖ ≤
      length k * ∑ q ∈ T, ‖u.val q‖ * ‖u.val (k-q)‖ := by
    rw [mul_sum]
    exact sum_le_sum fun q _ => at_output u k q
  calc
    _ ≤ ((length k * ∑ q ∈ T, ‖u.val q‖ * ‖u.val (k-q)‖) / length k ^ 2)^2 :=
      pow_le_pow_left₀ (div_nonneg (sum_nonneg (fun i _ => norm_nonneg _)) (sq_nonneg _))
        (div_le_div_of_nonneg_right le (sq_nonneg _)) 2
    _ = (∑ q ∈ T, ‖u.val q‖ * ‖u.val (k-q)‖)^2 / length k ^ 2 := by field_simp
    _ ≤ _ := (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq (by ring)

theorem joint (u : State) (F : Finset Lattice) (s : Lattice → Set Lattice)
    (R : Lattice → Finset Lattice) (nz : ∀ k ∈ F, k ≠ 0)
    (cover : ∀ k ∈ F, ∀ q ∈ s k, ∃ a ∈ R k, ∃ j : ℤ, q = a + j • k) :
    (∑ k ∈ F, cost u k (s k)) ^ 2 ≤
      (∑ k ∈ F, 16 * ((R k).card : ℝ) / length k ^ 4) * (energy u * slopeSize u) := by
  have h := inputSquares_sum u
  have le : ∑ k ∈ F, inputSquares u k ≤ energy u * slopeSize u :=
    (h.summable.sum_le_tsum F (fun k _ => inputSquares_nn u k)).trans_eq h.tsum_eq
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le (by positivity))
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul F (fun k _ => by positivity)
    (fun k _ => inputSquares_nn u k) (fun k hk => cost_sq u (nz k hk) (s k) (R k) (cover k hk))

end
end APulso.ReturnQuota
