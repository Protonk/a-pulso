import APulso.SquareChange
import APulso.BrocotLattice
import Mathlib.Analysis.PSeries

/-! The cost of all long splits. At a fixed shorter input neither
partner nor output can repeat. An eighth power on this input lets
the high rows be summed without a logarithm in the cutoff. -/

namespace APulso.SquareLong
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Toromi.GlobalControl Brocot RelayOrders RelayPositive RelayRoots
open RelayInterval SquarePacking SquareWeights Finset
open scoped Classical
noncomputable section

variable {x : State} {P : Set Lattice} {F G : Finset Order} {e : Order} {α L b : ℝ}

/-- A summable majorant from the cube shells. -/
def surface := ∑' n : ℕ, 26 / ((n:ℝ)+1)^((5:ℝ)/4)

theorem shells (A : Finset Lattice) :
    (∑ k ∈ A, (length k)^((-13:ℝ)/4)) ≤ surface := by
  have step (m : ℕ) : (∑ k ∈ cube m, length k ^ ((-13:ℝ)/4)) ≤
      ∑ n ∈ range m, 26 / ((n:ℝ)+1)^((5:ℝ)/4) := by
    induction m with
    | zero => simp [cube,show length (0,0,0) = 0 by simp [length,vector],Real.zero_rpow (by norm_num : (-13:ℝ)/4 ≠ 0)]
    | succ m ih =>
      have h := shell_bound m (fun k => length k ^ ((-13:ℝ)/4))
        (((m:ℝ)+1)^((-13:ℝ)/4)) (by positivity) (by
          intro k hk
          apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
          simpa [hk] using radius_le k)
      rw [sum_range_succ]
      refine h.trans (add_le_add ih (le_of_eq ?_))
      rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (by positivity),
        div_eq_mul_inv 26, ← Real.rpow_neg (by positivity)]
      norm_num
  have sum : Summable (fun n : ℕ => 26 / ((n:ℝ)+1)^((5:ℝ)/4)) := by
    have h := (Real.summable_one_div_nat_rpow.mpr (by norm_num : 1 < (5:ℝ)/4)).mul_left 26
    simpa [div_eq_mul_inv] using (summable_nat_add_iff 1).mpr h
  have sub : A ⊆ cube (A.sup radius) := fun k hk => (mem_cube k _).mpr (le_sup hk)
  refine (sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => ?_)).trans
    ((step _).trans (sum.sum_le_tsum _ (fun _ _ => by positivity)))
  exact Real.rpow_nonneg (norm_nonneg _) _

private theorem weighted (x : State) (A : Finset Lattice) (nz : ∀ k ∈ A, 0 < length k) :
    (∑ p ∈ A, ‖x.val p‖ / length p ^ ((1:ℝ)/8)) ≤
      Real.sqrt surface * Real.sqrt (Z x) := by
  let t := fun k => length k ^ ((-13:ℝ)/4)
  have eq (p : Lattice) (hp : p ∈ A) :
      ‖x.val p‖ / length p ^ ((1:ℝ)/8) = Real.sqrt (t p) * w x p := by
    have h := nz p hp
    unfold w t
    rw [← mul_assoc, ← Real.sqrt_mul (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_add h, Real.sqrt_eq_rpow, ← Real.rpow_mul h.le, div_eq_mul_inv,
      ← Real.rpow_neg h.le, mul_comm]
    norm_num
  rw [sum_congr rfl eq]
  apply le_of_sq_le_sq _ (by positivity)
  have hs : 0 ≤ surface := (show 0 ≤ ∑ p ∈ A, t p from
    sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _).trans (shells A)
  rw [mul_pow, Real.sq_sqrt hs, Real.sq_sqrt (Z_nn x)]
  refine (sum_mul_sq_le_sq_mul_sq A (fun p => Real.sqrt (t p)) (w x)).trans
    (mul_le_mul ?_ (w_sum x _) (sum_nonneg fun _ _ => sq_nonneg _) hs)
  exact (sum_congr rfl (fun k _ => Real.sq_sqrt
    (show 0 ≤ t k from Real.rpow_nonneg (norm_nonneg _) _))).le.trans (shells A)

/-- Constant in the high cutoff, independent of the size of the graph. -/
def cost (α b : ℝ) :=
  2 * Real.sqrt 2 * Real.sqrt surface / (Real.sqrt α * α * b ^ ((7:ℝ)/8))

private theorem scale {S Z' C : ℝ} (ha : 0 < α) (hb : 0 < b) (hz : 0 ≤ Z')
    (hs : α * Z' < S)
    (price : (b * S ^ ((4:ℝ)/7)) ^ ((7:ℝ)/8) * C ≤
      2 * Real.sqrt 2 * (Real.sqrt surface * Real.sqrt Z') * Z') :
    C ≤ cost α b * S := by
  have sp := (mul_nonneg ha.le hz).trans_lt hs
  have le := (le_div_iff₀ ha).mpr ((mul_comm Z' α).le.trans hs.le)
  rw [Real.mul_rpow hb.le (by positivity), ← Real.rpow_mul sp.le,
      show (4:ℝ)/7 * (7/8) = 1/2 by norm_num, ← Real.sqrt_eq_rpow] at price
  apply le_of_mul_le_mul_left _ (by positivity : 0 < b^((7:ℝ)/8) * Real.sqrt S)
  refine price.trans ?_
  calc
    _ ≤ 2 * Real.sqrt 2 * (Real.sqrt surface * Real.sqrt (S/α)) * (S/α) := by gcongr
    _ = _ := by
      rw [Real.sqrt_div sp.le]
      unfold cost
      field_simp

private theorem collect (x : State) (ho : Oriented F) {v : Lattice → ℝ}
    (nn : ∀ p, 0 ≤ v p) {T : ℝ}
    (cap : ∀ e ∈ F, T * c x e ≤ 2 * Real.sqrt 2 * v (short e) * w x e.1 * w x (other e)) :
    T * (∑ e ∈ F, c x e) ≤ 2 * Real.sqrt 2 * (∑ p ∈ F.image short, v p) * Z x := by
  rw [mul_sum]
  refine (sum_le_sum cap).trans ?_
  simp only [mul_assoc, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by simpa only [mul_assoc] using SquareChange.weighted x ho v nn)
    (Real.sqrt_nonneg _)) zero_le_two

/-- All distinct positive long splits have vanishing share at a fixed date. -/
theorem tail (x : State) (ho : Oriented F) {N : ℝ}
    (pos : ∀ e ∈ F, 0 ≤ c x e) (cut : ∀ e ∈ F, N ≤ longest e) :
    N * (∑ e ∈ F, c x e) ≤ 2 * Real.sqrt 2 * wiener x.val * Z x := by
  have h := collect x ho (v := fun p => ‖x.val p‖) (fun _ => norm_nonneg _)
    (fun e he => (mul_le_mul_of_nonneg_right (cut e he) (pos e he)).trans
      (SquareChange.longest_weight x e))
  have su := (summable_masses x.property.1.1
    (lower_order x.property.1.1 (by decide : 3 ≤ 5) x.property.2)).2.1
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (su.sum_le_tsum _ (fun _ _ => norm_nonneg _))
      (by positivity)) (Z_nn x))

private theorem single (h : Kept x P G L α) (he : e ∈ G) {R : ℝ}
    (hr : 0 ≤ R) (cut : R ≤ longest e) :
    R ^ ((7:ℝ)/8) * c x e ≤ 2 * Real.sqrt 2 *
      (‖x.val (short e)‖ / length (short e) ^ ((1:ℝ)/8)) * w x e.1 * w x (other e) := by
  have hp := zero_lt_one.trans_le (short_one h he)
  have hl := zero_lt_one.trans_le (longest_one h he)
  have le : length (short e) ≤ longest e := by
    rcases short_cases e with a|a <;> rw [a.1]
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
  have step : length (short e) ^ ((1:ℝ)/8) * R ^ ((7:ℝ)/8) ≤ longest e := by
    calc
      _ ≤ longest e ^ ((1:ℝ)/8) * longest e ^ ((7:ℝ)/8) := by gcongr
      _ = _ := by rw [← Real.rpow_add hl]; norm_num
  apply le_of_mul_le_mul_left _ (by positivity : 0 < length (short e) ^ ((1:ℝ)/8))
  rw [← mul_assoc]
  exact ((mul_le_mul_of_nonneg_right step (h.positive e he).le).trans
    (SquareChange.longest_weight x e)).trans_eq (by field_simp)

/-- At the upper cutoff the half power in the input cost cancels
the half power supplied by the length of the retained splits. -/
theorem high (h : Kept x P G L α) (sub : F ⊆ G) (ha : 0 < α) (hb : 0 < b)
    (cut : ∀ e ∈ F, b * (∑ f ∈ G, c x f)^((4:ℝ)/7) ≤ longest e) :
    (∑ e ∈ F, c x e) ≤ cost α b * (∑ f ∈ G, c x f) := by
  have hs := (mul_nonneg ha.le (Z_nn x)).trans_lt h.big
  apply scale ha hb (Z_nn x) h.big
  have nz (k) (hk : k ∈ F.image short) : 0 < length k := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hk
    exact zero_lt_one.trans_le (short_one h (sub he))
  have nn (k) : 0 ≤ ‖x.val k‖ / length k ^ ((1:ℝ)/8) :=
    div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  exact (collect x (h.oriented.subset sub) nn
    (fun _ he => single h (sub he) (by positivity) (cut _ he))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (weighted x _ nz) (by positivity)) (Z_nn x))

end
end APulso.SquareLong
