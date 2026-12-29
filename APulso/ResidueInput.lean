import APulso.SquareShort

/-! A family of splits carrying a substantial share of Z requires
first moment on its distinct shorter inputs. A bound on earlier
receipts at those inputs can therefore limit the current share. -/

namespace APulso.ResidueInput
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime RelayOrders RelayPositive RelayRoots RelayInterval
open SquarePacking SquareWeights Finset
open scoped Classical
noncomputable section

variable {x : State} {Q : Set Lattice} {G F : Finset Order} {L α : ℝ}

/-- At fixed longer input q, the shorter inputs are distinct and all
lie in the ball of radius |q|. Their inverse lengths cost at most
26 |q|², turning the first moment at q into the third. -/
private theorem one_partner (x : State) (ho : Oriented F)
    (q : Lattice) (fixed : ∀ e ∈ F, other e = q) :
    (∑ e ∈ F, (length (short e))⁻¹ * y x (other e)^2) ≤ 26 * w x q^2 := by
  have inj : Set.InjOn short ↑F := by
    intro e he f hf eq
    have same := (fixed e he).trans (fixed f hf).symm
    rw [other, other, eq] at same
    exact ends_inj ho he hf (Prod.ext eq (sub_left_inj.mp same))
  have cut (p) (hp : p ∈ F.image short) : length p ≤ length q := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    rw [← fixed e he]
    exact short_le e
  have cap := SquareShort.inverse (show 0 ≤ length q from norm_nonneg _) cut
  rw [sum_image inj] at cap
  calc
    _ = (∑ e ∈ F, (length (short e))⁻¹) * y x q^2 := by
      rw [sum_mul]
      exact sum_congr rfl fun _ he => by rw [fixed _ he]
    _ ≤ 26 * length q^2 * y x q^2 := mul_le_mul_of_nonneg_right cap (sq_nonneg _)
    _ = _ := by rw [y_sq,w_sq]; ring

private theorem partners (x : State) (ho : Oriented F) :
    (∑ e ∈ F, (length (short e))⁻¹ * y x (other e)^2) ≤ 26 * Z x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (w_sum x (F.image other))
    (by norm_num : (0:ℝ) ≤ 26))
  rw [← sum_fiberwise_of_maps_to (s := F) (g := other) (t := F.image other)
    (fun _ he => mem_image_of_mem _ he), mul_sum]
  exact sum_le_sum fun q _ =>
    one_partner x (ho.subset (filter_subset _ _)) q (fun _ he => (mem_filter.mp he).2)

private theorem outputs (x : State) (ho : Oriented F) :
    (∑ e ∈ F, y x (short e)^2 * w x e.1^2) ≤ (∑ p ∈ F.image short, y x p^2) * Z x := by
  refine (RelayReuse.projection F (F.image short) (F.image Prod.fst) short Prod.fst
    (fun j => y x j^2) (fun j => w x j^2)
    (fun _ he => ⟨mem_image_of_mem _ he,mem_image_of_mem _ he⟩)
    (ends_inj ho) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_left (w_sum x _) (sum_nonneg fun _ _ => sq_nonneg _)

/-- In the paired estimate keep one power of |k| for the inequality
|k| ≤ 2 |q|. This saves a factor of four after squaring. -/
private theorem edge (h : Kept x Q G L α) (e : Order) (he : e ∈ G) :
    (c x e)^2 ≤ ((length (short e))⁻¹ * y x (other e)^2) *
      (2 * (y x (short e)^2 * w x e.1^2)) := by
  have hp := zero_lt_one.trans_le (short_one h he)
  have hk : length e.1 ≤ 2 * length (other e) :=
    (le_max_left _ _).trans (longest_le_other e)
  have nn : 0 ≤ length e.1 := norm_nonneg _
  let v := ‖x.val (short e)‖ * ‖x.val e.1‖ * ‖x.val (other e)‖
  refine (pow_le_pow_left₀ (h.positive e he).le
    ((le_abs_self _).trans (SquareChange.paired x e)) 2).trans ?_
  calc
    _ = length e.1 * (length e.1^3 * v^2) := by unfold v; ring
    _ ≤ 2 * length (other e) * (length e.1^3 * v^2) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by
      rw [y_sq,y_sq,w_sq]
      unfold v
      field_simp

/-- The shorter inputs are counted once, however many outputs they
supply. No lower bound on their individual contributions is required. -/
theorem mass (h : Kept x Q G L α) (sub : F ⊆ G) :
    (∑ e ∈ F, c x e)^2 ≤
      52 * (∑ p ∈ F.image short, length p * ‖x.val p‖^2) * Z x^2 := by
  have ho := h.oriented.subset sub
  have hn (e : Order) (_ : e ∈ F) : 0 ≤ (length (short e))⁻¹ * y x (other e)^2 :=
    mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (sq_nonneg _)
  have hp (e : Order) (_ : e ∈ F) : 0 ≤ 2 * (y x (short e)^2 * w x e.1^2) :=
    mul_nonneg zero_le_two (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul F hn hp (fun e he => edge h e (sub he))).trans ?_
  refine (mul_le_mul (partners x ho) (d := 2 * ((∑ p ∈ F.image short, y x p^2) * Z x))
    ?_ (sum_nonneg hp) (mul_nonneg (by norm_num) (Z_nn x))).trans_eq ?_
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (outputs x ho) zero_le_two
  simp only [y_sq]
  ring

end
end APulso.ResidueInput
