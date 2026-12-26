import APulso.DateRelease

/-! Sharp order of the common scale for observations collapsing
linearly to a positive clock. Both strict physical constraints enter
the definition of the set whose supremum is estimated. -/

namespace APulso.Slice.Late
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure Toromi.GlobalControl
open Filter Real Matrix Coalescing Set
open scoped Topology
noncomputable section

variable {n m : ℕ} {B r T : ℝ} {s : Fin (n+1) → ℝ}

/-- Positive scales chosen before the target. The profile uses the
first m+1 odd modes and must cancel the limiting amplitude. -/
def commonScales (B r : ℝ) (d : Fin m → ℝ) : Set ℝ :=
  {c | 0 < c ∧ ∀ y : Fin m → ℝ, (∀ i, |y i| ≤ 1) →
    ∃ b : Fin (m+1) → ℝ, FixedRecord B c d y (release r b)}

/-- One lower scale is actually attained. The upper bound holds for
every scale in the set, whether or not the supremum is attained. -/
theorem scale_bounds (budget : 0 < B) (hr : r ≠ 0) (small : |r| < 1/4)
    (cheap : 3 * minusOne (wind r).shear.val < allowance B)
    (ht : 0 < T) (hs : Function.Injective s) :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      h^n * lo ∈ commonScales B r (dates s T h) ∧
      ∀ c ∈ commonScales B r (dates s T h), c ≤ h^n * hi := by
  obtain ⟨a,ha,live⟩ := live_inputs (n+1) cheap
  have wind := cheap.trans_le ((min_le_right _ _).trans (sub_le_self _ (exp_pos _).le))
  obtain ⟨lim,ne⟩ := design_limit hr small wind ha.ne' live ht hs
  obtain ⟨u,v,hu,hv,i,j,bounds⟩ := matrix_bounds lim ne
  obtain ⟨δ,hδ,box⟩ := release_box (n+2) cheap
  have exactFit := design_iff B hr small wind ha.ne' live ht hs
  refine ⟨δ/v,B/u,by positivity,by positivity,?_⟩
  filter_upwards [bounds,exactFit,self_mem_nhdsWithin] with h bound eq hp
  have pos : 0 < h := hp
  constructor
  · refine ⟨by positivity,fun y hy => ?_⟩
    let b := (δ/v) • (design r a s T h *ᵥ y)
    have cap (k) : |b k| ≤ δ := by
      rw [show b k = δ/v * (design r a s T h *ᵥ y) k from rfl,abs_mul,
        abs_of_pos (div_pos hδ hv)]
      exact (mul_le_mul_of_nonneg_left (bound.2 y hy k) (by positivity : 0 ≤ δ/v)).trans_eq
        (div_mul_cancel₀ δ hv.ne')
    obtain ⟨price,floor⟩ := box b cap
    exact ⟨b,(eq b _ y).mpr ⟨price,floor,rfl⟩⟩
  rintro c ⟨cp,fit⟩
  obtain ⟨b,hb⟩ := fit (Pi.single j 1) (by intro l; simp [Pi.single_apply]; split <;> simp)
  have normalized : h^n * (c / h^n) = c := mul_div_cancel₀ _ (by positivity)
  have sol := (eq b (c / h^n) (Pi.single j 1)).mp (by rwa [normalized])
  have cap := coeff_bound hb.price i
  rw [sol.2.2,mulVec_single_one,Pi.smul_apply,smul_eq_mul,abs_mul,
    abs_of_pos (by positivity : 0 < c / h^n)] at cap
  have le : c / h^n ≤ B / u := (le_div_iff₀ hu).mpr
    ((mul_le_mul_of_nonneg_left bound.1 (by positivity : 0 ≤ c / h^n)).trans cap)
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < h^n)).mp le

open Asymptotics in
/-- With n+1 dates and n+2 odd modes, the supremum of the common
scales has order h^n. The offsets may straddle T or include zero. -/
theorem scale_order (budget : 0 < B) (hr : r ≠ 0) (small : |r| < 1/4)
    (cheap : 3 * minusOne (wind r).shear.val < allowance B)
    (ht : 0 < T) (hs : Function.Injective s) :
    (fun h => sSup (commonScales B r (dates s T h))) =Θ[𝓝[>] (0:ℝ)] (fun h => h^n) := by
  obtain ⟨lo,hi,hl,_,bound⟩ := scale_bounds budget hr small cheap ht hs
  have both : ∀ᶠ h in 𝓝[>] (0:ℝ),
      h^n * lo ≤ sSup (commonScales B r (dates s T h)) ∧
      sSup (commonScales B r (dates s T h)) ≤ h^n * hi := by
    filter_upwards [bound] with h bh
    exact ⟨le_csSup ⟨_,fun _ hz => bh.2 _ hz⟩ bh.1,csSup_le ⟨_,bh.1⟩ bh.2⟩
  constructor
  · refine isBigO_iff.mpr ⟨hi,?_⟩
    filter_upwards [both,self_mem_nhdsWithin] with h bh hp
    have h0 : 0 < h := hp
    have nn := (show 0 ≤ h^n * lo by positivity).trans bh.1
    rw [Real.norm_of_nonneg nn,Real.norm_of_nonneg (by positivity : 0 ≤ h^n),mul_comm hi]
    exact bh.2
  refine isBigO_iff.mpr ⟨lo⁻¹,?_⟩
  filter_upwards [both,self_mem_nhdsWithin] with h bh hp
  have h0 : 0 < h := hp
  have nn := (show 0 ≤ h^n * lo by positivity).trans bh.1
  rw [Real.norm_of_nonneg nn,Real.norm_of_nonneg (by positivity : 0 ≤ h^n),
    ← div_eq_inv_mul,le_div_iff₀ hl]
  exact bh.1

end
end APulso.Slice.Late
