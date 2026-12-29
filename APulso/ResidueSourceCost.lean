import APulso.ResidueSource

/-! A per-output count of shorter inputs can replace the inverse-length
assignment in the source estimate. A coefficient weight on the shorter
input allows the same argument with a more expensive input norm. -/

namespace APulso.ResidueSource
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Brocot RelayOrders SquarePacking
open RelaySource Finset Filter
open scoped Classical
noncomputable section

variable {Q : Lattice → Set Lattice} {w : Lattice → ℝ} {k q : Lattice} {C B : ℝ}

/-- The weighted product of the two squared input coefficients. -/
def pair (u : State) (w : Lattice → ℝ) (p q : Lattice) : ℝ :=
  w p * ‖u.val p‖^2 * profile 1 u.val q ^ 2

private theorem nn (u : State) (hw : ∀ p, 0 < w p) (p q : Lattice) : 0 ≤ pair u w p q :=
  mul_nonneg (mul_nonneg (hw p).le (sq_nonneg _)) (sq_nonneg _)

/-- In Cauchy's second factor the shorter input pays its weight and
the longer pays one derivative. Extend this product to both orders. -/
private theorem single (u : State) (hw : ∀ p, 0 < w p) (hk : k ≠ 0) (q : Lattice) :
    ‖incoming u k q‖^2 ≤ (w (short (k,q)))⁻¹ / length (other (k,q))^2 *
      (length k^2 * (pair u w q (k-q) + pair u w (k-q) q)) := by
  have hp := hw (short (k,q))
  have hq : 0 < length (other (k,q)) := by
    have lo : length k ≤ 2 * length (other (k,q)) :=
      (le_max_left ..).trans (SquareWeights.longest_le_other (k,q))
    linarith only [lo,frequency_gap hk]
  have order : pair u w (short (k,q)) (other (k,q)) ≤
      pair u w q (k-q) + pair u w (k-q) q := by
    rcases short_cases (k,q) with a|a <;> rw [a.1,a.2]
    · exact le_add_of_nonneg_right (nn u hw ..)
    · exact le_add_of_nonneg_left (nn u hw ..)
  have same : ‖u.val q‖ * ‖u.val (k-q)‖ =
      ‖u.val (short (k,q))‖ * ‖u.val (other (k,q))‖ := by
    rcases short_cases (k,q) with a|a <;> simp [a.1,a.2,mul_comm]
  refine (pow_le_pow_left₀ (norm_nonneg _) (ReturnQuota.at_output u k q) 2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left order (sq_nonneg _)) (by positivity))
  rw [same]
  unfold pair profile
  field_simp
  exact le_rfl

/-- Bound the selected orders at one output before summing over outputs. -/
theorem row (u : State) (h : Weighted Q w C) (hc : 0 ≤ C) (hw : ∀ p, 0 < w p)
    (k : Lattice) (F : Finset Lattice) :
    (∑ q ∈ F, (Q k).indicator (fun q => ‖incoming u k q‖) q)^2 / length k ≤
      8*C * ∑ q ∈ F, (pair u w q (k-q) + pair u w (k-q) q) := by
  let A := F.filter (· ∈ Q k)
  let z (q : Lattice) := pair u w q (k-q) + pair u w (k-q) q
  have zn (q : Lattice) : 0 ≤ z q := add_nonneg (nn u hw ..) (nn u hw ..)
  have cost : (∑ q ∈ A, z q) ≤ ∑ q ∈ F, z q :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun q _ _ => zn q)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cost (by positivity))
  by_cases hk : k = 0
  · rw [hk,show length 0 = 0 by simp [length,vector],div_zero]
    exact mul_nonneg (by positivity) (sum_nonneg (fun q _ => zn q))
  have kp := zero_lt_one.trans_le (frequency_gap hk)
  have selected : (∑ q ∈ F, (Q k).indicator (fun q => ‖incoming u k q‖) q) =
      ∑ q ∈ A, ‖incoming u k q‖ := by simp [A,sum_filter,Set.indicator_apply]
  rw [selected,div_le_iff₀ kp]
  have cap := h.orders hc hw hk A (fun _ ha => (mem_filter.mp ha).2)
  have nn₁ (q : Lattice) : 0 ≤ (w (short (k,q)))⁻¹ / length (other (k,q))^2 :=
    div_nonneg (inv_nonneg.mpr (hw _).le) (sq_nonneg _)
  have nn₂ (q : Lattice) : 0 ≤ length k^2 * z q := mul_nonneg (sq_nonneg _) (zn q)
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul A (fun q _ => nn₁ q) (fun q _ => nn₂ q)
    (fun q _ => single u hw hk q)).trans ?_
  refine (mul_le_mul_of_nonneg_right cap (sum_nonneg (fun q _ => nn₂ q))).trans_eq ?_
  rw [← mul_sum]
  field_simp

private theorem projected (u : State) (G : Finset Order) (p q : Order → Lattice)
    (hw : ∀ p, 0 < w p) (budget : ∀ F : Finset Lattice, (∑ i ∈ F, w i * ‖u.val i‖^2) ≤ B)
    (inj : Set.InjOn (fun e => (p e,q e)) ↑G) :
    (∑ e ∈ G, pair u w (p e) (q e)) ≤ B * slopeSize u := by
  have z : HasSum (fun j => profile 1 u.val j ^ 2) (slopeSize u) := squares u 1 (by decide)
  have cap := (z.summable.sum_le_tsum (G.image q) (fun j _ => sq_nonneg _)).trans_eq z.tsum_eq
  have bn : 0 ≤ B := by simpa using budget ∅
  exact (RelayReuse.projection G (G.image p) (G.image q) p q
    (fun i => w i * ‖u.val i‖^2) (fun j => profile 1 u.val j ^ 2)
    (fun _ he => ⟨mem_image_of_mem p he, mem_image_of_mem q he⟩) inj
    (fun i => mul_nonneg (hw i).le (sq_nonneg _)) (fun _ => sq_nonneg _)).trans
    (mul_le_mul (budget _) cap (sum_nonneg (fun _ _ => sq_nonneg _)) bn)

private theorem part (u : State) (h : Weighted Q w C) (hc : 0 ≤ C)
    (hw : ∀ p, 0 < w p) (budget : ∀ F : Finset Lattice, (∑ i ∈ F, w i * ‖u.val i‖^2) ≤ B)
    (R F : Finset Lattice) :
    (∑ k ∈ R, (∑ q ∈ F, (Q k).indicator (fun q => ‖incoming u k q‖) q)^2 / length k)
      ≤ 16 * C * B * slopeSize u := by
  have first := projected u (R ×ˢ F) Prod.snd (fun e => e.1-e.2) hw budget (by
    rintro ⟨k,q⟩ _ ⟨k',q'⟩ _ h
    change (q,k-q) = (q',k'-q') at h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    rw [sub_left_inj.mp h])
  have second := projected u (R ×ˢ F) (fun e => e.1-e.2) Prod.snd hw budget (by
    rintro ⟨k,q⟩ _ ⟨k',q'⟩ _ h
    change (k-q,q) = (k'-q',q') at h
    obtain ⟨h,rfl⟩ := Prod.mk.inj h
    rw [sub_left_inj.mp h])
  rw [sum_product] at first second
  refine (sum_le_sum fun k _ => row u h hc hw k F).trans ?_
  simp only [← mul_sum, sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add first second) (by positivity :
    0 ≤ 8*C)).trans_eq (by ring)

/-- A weighted count at each output pays for the source in the
negative half-order norm, using only the actual selected orders. -/
theorem Weighted.cost (h : Weighted Q w C) (u : State) (hc : 0 ≤ C)
    (hw : ∀ p, 0 < w p) (budget : ∀ F : Finset Lattice, (∑ i ∈ F, w i * ‖u.val i‖^2) ≤ B)
    (R : Finset Lattice) :
    (∑ k ∈ R, d u Q k ^ 2 / length k) ≤ 16 * C * B * slopeSize u := by
  have lim (k : Lattice) :
      Tendsto (fun F : Finset Lattice =>
        (∑ q ∈ F, (Q k).indicator (fun q => ‖incoming u k q‖) q)^2 / length k)
        atTop (nhds (d u Q k ^ 2 / length k)) :=
    ((d_sum u Q k).pow 2).div_const _
  exact le_of_tendsto (tendsto_finsetSum R fun k _ => lim k)
    (Eventually.of_forall (part u h hc hw budget R))

theorem Linear.cost (h : Linear Q C) (u : State) (hc : 0 ≤ C) (R : Finset Lattice) :
    (∑ k ∈ R, d u Q k ^ 2 / length k) ≤ 16 * C * energy u * slopeSize u := by
  have z : HasSum (fun p => ‖u.val p‖ ^ 2) (energy u) := by
    simpa [profile,energy_eq] using squares u 0 (by decide)
  apply h.weighted.cost u hc (fun _ => zero_lt_one) _ R
  intro F
  simp only [one_mul]
  exact (z.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq z.tsum_eq

end
end APulso.ResidueSource
