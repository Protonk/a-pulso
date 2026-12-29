import APulso.RelayOrders
import APulso.RelayPeel

/-! The simultaneous incidence estimate on a finite family of actual
unordered Fourier splits. A contribution at an output occurs once
there and once at each input, no matter how many histories use it. -/

namespace APulso.RelayVertices
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Brocot Finset RelayOrders
open scoped Classical
noncomputable section

/-- The other order of the same unordered split. -/
def opposite (e : Order) : Order := (e.1, e.1-e.2)

theorem twice (e : Order) : opposite (opposite e) = e := by
  simp [opposite]

theorem longest_opposite (e : Order) : longest (opposite e) = longest e := by
  simp [opposite, longest, max_comm (length e.2) (length (e.1-e.2))]

/-- The Boolean distinguishes the output (true) from the two inputs
(false). Thus a key used in both roles has two incident sums. -/
def inc (e : Order) (v : Bool × Lattice) : Prop :=
  if v.1 then e.1 = v.2 else e.2 = v.2 ∨ e.1-e.2 = v.2

theorem inc_opposite (e : Order) (v : Bool × Lattice) :
    inc (opposite e) v = inc e v := by
  simp [inc, opposite, or_comm]

private def ordered (u : State) (y : Lattice → ℝ) (e : Order) :=
  length e.1 * y e.1 * ‖incoming u e.1 e.2‖

private def product (z a b : Lattice → ℝ) (e : Order) :=
  z e.1 * a (e.1-e.2) * b e.2

private theorem two_orders (u : State) (y : Lattice → ℝ) (e : Order) {r : ℝ}
    (h : |r| ≤ ordered u y e + ordered u y (opposite e)) :
    let P := product (fun k => length k ^ 3 * y k ^ 2)
      (fun p => ‖u.val p‖^2) (fun q => profile 1 u.val q ^ 2)
    longest e * r^2 ≤ 4 * (P e + P (opposite e)) := by
  intro P
  have nl (f : Order) : 0 ≤ longest f := le_max_of_le_left (norm_nonneg _)
  have h1 (f : Order) : longest f * (ordered u y f)^2 ≤ 2 * P f := by
    rcases (nl f).eq_or_lt with z|pos
    · rw [← z, zero_mul]
      unfold P product length
      positivity
    rw [← le_div_iff₀' pos, div_eq_inv_mul]
    exact (single u f.1 f.2 (y f.1)).trans_eq (by unfold P product; ring)
  have hn := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hn
  have le : r^2 ≤ 2 * (ordered u y e)^2 + 2 * (ordered u y (opposite e))^2 := by
    linarith only [hn, sq_nonneg (ordered u y e - ordered u y (opposite e))]
  have rev := h1 (opposite e)
  rw [longest_opposite] at rev
  linarith only [h1 e, rev, mul_le_mul_of_nonneg_left le
    (nl e)]

private theorem collect (S : Finset Order) (sep : Disjoint S (S.image opposite))
    (c P : Order → ℝ) (h : ∀ e ∈ S, longest e * c e^2 ≤ 4 * (P e + P (opposite e)))
    (v : Bool × Lattice) :
    RelayPeel.total inc (fun e => longest e * c e^2) S v ≤
      4 * (∑ e ∈ S ∪ S.image opposite with inc e v, P e) := by
  unfold RelayPeel.total
  have inj : Function.Injective opposite := Function.Involutive.injective twice
  rw [sum_filter, sum_filter, sum_union sep, sum_image inj.injOn, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro e he
  rw [inc_opposite]
  by_cases hv : inc e v
  · simpa only [if_pos hv] using h e he
  · simp only [if_neg hv, add_zero, mul_zero, le_refl]

private def part (F : Finset Order) (i j k : Fin 3) (x y : Lattice → ℝ) (v : Lattice) :=
  ∑ e ∈ F with key i e = v, x (key j e) * y (key k e)

private theorem part_bound {X Y : ℝ} (F : Finset Order) (V : Finset Lattice)
    (i j k : Fin 3) (cover : ∀ e ∈ F, ∀ r, key r e ∈ V)
    (inj : Set.InjOn (fun e => (key j e, key k e)) ↑F)
    (x y : Lattice → ℝ) (xn : ∀ p, 0 ≤ x p) (yn : ∀ q, 0 ≤ y q)
    (sx : (∑ p ∈ V, x p) ≤ X) (sy : (∑ q ∈ V, y q) ≤ Y) :
    (∑ v ∈ V, part F i j k x y v) ≤ X * Y := by
  unfold part
  rw [sum_fiberwise_of_maps_to (fun e he => cover e he i)]
  exact (RelayReuse.projection F V V (key j) (key k) x y
    (fun e he => ⟨cover e he j, cover e he k⟩) inj xn yn).trans
      (mul_le_mul sx sy (sum_nonneg fun q _ => yn q) ((sum_nonneg fun p _ => xn p).trans sx))

private theorem group_output (F : Finset Order) (z a b : Lattice → ℝ) (k : Lattice) :
    (∑ e ∈ F with inc e (true,k), product z a b e) =
    z k * part F 0 1 2 a b k := by
  unfold part
  rw [mul_sum]
  refine sum_congr (by ext e; simp [inc, key]) ?_
  intro e he
  have eq : e.1 = k := by simpa [inc,key] using (mem_filter.mp he).2
  change z e.1 * a (e.1-e.2) * b e.2 = z k * (a (e.1-e.2) * b e.2)
  rw [mul_assoc, eq]

private theorem group_input (F : Finset Order) (z a b : Lattice → ℝ) (p : Lattice)
    (zn : ∀ i, 0 ≤ z i) (an : ∀ i, 0 ≤ a i) (bn : ∀ i, 0 ≤ b i) :
    (∑ e ∈ F with inc e (false,p), product z a b e) ≤
    a p * part F 1 0 2 z b p + b p * part F 2 0 1 z a p := by
  unfold part
  rw [sum_filter, sum_filter, sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  change (if inc e (false,p) then z e.1 * a (e.1-e.2) * b e.2 else 0) ≤
    a p * (if e.1-e.2 = p then z e.1 * b e.2 else 0) +
    b p * (if e.2 = p then z e.1 * a (e.1-e.2) else 0)
  split
  · rename_i hv
    change e.2 = p ∨ e.1-e.2 = p at hv
    rw [or_comm] at hv
    rcases hv with h|h
    · rw [if_pos h, h]
      refine (le_of_eq ?_).trans (le_add_of_nonneg_right (mul_nonneg (bn p) ?_))
      · ring
      split
      · exact mul_nonneg (zn _) (an _)
      · exact le_rfl
    · rw [if_pos h, h]
      refine (le_of_eq ?_).trans (le_add_of_nonneg_left (mul_nonneg (an p) ?_))
      · ring
      split
      · exact mul_nonneg (zn _) (bn _)
      · exact le_rfl
  · rename_i hn
    change ¬(e.2 = p ∨ e.1-e.2 = p) at hn
    rw [or_comm] at hn
    rw [if_neg (not_or.mp hn).1, if_neg (not_or.mp hn).2, mul_zero, mul_zero, add_zero]

/-- Equation (60) on a finite set of unordered splits represented
once each. Count all orders against the actual velocity inputs and
allow any output weight y. -/
theorem incidence (u : State) (S : Finset Order) (V : Finset Lattice)
    (y : Lattice → ℝ) (c : Order → ℝ) {Z : ℝ}
    (hz : (∑ k ∈ V, length k ^ 3 * y k^2) ≤ Z)
    (seen : ∀ e ∈ S, e.1 ∈ V ∧ e.1-e.2 ∈ V ∧ e.2 ∈ V)
    (sep : Disjoint S (S.image opposite))
    (le : ∀ e ∈ S, |c e| ≤ length e.1 * y e.1 *
      (‖incoming u e.1 e.2‖ + ‖incoming u e.1 (e.1-e.2)‖)) :
    (∑ v ∈ (univ : Finset Bool) ×ˢ V, Real.sqrt (RelayPeel.total inc
      (fun e => longest e * c e ^ 2) S v)) ≤ 6 * Real.sqrt (Z * energy u * slopeSize u) := by
  let z (k : Lattice) := length k ^ 3 * (y k)^2
  let a (p : Lattice) := ‖u.val p‖ ^ 2
  let b (q : Lattice) := profile 1 u.val q ^ 2
  have an (p) : 0 ≤ a p := sq_nonneg _
  have bn (q) : 0 ≤ b q := sq_nonneg _
  have zn (k) : 0 ≤ z k := mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  have sa : (∑ p ∈ V, a p) ≤ energy u := by
    have s : HasSum a (energy u) := by
      simpa [a, profile, energy_eq] using squares u 0 (by decide)
    exact (s.summable.sum_le_tsum _ (fun p _ => an p)).trans_eq s.tsum_eq
  have sb : (∑ q ∈ V, b q) ≤ slopeSize u := by
    have s : HasSum b (slopeSize u) := squares u 1 (by decide)
    exact (s.summable.sum_le_tsum _ (fun q _ => bn q)).trans_eq s.tsum_eq
  let F := S ∪ S.image opposite
  have cover : ∀ e ∈ F, ∀ r, key r e ∈ V := by
    intro e he r
    rcases mem_union.mp he with h|h
    · obtain ⟨hk,hp,hq⟩ := seen e h
      fin_cases r <;> simp [key,hk,hp,hq]
    · obtain ⟨f,hf,rfl⟩ := mem_image.mp h
      obtain ⟨hk,hp,hq⟩ := seen f hf
      fin_cases r <;> simp [opposite,key,hk,hp,hq]
  have cost := collect S sep c (product z a b) (fun e he =>
    two_orders u y e (r := c e) (by
      have er := le e he
      rw [mul_add] at er
      exact er))
  let A := part F 0 1 2 a b
  let B := part F 1 0 2 z b
  let C := part F 2 0 1 z a
  have na (k) : 0 ≤ A k := sum_nonneg fun _ _ => mul_nonneg (an _) (bn _)
  have nb (k) : 0 ≤ B k := sum_nonneg fun _ _ => mul_nonneg (zn _) (bn _)
  have nc (k) : 0 ≤ C k := sum_nonneg fun _ _ => mul_nonneg (zn _) (an _)
  rw [sum_product, Fintype.sum_bool]
  refine RelayReuse.bound V _ _ z a b A B C zn an bn na nb nc ?_ ?_ hz sa sb ?_ ?_ ?_
  · intro k _
    have est := cost (true,k)
    rw [group_output] at est
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (zn k) (na k))]
    exact est.trans_eq (by norm_num [A,F])
  · intro p _
    have est := (cost (false,p)).trans
      (mul_le_mul_of_nonneg_left (group_input F z a b p zn an bn) (by norm_num))
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, est.trans ?_⟩
    change 4 * (a p * B p + b p * C p) ≤ _
    rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (an p) (nb p)),
      Real.sq_sqrt (mul_nonneg (bn p) (nc p))]
    linarith only [mul_nonneg (Real.sqrt_nonneg (a p * B p)) (Real.sqrt_nonneg (b p * C p))]
  · refine part_bound F V 0 1 2 cover ?_ a b an bn sa sb
    rintro ⟨k,q⟩ _ ⟨k',q'⟩ _ h
    change (k-q,q) = (k'-q',q') at h
    obtain ⟨h,rfl⟩ := Prod.mk.inj h
    rw [sub_left_inj.mp h]
  · exact part_bound F V 1 0 2 cover (fun _ _ _ _ h => h) z b zn bn hz sb
  · refine part_bound F V 2 0 1 cover ?_ z a zn an hz sa
    rintro ⟨k,q⟩ _ ⟨k',q'⟩ _ h
    change (k,k-q) = (k',k'-q') at h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    rw [sub_right_inj.mp h]

/-- From the arithmetic convention on representatives to disjointness
of the two families of orders. -/
theorem separate {S : Finset Order} (oriented : ∀ e ∈ S, (e.1, e.1-e.2) ∉ S) :
    Disjoint S (S.image opposite) := by
  refine disjoint_left.mpr ?_
  intro e he h
  obtain ⟨f,hf,rfl⟩ := mem_image.mp h
  exact oriented f hf he

/-- Both orders of the split tested against their receiving coefficient. -/
theorem contribution_le (u : State) (e : Order) :
    |length e.1 * (SupplyBound.along (u.val e.1) (incoming u e.1 e.2) +
      SupplyBound.along (u.val e.1) (incoming u e.1 (e.1-e.2)))| ≤ length e.1 * ‖u.val e.1‖ *
      (‖incoming u e.1 e.2‖ + ‖incoming u e.1 (e.1-e.2)‖) := by
  have kl : 0 ≤ length e.1 := norm_nonneg _
  rw [abs_mul, abs_of_nonneg kl, mul_assoc, mul_add ‖u.val e.1‖]
  apply mul_le_mul_of_nonneg_left _ kl
  exact (abs_add_le ..).trans (add_le_add
    ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm ..))
    ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm ..)))

/-- Apply the erasure argument to a finite family of actual splits.
The conclusion compares every surviving contribution to the remaining
sum at its output and at each input, with the total loss in (62). -/
theorem prune (u : State) (S : Finset Order) (c : Order → ℝ) {T : ℝ} (ht : 0 ≤ T)
    (oriented : ∀ e ∈ S, (e.1, e.1-e.2) ∉ S) (pos : ∀ e ∈ S, 0 ≤ c e)
    (le : ∀ e ∈ S, |c e| ≤ length e.1 * ‖u.val e.1‖ *
      (‖incoming u e.1 e.2‖ + ‖incoming u e.1 (e.1-e.2)‖)) :
    ∃ G ⊆ S, (∀ e ∈ G, ∀ v, inc e v →
        T * longest e * c e < RelayPeel.total inc c G v) ∧
      (∑ e ∈ S \ G, c e) ≤
        6 * Real.sqrt (2 * T * RelayRoots.Z u * energy u * slopeSize u) := by
  let V := S.image (key 0) ∪ S.image (key 1) ∪ S.image (key 2)
  have seen (e) (he : e ∈ S) : e.1 ∈ V ∧ e.1-e.2 ∈ V ∧ e.2 ∈ V :=
    ⟨mem_union_left _ (mem_union_left _ (mem_image_of_mem (key 0) he)),
      mem_union_left _ (mem_union_right _ (mem_image_of_mem (key 1) he)),
      mem_union_right _ (mem_image_of_mem (key 2) he)⟩
  have cover (e) (he : e ∈ S) (v) (hv : inc e v) :
      v ∈ (univ : Finset Bool) ×ˢ V := by
    obtain ⟨k,p,q⟩ := seen e he
    refine mem_product.mpr ⟨mem_univ _, ?_⟩
    unfold inc at hv
    split at hv
    · rwa [← hv]
    rcases hv with hv|hv <;> rwa [← hv]
  have hz := ((RelayRoots.Z_sum u).summable.sum_le_tsum V (fun _ _ =>
    mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _))).trans_eq
    (RelayRoots.Z_sum u).tsum_eq
  have cost := incidence u S V (fun k => ‖u.val k‖) c hz seen (separate oriented) le
  obtain ⟨G,hG,sm,loss⟩ := RelayPeel.deleted_bound inc longest c S
    (univ ×ˢ V) pos (fun _ _ => le_max_of_le_left (norm_nonneg _)) ht cover cost
  refine ⟨G,hG,sm,loss.trans_eq ?_⟩
  rw [show 2 * T * RelayRoots.Z u * energy u * slopeSize u =
    2 * T * (RelayRoots.Z u * energy u * slopeSize u) by ring,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * T)]
  ring

end
end APulso.RelayVertices
