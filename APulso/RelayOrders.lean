import APulso.RelayReuse

/-! Test a finite selection of actual ordered Fourier contributions.
The pair (k,q) denotes output k, transporting input k-q and transported
input q. Counting orders separately permits either orientation to be
absent. A charge on an unordered split costs at most twice as much. -/

namespace APulso.RelayOrders
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Brocot Finset
open scoped Classical
noncomputable section

abbrev Order := Lattice × Lattice

def longest (e : Order) : ℝ :=
  max (length e.1) (max (length (e.1-e.2)) (length e.2))

/-- Pick the output, transporting input or transported input. -/
def key (i : Fin 3) (e : Order) : Lattice :=
  if i = 0 then e.1 else if i = 1 then e.1-e.2 else e.2

/-- An assignment is allowed to depend on all the selected orders.
Each unordered split in the paper has at most two orientations. -/
def Fits (S : Finset Order) (U : ℝ) : Prop :=
  ∃ a : Order → Fin 3, ∀ i v,
    (∑ e ∈ S with a e = i ∧ key i e = v, (longest e)⁻¹) ≤ 2 * U

theorem longest_le (k q : Lattice) : longest (k,q) ≤ length k + length q := by
  have le : length (k-q) ≤ length k + length q := by
    have h : vector (k-q) = vector k - vector q := by
      ext i
      fin_cases i <;> simp [vector]
    unfold length
    rw [h]
    exact norm_sub_le ..
  exact max_le (le_add_of_nonneg_right (norm_nonneg _))
    (max_le le (le_add_of_nonneg_left (norm_nonneg _)))

/-- Use both estimates for a single projected term. The output
factor y may differ from the length of the receiving coefficient. -/
theorem single (u : State) (k q : Lattice) (y : ℝ) :
    (length k * y * ‖incoming u k q‖)^2 ≤
      (longest (k,q))⁻¹ * (2 * (length k ^ 3 * y ^ 2) *
        ‖u.val (k-q)‖ ^ 2 * profile 1 u.val q ^ 2) := by
  by_cases nk : k = 0
  · simp [nk, show length 0 = 0 by simp [length, vector]]
  have kl : 0 < length k := zero_lt_one.trans_le (frequency_gap nk)
  have pos : 0 < longest (k,q) := kl.trans_le (le_max_left _ _)
  have min_bound : ‖incoming u k q‖ ≤
      min (length k) (length q) * (‖u.val q‖ * ‖u.val (k-q)‖) := by
    rcases min_choice (length k) (length q) with h|h
    · rw [h]; exact ReturnQuota.at_output u k q
    rw [h]
    have nq : 0 ≤ length q := norm_nonneg _
    apply le_of_sq_le_sq _ (by positivity)
    simpa only [profile, pow_one, mul_pow, mul_assoc] using incoming_bound u k q
  have le := RelayReuse.smaller kl.le (show 0 ≤ length q from norm_nonneg _) (longest_le k q)
  rw [← div_eq_inv_mul, le_div_iff₀ pos]
  calc
    _ ≤ (length k * y)^2 *
          (min (length k) (length q) * (‖u.val q‖ * ‖u.val (k-q)‖))^2 *
          longest (k,q) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) min_bound 2) (sq_nonneg _)) pos.le
    _ = (longest (k,q) * min (length k) (length q)^2) *
        ((length k * y)^2 * (‖u.val q‖ * ‖u.val (k-q)‖)^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right le (mul_nonneg (sq_nonneg (length k * y))
      (sq_nonneg (‖u.val q‖ * ‖u.val (k-q)‖)))).trans_eq (by unfold profile; ring)

/-- Group reciprocal charges on the chosen key. -/
private theorem charges {U : ℝ} (S : Finset Order) (f : Order → Lattice)
    (x : Lattice → ℝ) (xn : ∀ i, 0 ≤ x i)
    (cap : ∀ v, (∑ e ∈ S with f e = v, (longest e)⁻¹) ≤ 2 * U) :
    (∑ e ∈ S, (longest e)⁻¹ * x (f e)) ≤ 2 * U * ∑ v ∈ S.image f, x v := by
  rw [← sum_fiberwise_of_maps_to (g := f) (t := S.image f)
    (fun e he => mem_image_of_mem f he), mul_sum]
  apply sum_le_sum
  intro v _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cap v) (xn v))
  rw [sum_mul]
  exact (sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]).le

/-- Split off the key being charged in Cauchy's inequality. The
projection onto the remaining keys need only be injective on S. -/
private theorem one_role {X Y Z U : ℝ} (S : Finset Order) (c : Order → ℝ)
    (f g h : Order → Lattice) (x y z : Lattice → ℝ)
    (hu : 0 ≤ U) (xn : ∀ i, 0 ≤ x i) (yn : ∀ i, 0 ≤ y i) (zn : ∀ i, 0 ≤ z i)
    (sx : (∑ i ∈ S.image f, x i) ≤ X) (sy : (∑ i ∈ S.image g, y i) ≤ Y)
    (sz : (∑ i ∈ S.image h, z i) ≤ Z)
    (cap : ∀ v, (∑ e ∈ S with f e = v, (longest e)⁻¹) ≤ 2 * U)
    (inj : Set.InjOn (fun e => (g e, h e)) ↑S)
    (cost : ∀ e, c e ^ 2 ≤ (longest e)⁻¹ * x (f e) * (2 * (y (g e) * z (h e)))) :
    (∑ e ∈ S, c e) ≤ 2 * Real.sqrt (U * (X*Y*Z)) := by
  have hx := (sum_nonneg fun i _ => xn i).trans sx
  have hy := (sum_nonneg fun i _ => yn i).trans sy
  have hz := (sum_nonneg fun i _ => zn i).trans sz
  have paid := (charges S f x xn cap).trans (mul_le_mul_of_nonneg_left sx (by positivity))
  have cross := (RelayReuse.projection S (S.image g) (S.image h) g h y z
    (fun e he => ⟨mem_image_of_mem g he,mem_image_of_mem h he⟩) inj yn zn).trans
      (mul_le_mul sy sz (sum_nonneg fun i _ => zn i) hy)
  have nn (e : Order) : 0 ≤ (longest e)⁻¹ * x (f e) :=
    mul_nonneg (inv_nonneg.mpr (le_max_of_le_left (norm_nonneg _))) (xn _)
  have gn (e : Order) : 0 ≤ 2 * (y (g e) * z (h e)) :=
    mul_nonneg zero_le_two (mul_nonneg (yn _) (zn _))
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun i _ => nn i) (fun i _ => gn i)
    (fun i _ => cost i)).trans ?_
  have cross' : (∑ e ∈ S, 2 * (y (g e) * z (h e))) ≤ 2 * (Y * Z) := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left cross zero_le_two
  refine (mul_le_mul paid cross' (sum_nonneg fun i _ => gn i) (by positivity)).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- Equation (61) on the ordered Fourier terms, using an arbitrary test
array y. Neither symmetry of the finite selection nor any prescribed
assignment rule across different selections is required. -/
theorem tested (u : State) (S : Finset Order) (y : Lattice → ℝ) {U Z : ℝ}
    (hu : 0 ≤ U) (fit : Fits S U)
    (hz : (∑ k ∈ S.image Prod.fst, length k ^ 3 * (y k)^2) ≤ Z) :
    (∑ e ∈ S, length e.1 * y e.1 * ‖incoming u e.1 e.2‖) ≤
      6 * Real.sqrt (U * (Z * energy u * slopeSize u)) := by
  obtain ⟨a, cap⟩ := fit
  let F (i : Fin 3) := S.filter (a · = i)
  let c (e : Order) := length e.1 * y e.1 * ‖incoming u e.1 e.2‖
  let z (k : Lattice) := length k ^ 3 * (y k)^2
  let x (p : Lattice) := ‖u.val p‖ ^ 2
  let b (q : Lattice) := profile 1 u.val q ^ 2
  have xn (p) : 0 ≤ x p := sq_nonneg _
  have bn (q) : 0 ≤ b q := sq_nonneg _
  have zn (k) : 0 ≤ z k := mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  have sx (i) : (∑ p ∈ (F i).image (key 1), x p) ≤ energy u := by
    have s : HasSum x (energy u) := by
      simpa [x, profile, energy_eq] using squares u 0 (by decide)
    exact (s.summable.sum_le_tsum _ (fun p _ => xn p)).trans_eq s.tsum_eq
  have sb (i) : (∑ q ∈ (F i).image (key 2), b q) ≤ slopeSize u := by
    have s : HasSum b (slopeSize u) := squares u 1 (by decide)
    exact (s.summable.sum_le_tsum _ (fun q _ => bn q)).trans_eq s.tsum_eq
  have sz (i) : (∑ k ∈ (F i).image (key 0), z k) ≤ Z := by
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => zn p)).trans hz
    intro k hk
    obtain ⟨e,he,rfl⟩ := mem_image.mp hk
    exact mem_image_of_mem Prod.fst (mem_filter.mp he).1
  have hc (i v) : (∑ e ∈ F i with key i e = v, (longest e)⁻¹) ≤ 2 * U := by
    unfold F
    rw [filter_filter]
    exact cap i v
  have out := one_role (F 0) c (key 0) (key 1) (key 2) z x b
    hu zn xn bn (sz 0) (sx 0) (sb 0) (hc 0) (by
      rintro ⟨k,q⟩ _ ⟨k',q'⟩ _ h
      change (k-q,q) = (k'-q',q') at h
      obtain ⟨h,rfl⟩ := Prod.mk.inj h
      rw [sub_left_inj.mp h]) (by
      intro e
      exact (single u e.1 e.2 (y e.1)).trans_eq (by
        change _ = (longest e)⁻¹ * z e.1 * (2 * (x (e.1-e.2) * b e.2))
        unfold z x b
        ring))
  have first := one_role (F 1) c (key 1) (key 0) (key 2) x z b
    hu xn zn bn (sx 1) (sz 1) (sb 1) (hc 1)
    (fun _ _ _ _ h => h) (by
      intro e
      exact (single u e.1 e.2 (y e.1)).trans_eq (by
        change _ = (longest e)⁻¹ * x (e.1-e.2) * (2 * (z e.1 * b e.2))
        unfold z x b
        ring))
  have second := one_role (F 2) c (key 2) (key 0) (key 1) b z x
    hu bn zn xn (sb 2) (sz 2) (sx 2) (hc 2) (by
      rintro ⟨k,q⟩ _ ⟨k',q'⟩ _ h
      change (k,k-q) = (k',k'-q') at h
      obtain ⟨rfl,h⟩ := Prod.mk.inj h
      rw [sub_right_inj.mp h]) (by
      intro e
      exact (single u e.1 e.2 (y e.1)).trans_eq (by
        change _ = (longest e)⁻¹ * b e.2 * (2 * (z e.1 * x (e.1-e.2)))
        unfold b z x
        ring))
  rw [mul_comm (energy u) Z] at first
  rw [mul_comm (slopeSize u) Z, mul_right_comm Z (slopeSize u)] at second
  change (∑ e ∈ S, c e) ≤ _
  rw [← sum_fiberwise S a, Fin.sum_univ_three]
  exact (add_le_add (add_le_add out first) second).trans_eq (by ring)

end
end APulso.RelayOrders
