import APulso.RelayVertices
import APulso.RelayMotion
import APulso.RelayMarks

/-! Select actual current splits from the strict surplus (57).
The two ordered terms may have opposite signs. We keep a split only
after testing their sum, with one representative per unordered pair. -/

namespace APulso.RelayPositive
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Brocot SupplyBound RelayOrders RelayMarks
open Finset Filter
open scoped Classical InnerProductSpace
noncomputable section

/-- Combined contribution tested against the actual output. -/
def c (u : State) (e : Order) : ℝ :=
  length e.1 * (along (u.val e.1) (incoming u e.1 e.2) +
    along (u.val e.1) (incoming u e.1 (e.1-e.2)))

/-- No reverse order appears again. In particular there are no
equal-input splits. -/
def Oriented (G : Finset Order) : Prop :=
  ∀ e ∈ G, (e.1, e.1-e.2) ∉ G

/-- Both current inputs are required to be in P. The bound on the
absolute sum outside becomes strict in the current direction. -/
def Current (u : State) (η : ℝ) (P : Set Lattice) (k : Lattice) : Prop :=
  0 < ‖u.val k‖ ∧
    (∑' q, (eligible k P ∅)ᶜ.indicator (fun r => ‖incoming u k r‖) q) <
      η * along (direction u k) (bilinear u.val u.val k)

theorem of_passing {u : ℝ → State} {P : RelayMarks.Rows} {k : Lattice} {t η M : ℝ}
    (occ : 0 < ‖(u t).val k‖) (h : Passing u η M P (fun _ => ∅) k t t) :
    Current (u t) η (P t) k :=
  ⟨occ, h.2⟩

/-- Rescale the direction after using the estimate for the excluded
orders. No sign condition on any incoming order is needed. -/
theorem retained {u : State} {η : ℝ} {P : Set Lattice} {k : Lattice}
    (pass : Current u η P k) :
    (1-η) * SupplyRoots.production u k <
      length k * along (u.val k) (SupplyLabels.total u k (eligible k P ∅)) := by
  obtain ⟨occ, loss⟩ := pass
  have hk : k ≠ 0 := by
    rintro rfl
    simp [u.property.1.1] at occ
  have le := SupplyLabels.deficit u k (direction_norm u k occ).le (eligible k P ∅) ∅
  simp only [Set.notMem_empty, if_false, tsum_zero, add_zero, Set.sdiff_empty] at le
  have gap : (1-η) * along (direction u k) (bilinear u.val u.val k) <
      along (direction u k) (SupplyLabels.total u k (eligible k P ∅)) := by
    linarith only [le, loss]
  have scale (x : CVec) : along (direction u k) x = ‖u.val k‖⁻¹ * along (u.val k) x := by
    rw [direction, along, ← Complex.coe_smul, inner_smul_left,
      Complex.conj_ofReal, Complex.re_ofReal_mul, along]
  rw [scale, scale, mul_left_comm] at gap
  have h := lt_of_mul_lt_mul_left gap (inv_nonneg.mpr occ.le)
  rw [SupplyRoots.production, mul_left_comm]
  exact mul_lt_mul_of_pos_left h (zero_lt_one.trans_le (frequency_gap hk))

/-- Whenever the reversing involution has a fixed point the ordered
transfer there is zero, by incompressibility. -/
private theorem group_orders {f : Lattice → ℝ} {b : ℝ} {k : Lattice}
    (g : Lattice → ℕ) (inj : Function.Injective g) (sum : HasSum f b)
    (fixed : ∀ q, k-q = q → f q = 0) :
    HasSum (fun q => if g q < g (k-q) then f q + f (k-q) else 0) b := by
  let A : Set Lattice := {q | g q < g (k-q)}
  have left := (sum.summable.indicator A).hasSum
  have right := (sum.summable.indicator Aᶜ).hasSum
  have total : (∑' q, A.indicator f q) + (∑' q, Aᶜ.indicator f q) = b := by
    apply HasSum.unique _ sum
    refine (left.add right).congr_fun ?_
    intro q
    by_cases h : q ∈ A <;> simp [Set.indicator, h]
  have both := left.add ((Equiv.subLeft k).hasSum_iff.mpr right)
  rw [total] at both
  refine both.congr_fun ?_
  intro q
  change _ = A.indicator f q + Aᶜ.indicator f (k-q)
  simp only [A, Set.indicator_apply, Set.mem_compl_iff, Set.mem_ofPred_eq, sub_sub_cancel]
  rcases lt_trichotomy (g q) (g (k-q)) with h|h|h
  · simp [h, h.not_gt]
  · have e : k-q = q := inj h.symm
    simp [e, fixed q e]
  · simp [h, h.not_gt]

/-- A strictly passing output supplies a finite set with the given
orientation. Every retained combined component is strictly positive. -/
theorem row {u : State} {η : ℝ} {P : Set Lattice} {k : Lattice}
    (pass : Current u η P k) (g : Lattice → ℕ) (inj : Function.Injective g) :
    ∃ T : Finset Lattice, (∀ q ∈ T, g q < g (k-q) ∧ q ∈ P ∧ k-q ∈ P ∧ 0 < c u (k,q)) ∧
      (1-η) * SupplyRoots.production u k < ∑ q ∈ T, c u (k,q) := by
  let A := eligible k P ∅
  let L : CVec →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ (u.val k)).restrictScalars ℝ)
  let f (q : Lattice) := length k * L (A.indicator (incoming u k) q)
  have sum : HasSum f (length k * along (u.val k) (SupplyLabels.total u k A)) :=
    (L.hasSum ((incoming_sum u k).summable.indicator A).hasSum).mul_left _
  have fixed (q : Lattice) (eq : k-q = q) : f q = 0 := by
    have silent : incoming u k q = 0 := by
      simp [incoming, advectTerm, eq, u.property.1.2.2, projection]
    simp [f, Set.indicator_apply, silent]
  have both := group_orders g inj sum fixed
  obtain ⟨F, hF⟩ := (both.eventually_const_lt (retained pass)).exists
  let take (q : Lattice) := g q < g (k-q) ∧ q ∈ P ∧ k-q ∈ P ∧ 0 < c u (k,q)
  refine ⟨F.filter take, fun _ hq => (mem_filter.mp hq).2, hF.trans_le ?_⟩
  rw [sum_filter]
  apply sum_le_sum
  intro q _
  have rev : k-q ∈ A ↔ q ∈ A := by simp [A, eligible, and_comm]
  by_cases gq : g q < g (k-q)
  · by_cases aq : q ∈ A
    · have le : c u (k,q) ≤ if take q then c u (k,q) else 0 := by
        have hp : q ∈ P ∧ k-q ∈ P := by simpa [A, eligible] using aq
        by_cases pos : 0 < c u (k,q)
        · rw [if_pos (show take q from ⟨gq, hp.1, hp.2, pos⟩)]
        · exact le_trans (le_of_not_gt pos) (by simp [take, pos])
      rw [if_pos gq]
      refine le_trans ?_ le
      simp only [f, Set.indicator_of_mem aq, Set.indicator_of_mem (rev.mpr aq), c, mul_add]
      exact le_rfl
    · have notake : ¬take q := by
        intro h
        exact aq (.inl ⟨h.2.1,h.2.2.1⟩)
      rw [if_neg notake]
      simp [gq, f, aq, mt rev.mp aq]
  · simp [gq]

/-- All three signed keys of a positive split are nonzero and distinct. -/
theorem distinct {u : State} {e : Order} (pos : 0 < c u e) :
    e.1 ≠ 0 ∧ e.2 ≠ 0 ∧ e.1-e.2 ≠ 0 ∧ e.1 ≠ e.2 ∧
      e.1 ≠ e.1-e.2 ∧ e.2 ≠ e.1-e.2 := by
  rcases e with ⟨k,q⟩
  change 0 < c u (k,q) at pos
  have hk : k ≠ 0 := by
    rintro rfl
    simp [c, u.property.1.1, along] at pos
  have hq : q ≠ 0 := by
    rintro rfl
    simp [c, FourierProducts.incoming_eq, u.property.1.1, along] at pos
  have hkp : k ≠ q := by
    rintro rfl
    simp [c, FourierProducts.incoming_eq, u.property.1.1, along] at pos
  refine ⟨hk, hq, sub_ne_zero.mpr hkp, hkp, ?_, ?_⟩
  · change k ≠ k-q
    intro eq
    exact hq (sub_right_inj.mp (by rw [sub_zero]; exact eq : k - 0 = k - q)).symm
  · change q ≠ k-q
    intro eq
    simp [c, incoming, advectTerm, eq.symm, u.property.1.2.2, projection, along] at pos

/-- The finite extraction in §1.33.17. The marked set P controls
the two inputs. Output membership in P can be required by choosing
R inside it. -/
theorem select (u : State) (R : Finset Lattice) (P : Set Lattice) {η B : ℝ}
    (hη : η < 1) (pass : ∀ k ∈ R, Current u η P k)
    (big : B < ∑ k ∈ R, SupplyRoots.production u k) :
    ∃ G : Finset Order, Oriented G ∧
      (∀ e ∈ G, e.1 ∈ R ∧ e.2 ∈ P ∧ e.1-e.2 ∈ P) ∧
      (∀ e ∈ G, 0 < c u e) ∧ (1-η) * B < ∑ e ∈ G, c u e := by
  obtain ⟨g,inj⟩ := Countable.exists_injective_nat Lattice
  choose! T good sum using fun k hk => row (pass k hk) g inj
  let A k := (T k).image (Prod.mk k)
  let G := R.biUnion A
  have mem : ∀ e ∈ G, e.1 ∈ R ∧ g e.2 < g (e.1-e.2) ∧ e.2 ∈ P ∧
      e.1-e.2 ∈ P ∧ 0 < c u e := by
    intro e he
    obtain ⟨k,hk,ha⟩ := mem_biUnion.mp he
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
    exact ⟨hk, good k hk q hq⟩
  refine ⟨G, ?_, ?_, fun e he => (mem e he).2.2.2.2, ?_⟩
  · intro e he bad
    have lo := (mem e he).2.1
    have hi := (mem _ bad).2.1
    simp only [sub_sub_cancel] at hi
    exact lo.not_ge hi.le
  · intro e he
    obtain ⟨hr,_,h1,h2,_⟩ := mem e he
    exact ⟨hr,h1,h2⟩
  · have disj : (↑R : Set Lattice).PairwiseDisjoint A := by
      intro k _ j _ ne
      apply disjoint_left.mpr
      intro e hk hj
      obtain ⟨q,_,rfl⟩ := mem_image.mp hk
      obtain ⟨p,_,eq⟩ := mem_image.mp hj
      exact ne (Prod.mk.inj eq).1.symm
    refine (mul_lt_mul_of_pos_left big (sub_pos.mpr hη)).trans_le ?_
    rw [mul_sum, sum_biUnion disj]
    apply sum_le_sum
    intro k hk
    unfold A
    rw [sum_image (show Function.Injective (Prod.mk k : Lattice → Order) from
      fun _ _ h => (Prod.mk.inj h).2).injOn]
    exact (sum k hk).le

theorem Oriented.subset {G H : Finset Order} (h : Oriented G) (sub : H ⊆ G) : Oriented H :=
  fun e he bad => h e (sub he) (sub bad)

/-- Restore both orders at each output in order to use the input
mass estimate. No order can be counted twice. -/
theorem expand (u : State) {G : Finset Order} (orient : Oriented G)
    {I : Finset Lattice} (inside : ∀ e ∈ G, e.2 ∈ I ∧ e.1-e.2 ∈ I)
    {α : ℝ} (big : α * RelayRoots.Z u < ∑ e ∈ G, c u e) : RelayMotion.Current u I α := by
  let H := G ∪ G.image RelayVertices.opposite
  let term (e : Order) := length e.1 * along (u.val e.1) (incoming u e.1 e.2)
  have sum : (∑ e ∈ G, c u e) = ∑ e ∈ H, term e := by
    have rev : Function.Involutive RelayVertices.opposite := RelayVertices.twice
    unfold H
    rw [sum_union (RelayVertices.separate orient), sum_image rev.injective.injOn,
      ← sum_add_distrib]
    exact sum_congr rfl fun e _ => mul_add _ _ _
  have mem (e) (he : e ∈ H) : e.2 ∈ I ∧ e.1-e.2 ∈ I := by
    rcases mem_union.mp he with first | second
    · exact inside e first
    obtain ⟨a,ha,rfl⟩ := mem_image.mp second
    simpa only [RelayVertices.opposite, sub_sub_cancel] using (inside a ha).symm
  let R := H.image Prod.fst
  let row (k : Lattice) := H.filter (fun e => e.1 = k)
  refine ⟨R, fun k => (row k).image Prod.snd, ?_, big.trans_eq (sum.trans ?_)⟩
  · intro k _ q hq
    obtain ⟨e,hr,rfl⟩ := mem_image.mp hq
    obtain ⟨he,rfl⟩ := mem_filter.mp hr
    exact mem e he
  · rw [← sum_fiberwise_of_maps_to (t := R) (g := Prod.fst)
      (fun e he => mem_image_of_mem Prod.fst he)]
    apply sum_congr rfl
    intro k _
    have inj : Set.InjOn (Prod.snd : Order → Lattice) ↑(row k) := by
      intro a ha b hb eq
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) eq
    rw [sum_image inj]
    apply sum_congr rfl
    intro e he
    simp only [term, (mem_filter.mp he).2]

/-- With the cost of (62) still to spare, obtain a single finite
set passing every local comparison before forbidden names are removed. -/
theorem pruned (u : State) (R : Finset Lattice) (P : Set Lattice) {η α T : ℝ}
    (hη : η < 1) (ht : 0 ≤ T) (pass : ∀ k ∈ R, Current u η P k)
    (big : α * RelayRoots.Z u +
      6 * Real.sqrt (2 * T * RelayRoots.Z u * energy u * slopeSize u) <
        (1-η) * ∑ k ∈ R, SupplyRoots.production u k) :
    ∃ G : Finset Order, Oriented G ∧
      (∀ e ∈ G, e.1 ∈ R ∧ e.2 ∈ P ∧ e.1-e.2 ∈ P) ∧
      (∀ e ∈ G, 0 < c u e) ∧
      (∀ e ∈ G, ∀ v, RelayVertices.inc e v →
        T * longest e * c u e < RelayPeel.total RelayVertices.inc (c u) G v) ∧
      α * RelayRoots.Z u < ∑ e ∈ G, c u e := by
  have pos := sub_pos.mpr hη
  obtain ⟨S,oriented,mem,good,sum⟩ := select u R P hη pass
    ((div_lt_iff₀ pos).mpr (big.trans_eq (mul_comm _ _)))
  rw [mul_div_cancel₀ _ pos.ne'] at sum
  obtain ⟨G,sub,small,lost⟩ := RelayVertices.prune u S (c u) ht oriented
    (fun e he => (good e he).le) (fun e _ => RelayVertices.contribution_le u e)
  refine ⟨G,oriented.subset sub,fun e he => mem e (sub he),
    fun e he => good e (sub he),small,?_⟩
  rw [← sum_sdiff sub] at sum
  linarith only [sum, lost]

/-- The reserve in (57) pays for the entire erasure, with
T = K(1+X) as in §1.33.17. This is the hypothesis of pruned. -/
theorem surplus (u : State) (R : Finset Lattice) {η α γ D K : ℝ}
    (hη : η < 1) (hk : 0 ≤ K) (hd : 0 ≤ D)
    (share : α ≤ (1-η) * γ)
    (room : 6 * Real.sqrt (2*K) ≤ 2 * (1-η) * Real.sqrt D)
    (big : γ * RelayRoots.Z u + RelayRoots.loss D u < ∑ k ∈ R, SupplyRoots.production u k) :
    α * RelayRoots.Z u +
      6 * Real.sqrt (2 * (K * (1 + RelayRoots.X u)) * RelayRoots.Z u *
        energy u * slopeSize u) < (1-η) * ∑ k ∈ R, SupplyRoots.production u k := by
  let w := RelayRoots.Z u * energy u * slopeSize u * (1 + RelayRoots.X u)
  have calc₁ : 2 * (K * (1 + RelayRoots.X u)) * RelayRoots.Z u * energy u * slopeSize u =
      (2*K) * w := by unfold w; ring
  have calc₂ : RelayRoots.Z u * energy u * slopeSize u * D * (1 + RelayRoots.X u) =
      D * w := by unfold w; ring
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left big (sub_pos.mpr hη))
  rw [mul_add (1-η), ← mul_assoc _ γ, calc₁, Real.sqrt_mul (mul_nonneg zero_le_two hk),
    RelayRoots.loss, RelayRoots.threshold, calc₂, Real.sqrt_mul hd]
  exact add_le_add (mul_le_mul_of_nonneg_right share (RelayRoots.Z_nn u))
    (by linarith only [mul_le_mul_of_nonneg_right room (Real.sqrt_nonneg w)])

end
end APulso.RelayPositive
