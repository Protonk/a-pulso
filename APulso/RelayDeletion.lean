import APulso.RelayVertices

/-! Simultaneous avoidance in §1.33.17. The possibly infinite set of
forbidden keys is charged only on finite images of the discarded
splits. The retained comparisons use the new sums at each place. -/

namespace APulso.RelayDeletion
open Toromi Toromi.Sobolev Toromi.PeriodicStability
open RelayOrders RelayVertices RelayPeel Finset
open scoped Classical
noncomputable section

/-- Keep a split precisely when its three signed keys are allowed. -/
def without (G : Finset Order) (banned : Set Lattice) : Finset Order :=
  G.filter fun e => e.1 ∉ banned ∧ e.2 ∉ banned ∧ e.1-e.2 ∉ banned

variable {G : Finset Order} {banned : Set Lattice} {c : Order → ℝ} {T F : ℝ}

theorem mem_without {e : Order} :
    e ∈ without G banned ↔ e ∈ G ∧ e.1 ∉ banned ∧ e.2 ∉ banned ∧ e.1-e.2 ∉ banned :=
  mem_filter

theorem subset : without G banned ⊆ G := filter_subset _ _

private structure Bounds (G : Finset Order) (c : Order → ℝ)
    (banned : Set Lattice) (T F : ℝ) : Prop where
  oriented : ∀ e ∈ G, (e.1,e.1-e.2) ∉ G
  pos : ∀ e ∈ G, 0 ≤ c e
  small : ∀ e ∈ G, ∀ v, inc e v → T * longest e * c e < total inc c G v
  nz : 0 ∉ banned
  budget : ∀ R : Finset Lattice, ↑R ⊆ banned → (∑ k ∈ R, (length k)⁻¹) ≤ 2*F

private theorem Bounds.nn (h : Bounds G c banned T F) : 0 ≤ F := by
  have b := h.budget ∅ (by simp)
  rw [sum_empty] at b
  linarith only [b]

private theorem Bounds.total_nn (h : Bounds G c banned T F) (v : Bool × Lattice) :
    0 ≤ total inc c G v :=
  sum_nonneg fun _ he => h.pos _ (mem_filter.mp he).1

/-- A given input and output determine at most one representative. -/
theorem determined (oriented : ∀ e ∈ G, (e.1,e.1-e.2) ∉ G)
    {e f : Order} (he : e ∈ G) (hf : f ∈ G) (same : e.1 = f.1)
    {p : Lattice} (ei : inc e (false,p)) (fi : inc f (false,p)) : e = f := by
  change e.2 = p ∨ e.1-e.2 = p at ei
  change f.2 = p ∨ f.1-f.2 = p at fi
  rw [same] at ei
  have eq : e.2 = f.2 ∨ e.2 = f.1-f.2 := by
    rcases ei with h|h <;> rcases fi with g|g
    · exact .inl (h.trans g.symm)
    · exact .inr (h.trans g.symm)
    · right
      rw [g, ← h, sub_sub_cancel]
    · exact .inl (sub_right_inj.mp (h.trans g.symm))
  rcases eq with eq|eq
  · exact Prod.ext same eq
  have rev : e = (f.1,f.1-f.2) := Prod.ext same eq
  exact (oriented f hf (rev ▸ he)).elim

/-- If the lost edges at a place use different forbidden keys,
they cost at most 2F times the local sum after multiplication by T. -/
private theorem Bounds.pay (h : Bounds G c banned T F) (v : Bool × Lattice)
    (R : Finset Order) (sub : R ⊆ G) (atv : ∀ e ∈ R, inc e v)
    (f : Order → Lattice) (bad : ∀ e ∈ R, f e ∈ banned)
    (short : ∀ e ∈ R, length (f e) ≤ longest e) (inj : Set.InjOn f ↑R) :
    T * (∑ e ∈ R, c e) ≤ 2*F * total inc c G v := by
  have pos (e) (he : e ∈ R) : 0 < length (f e) :=
    zero_lt_one.trans_le (frequency_gap (fun eq => h.nz (eq ▸ bad e he)))
  refine RelayReuse.lost_share R longest c (h.total_nn v)
    (fun e he => (pos e he).trans_le (short e he))
    (fun e he => (h.small e (sub he) _ (atv e he)).le) ?_
  have b := h.budget (R.image f) (by
    intro q hq
    obtain ⟨e,he,rfl⟩ := mem_image.mp hq
    exact bad e he)
  rw [sum_image inj] at b
  exact (sum_le_sum fun e he => inv_anti₀ (pos e he) (short e he)).trans b

private def hit (banned : Set Lattice) (e : Order) : Prop :=
  e.2 ∈ banned ∨ e.1-e.2 ∈ banned

/-- At a fixed output choose just one forbidden input per edge,
even when both are forbidden. -/
private theorem Bounds.out (h : Bounds G c banned T F) (k : Lattice)
    (R : Finset Order) (sub : R ⊆ G) (atv : ∀ e ∈ R, e.1 = k)
    (touch : ∀ e ∈ R, hit banned e) :
    T * (∑ e ∈ R, c e) ≤ 2*F * total inc c G (true,k) := by
  let f (e : Order) := if e.2 ∈ banned then e.2 else e.1-e.2
  have used (e : Order) : inc e (false,f e) := by
    change e.2 = f e ∨ e.1-e.2 = f e
    unfold f
    split <;> simp
  refine h.pay _ R sub atv f ?_ ?_ ?_
  · intro e he
    unfold f
    split
    · assumption
    · exact (touch e he).resolve_left (by assumption)
  · intro e _
    unfold f
    split
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
  · intro e he r hr eq
    exact determined h.oriented (sub he) (sub hr)
      ((atv e he).trans (atv r hr).symm) (used e) (eq.symm ▸ used r)

/-- At a fixed input, a forbidden output also determines the edge. -/
private theorem Bounds.input (h : Bounds G c banned T F) (p : Lattice)
    (R : Finset Order) (sub : R ⊆ G) (atv : ∀ e ∈ R, inc e (false,p))
    (bad : ∀ e ∈ R, e.1 ∈ banned) :
    T * (∑ e ∈ R, c e) ≤ 2*F * total inc c G (false,p) := by
  exact h.pay _ R sub atv Prod.fst bad (fun _ _ => le_max_left _ _)
    (fun _ he _ hr eq => determined h.oriented (sub he) (sub hr) eq (atv _ he) (atv _ hr))

/-- For a surviving input p we may also lose a split to the other
input e.1-p. This key determines the output, hence the whole split. -/
private theorem Bounds.other (h : Bounds G c banned T F) (p : Lattice)
    (hp : p ∉ banned) (R : Finset Order) (sub : R ⊆ G)
    (atv : ∀ e ∈ R, inc e (false,p)) (touch : ∀ e ∈ R, hit banned e) :
    T * (∑ e ∈ R, c e) ≤ 2*F * total inc c G (false,p) := by
  refine h.pay _ R sub atv (fun e => e.1-p) ?_ ?_ ?_
  · intro e he
    have hi : e.2 = p ∨ e.1-e.2 = p := atv e he
    rcases hi with eq|eq
    · rw [← eq]
      exact (touch e he).resolve_left (eq.symm ▸ hp)
    · rw [← eq, sub_sub_cancel]
      exact (touch e he).resolve_right (eq.symm ▸ hp)
  · intro e he
    have hi : e.2 = p ∨ e.1-e.2 = p := atv e he
    rcases hi with eq|eq
    · rw [← eq]
      exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [← eq, sub_sub_cancel]
      exact (le_max_right _ _).trans (le_max_right _ _)
  · exact fun e he r hr eq => determined h.oriented (sub he) (sub hr)
      (sub_left_inj.mp eq) (atv e he) (atv r hr)

private theorem Bounds.lost (h : Bounds G c banned T F) (v : Bool × Lattice)
    (free : v.2 ∉ banned) :
    T * (total inc c G v - total inc c (without G banned) v) ≤ 4*F * total inc c G v := by
  let S := G.filter fun e => inc e v
  let K := (without G banned).filter fun e => inc e v
  let R := S \ K
  have ks : K ⊆ S := filter_subset_filter _ subset
  have sub : R ⊆ G := fun e he => (mem_filter.mp (mem_sdiff.mp he).1).1
  have atv (e) (he : e ∈ R) : inc e v := (mem_filter.mp (mem_sdiff.mp he).1).2
  have touch (e) (he : e ∈ R) (ok : e.1 ∉ banned) : hit banned e := by
    by_contra bad
    exact (mem_sdiff.mp he).2 (mem_filter.mpr
      ⟨mem_without.mpr ⟨sub he,ok,not_or.mp bad⟩,atv e he⟩)
  change T * ((∑ e ∈ S, c e) - ∑ e ∈ K, c e) ≤ _
  rw [← sum_sdiff ks, add_sub_cancel_right]
  rcases v with ⟨b,k⟩
  cases b
  · have pay1 := h.input k (R.filter fun e => e.1 ∈ banned)
      (fun e he => sub (mem_filter.mp he).1)
      (fun e he => atv e (mem_filter.mp he).1) (fun _ he => (mem_filter.mp he).2)
    have pay2 := h.other k free (R.filter fun e => e.1 ∉ banned)
      (fun e he => sub (mem_filter.mp he).1)
      (fun e he => atv e (mem_filter.mp he).1)
      (fun e he => touch e (mem_filter.mp he).1 (mem_filter.mp he).2)
    rw [← sum_filter_add_sum_filter_not R (fun e => e.1 ∈ banned) c, mul_add]
    exact (add_le_add pay1 pay2).trans_eq (by ring)
  · have pay := h.out k R sub atv (fun e he => touch e he
      ((show e.1 = k from atv e he).symm ▸ free))
    exact pay.trans (mul_le_mul_of_nonneg_right (by linarith only [h.nn]) (h.total_nn _))

private theorem Bounds.local_bound (h : Bounds G c banned T F) (ht : 4*F < T)
    (e : Order) (he : e ∈ without G banned) (v : Bool × Lattice) (hv : inc e v) :
    (T-4*F) * longest e * c e < total inc c (without G banned) v := by
  obtain ⟨hG,hk,hq,hp⟩ := mem_without.mp he
  have free : v.2 ∉ banned := by
    unfold inc at hv
    split at hv
    · rwa [← hv]
    rcases hv with hv|hv <;> rwa [← hv]
  have h0 : 0 < T := by linarith only [h.nn, ht]
  have old := h.small e hG v hv
  rw [mul_assoc] at old ⊢
  simpa using RelayReuse.survives old h0 ht (h.lost v free)

private theorem outputs (R : Finset Order) (V : Finset Lattice) (c : Order → ℝ)
    (cover : ∀ e ∈ R, e.1 ∈ V) :
    (∑ k ∈ V, total inc c R (true,k)) = ∑ e ∈ R, c e := by
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (g := Prod.fst) cover c)
  apply sum_congr rfl
  intro k _
  unfold total
  exact sum_congr (by ext; simp [inc]) fun _ _ => rfl

/-- The sum at the inputs counts each split twice. The same identity
holds on the edges lost to forbidden outputs. -/
theorem inputs (R : Finset Order) (V : Finset Lattice) (c : Order → ℝ)
    (oriented : ∀ e ∈ R, (e.1,e.1-e.2) ∉ R)
    (cover : ∀ e ∈ R, e.2 ∈ V ∧ e.1-e.2 ∈ V) :
    (∑ p ∈ V, total inc c R (false,p)) = 2 * ∑ e ∈ R, c e := by
  simp_rw [total, sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro e he
  have ne : e.2 ≠ e.1-e.2 := by
    intro eq
    exact oriented e he (by rw [← eq]; exact he)
  calc
    _ = ∑ p ∈ V, ((if e.2 = p then c e else 0) +
        (if e.1-e.2 = p then c e else 0)) := by
      apply sum_congr rfl
      intro p _
      by_cases h : e.2 = p
      · subst p
        simp [inc, ne.symm]
      · simp [inc,h]
    _ = _ := by
      rw [sum_add_distrib, sum_ite_eq, sum_ite_eq, if_pos (cover e he).1,
        if_pos (cover e he).2, two_mul]

private theorem Bounds.by_input (h : Bounds G c banned T F) :
    T * (∑ e ∈ G with hit banned e, c e) ≤ 2*F * ∑ e ∈ G, c e := by
  let R := G.filter (hit banned)
  let V := G.image Prod.fst
  have cover : ∀ e ∈ G, e.1 ∈ V := fun _ he => mem_image_of_mem _ he
  have sub : R ⊆ G := filter_subset _ _
  rw [← outputs R V c (fun e he => cover e (sub he)), ← outputs G V c cover, mul_sum, mul_sum]
  apply sum_le_sum
  intro k _
  exact h.out k (R.filter fun e => inc e (true,k))
    (fun _ he => sub (mem_filter.mp he).1) (fun _ he => (mem_filter.mp he).2)
    (fun _ he => (mem_filter.mp (mem_filter.mp he).1).2)

private theorem Bounds.by_output (h : Bounds G c banned T F) :
    T * (∑ e ∈ G with e.1 ∈ banned, c e) ≤ 2*F * ∑ e ∈ G, c e := by
  let R := G.filter (fun e => e.1 ∈ banned)
  let V := G.image Prod.snd ∪ G.image (fun e => e.1-e.2)
  have cover : ∀ e ∈ G, e.2 ∈ V ∧ e.1-e.2 ∈ V := by
    intro e he
    exact ⟨mem_union_left _ (mem_image_of_mem _ he),
      mem_union_right _ (mem_image_of_mem (fun e => e.1-e.2) he)⟩
  have sub : R ⊆ G := filter_subset _ _
  have cost : T * (∑ p ∈ V, total inc c R (false,p)) ≤
      2*F * ∑ p ∈ V, total inc c G (false,p) := by
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro p _
    exact h.input p (R.filter fun e => inc e (false,p))
      (fun _ he => sub (mem_filter.mp he).1) (fun _ he => (mem_filter.mp he).2)
      (fun _ he => (mem_filter.mp (mem_filter.mp he).1).2)
  rw [inputs R V c (fun e he hq => h.oriented e (sub he) (sub hq))
    (fun e he => cover e (sub he)), inputs G V c h.oriented cover] at cost
  change T * (∑ e ∈ R, c e) ≤ _
  linarith only [cost]

private theorem Bounds.kept (h : Bounds G c banned T F) (ht : 4*F < T) :
    (1 - 4*F/T) * (∑ e ∈ G, c e) ≤ ∑ e ∈ without G banned, c e := by
  let R := G.filter (hit banned)
  let S := G.filter (fun e => e.1 ∈ banned)
  have sub : G \ without G banned ⊆ R ∪ S := by
    intro e he
    obtain ⟨hg,out⟩ := mem_sdiff.mp he
    by_cases hk : e.1 ∈ banned
    · exact mem_union_right _ (mem_filter.mpr ⟨hg,hk⟩)
    refine mem_union_left _ (mem_filter.mpr ⟨hg,?_⟩)
    by_contra bad
    exact out (mem_without.mpr ⟨hg,hk,not_or.mp bad⟩)
  have cover : (∑ e ∈ G \ without G banned, c e) ≤ (∑ e ∈ R, c e) + ∑ e ∈ S, c e := by
    rw [← sum_union_inter]
    refine le_add_of_le_of_nonneg (sum_le_sum_of_subset_of_nonneg sub ?_) ?_
    · intro e he _
      exact h.pos e (by rcases mem_union.mp he with hh|hh <;> exact (mem_filter.mp hh).1)
    · exact sum_nonneg fun e he => h.pos e (mem_filter.mp (mem_inter.mp he).1).1
  have pos : 0 < T := by linarith only [h.nn,ht]
  have weighed := mul_le_mul_of_nonneg_left cover pos.le
  rw [mul_add] at weighed
  have lost := weighed.trans (add_le_add h.by_input h.by_output)
  rw [sub_mul, one_mul, div_mul_eq_mul_div, sub_le_comm, le_div_iff₀ pos]
  have decomp := sum_sdiff (f := c) (subset (G := G) (banned := banned))
  linarith only [lost, congrArg (T * ·) decomp]

/-- The current pairs survive every signed deletion of weight at most
2F, including infinite lists. The new local threshold is T-4F. In the
total, count the losses at *both* inputs before dividing by two. This
gives 4F/T in place of the paper's sufficient 6F/T. -/
theorem robust (G : Finset Order) (c : Order → ℝ) {T F : ℝ}
    (ht : 4*F < T) (oriented : ∀ e ∈ G, (e.1,e.1-e.2) ∉ G)
    (pos : ∀ e ∈ G, 0 ≤ c e)
    (small : ∀ e ∈ G, ∀ v, inc e v → T * longest e * c e < total inc c G v)
    (banned : Set Lattice) (nz : 0 ∉ banned)
    (budget : ∀ R : Finset Lattice, ↑R ⊆ banned → (∑ k ∈ R, (length k)⁻¹) ≤ 2*F) :
    (∀ e ∈ without G banned, ∀ v, inc e v →
      (T-4*F) * longest e * c e < total inc c (without G banned) v) ∧
    (1 - 4*F/T) * (∑ e ∈ G, c e) ≤ ∑ e ∈ without G banned, c e := by
  have h : Bounds G c banned T F := ⟨oriented,pos,small,nz,budget⟩
  exact ⟨h.local_bound ht, h.kept ht⟩

/-- Take both signs of each forbidden representative. -/
def signed (A : Set Lattice) : Set Lattice := {k | k ∈ A ∨ -k ∈ A}

theorem signed_budget {A : Set Lattice}
    (cap : ∀ R : Finset Lattice, ↑R ⊆ A → (∑ k ∈ R, (length k)⁻¹) ≤ F)
    (R : Finset Lattice) (sub : ↑R ⊆ signed A) :
    (∑ k ∈ R, (length k)⁻¹) ≤ 2*F := by
  have pos := cap (R.filter (· ∈ A)) (fun _ h => (mem_filter.mp h).2)
  have neg := cap ((R.filter (· ∉ A)).image Neg.neg) (by
    intro k hk
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hk
    obtain ⟨hr,hn⟩ := mem_filter.mp hq
    exact (sub hr).resolve_left hn)
  rw [sum_image neg_injective.injOn] at neg
  simp only [MildState.length_neg] at neg
  rw [← sum_filter_add_sum_filter_not R (· ∈ A), two_mul]
  exact add_le_add pos neg

/-- Substitute the date-dependent allowance and threshold in (59).
The representatives A can be chosen anew at each date. -/
theorem current (G : Finset Order) (c : Order → ℝ) {X Z K L B α β : ℝ}
    (hx : 0 ≤ X) (hz : 0 ≤ Z) (hb : 0 ≤ B) (hl : 0 ≤ L)
    (room : L < K - 4*B) (share : α ≤ (1 - 4*B/K) * β)
    (oriented : ∀ e ∈ G, (e.1,e.1-e.2) ∉ G)
    (pos : ∀ e ∈ G, 0 ≤ c e)
    (small : ∀ e ∈ G, ∀ v, inc e v →
      K * (1+X) * longest e * c e < total inc c G v)
    (big : β * Z < ∑ e ∈ G, c e)
    (A : Set Lattice) (nz : 0 ∉ A)
    (cap : ∀ R : Finset Lattice, ↑R ⊆ A → (∑ k ∈ R, (length k)⁻¹) ≤ B*(1+X)) :
    α * Z < (∑ e ∈ without G (signed A), c e) ∧
    ∀ e ∈ without G (signed A), ∀ v, inc e v →
      L * (1+X) * longest e * c e < total inc c (without G (signed A)) v := by
  have one : 0 < 1+X := by positivity
  have gap : 4*B < K := by linarith only [hl, room]
  have hk := (show 0 ≤ 4*B by positivity).trans_lt gap
  have ht : 4 * (B * (1+X)) < K * (1+X) := by
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right gap one
  have frac : 0 < 1 - 4*B/K := sub_pos.mpr ((div_lt_one hk).mpr gap)
  obtain ⟨loc,kept⟩ := robust G c ht oriented pos small (signed A)
    (by simpa [signed] using nz) (signed_budget cap)
  constructor
  · rw [← mul_assoc 4 B, mul_div_mul_right _ _ one.ne'] at kept
    refine lt_of_lt_of_le ?_ kept
    refine (mul_le_mul_of_nonneg_right share hz).trans_lt ?_
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left big frac
  · intro e he v hv
    apply lt_of_le_of_lt _ (loc e he v hv)
    have coeff : L * (1+X) ≤ K * (1+X) - 4 * (B * (1+X)) := by
      rw [← mul_assoc 4 B, ← sub_mul]
      exact mul_le_mul_of_nonneg_right room.le one.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coeff
      (le_max_of_le_left (norm_nonneg _))) (pos e (subset he))

end
end APulso.RelayDeletion
