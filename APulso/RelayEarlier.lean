import APulso.RelayNames

/-! At each earlier split the same choice avoids the original set
of names and the finite list accumulated so far. Both input names
pay their own reciprocal weights, even when only one is followed. -/

namespace APulso.RelayEarlier
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set
open RelayMarks RelayRank RelayNames SupplyBound FourierProducts
open scoped Classical
noncomputable section

variable {u : ℝ → State} {s b t v θ η M A K δ : ℝ}
  {F : Set Lattice} {L : Finset Lattice} {d n : ℕ} {k : Lattice}

private theorem room (valid : ∀ S : Finset Lattice, ↑S ⊆ F →
      (∑ a ∈ S, RelayLoss.weight a) ≤ A)
    (cost : (∑ a ∈ L, RelayLoss.weight a) ≤ K) :
    RelayLoss.Budget (F ∪ (L : Set Lattice)) (A + K) :=
  fun S sub => RelayForest.combined_bound RelayLoss.weight_nn valid L cost S (fun _ h => sub _ h)

private theorem fresh {P Q : RelayMarks.Rows}
    (occ : 0 < ‖(u t).val k‖) (hM : 0 ≤ M) (hd : 0 < δ)
    (slack : η + δ < 1) (pass : Passing u η M P Q k t v)
    (rank : n + 1 ≤ cap (length k)) (valid : RelayLoss.Budget F A)
    (reserve : 8 * A + 108 ≤ (δ * M) ^ 2) :
    ∃ q ∈ eligible k (P v) (Q v), ¬RelayLoss.banned n F q ∧ ¬RelayLoss.banned n F (k - q) ∧
      RelayLoss.weight q ≤ (1 / 2 : ℝ) ^ n ∧ RelayLoss.weight (k - q) ≤ (1 / 2 : ℝ) ^ n ∧
      k - q ≠ q ∧ k - q ≠ -q ∧ 0 < along (direction (u t) k) (combined (u v) (k - q) q) := by
  have hk : k ≠ 0 := by
    rintro rfl
    simp [(u t).property.1.1] at occ
  obtain ⟨q, mem, fq, fp, wq, wp, pos⟩ := RelayLoss.fresh hk
    (direction_norm _ _ occ).le hM hd slack pass.1 pass.2.le
    (SupplyLabels.eligible_swap k (P v) (Q v)) rank valid reserve
  refine ⟨q, mem, fq, fp, wq, wp, ?_, ?_, pos⟩
  · intro eq
    simp [combined, Brocot.incoming, advectTerm, eq, (u v).property.1.2.2, projection, along] at pos
  intro eq
  exact hk ((sub_eq_iff_eq_add.mp eq).trans (neg_add_cancel q))

theorem empty (u : ℝ → State) (s b θ η M t : ℝ) (d : ℕ) (x : Node) :
    ¬ Mark u s b θ η M t (d + 1) 0 x := by
  rintro ⟨_, _, mem⟩
  exact Set.notMem_empty _ mem

/-- The child may already have reached its own cap. Its stage in
that case is the cap, and still strictly below the parent's rank. -/
private theorem relay (hv : v ∈ Ioo s b) (t : ℝ)
    (mem : k ∈ stage u s θ η M (marked u s θ η M d) n v) :
    ∃ i ≤ n, Mark u s b θ η M t (d + 1) i (some v, k) :=
  ⟨min n (cap (length k)), min_le_left _ _, hv, min_le_right _ _,
    (stage_min u s θ η M _ n v k).mp mem⟩

private theorem outside (no : ¬ RelayLoss.banned n (F ∪ (L : Set Lattice)) k) :
    name k ∉ F ∧ name k ∉ L := by
  have h : name k ∉ F ∪ (L : Set Lattice) := by
    intro mem
    apply no
    rcases name_sign k with eq | eq
    · exact .inl (eq ▸ mem)
    exact .inr (.inl (eq ▸ mem))
  exact ⟨fun mem => h (.inl mem), fun mem => h (.inr mem)⟩

/-- The date of each chosen split is strictly earlier than the
receiving date. Its two inputs have the same date. The finite list
can grow throughout the construction while F stays fixed. -/
theorem choose (u : ℝ → State) (s b t : ℝ) {θ η M A K δ : ℝ} (hθ : 0 < θ)
    (hM : 0 ≤ M) (hd : 0 < δ) (slack : η + δ < 1)
    (reserve : 8 * (A + K) + 108 ≤ (δ * M) ^ 2) (F : Set Lattice)
    (valid : ∀ S : Finset Lattice, ↑S ⊆ F → (∑ a ∈ S, RelayLoss.weight a) ≤ A) :
    RelayChoice.Choice key (RelayForest.avoiding key (Split u s b θ η M t) F)
      (Mark u s b θ η M t) RelayLoss.weight K := by
  intro d n x hx L cost
  obtain ⟨rank, active⟩ : n + 1 ≤ cap (length x.2) ∧
      x.2 ∈ stage u s θ η M (marked u s θ η M d) (n + 1) (date t x) := hx.2
  obtain ⟨occ, paid⟩ := (stage_step rank).mp active
  obtain ⟨v, earlier, pass⟩ := earlier_of_pos ((mul_pos hθ occ).trans paid)
  have hv : v ∈ Ioo s b := ⟨earlier.1, earlier.2.trans hx.1.2⟩
  obtain ⟨q, mem, fq, fp, wq, wp, ne, opp, pos⟩ :=
    fresh occ hM hd slack pass rank (room valid cost) reserve
  obtain ⟨pF, pL⟩ := outside fp
  obtain ⟨qF, qL⟩ := outside fq
  refine ⟨(some v, x.2 - q), (some v, q),
    ⟨⟨v, d, n, rfl, rfl, rfl, earlier, hx, pass, mem, pos⟩, pF, qF⟩,
    (fun eq => (name_iff.mp eq).elim ne opp), pL, qL,
    (weight_name _).trans_le wp, (weight_name _).trans_le wq, ?_⟩
  rcases mem with ⟨qP, pP⟩ | qQ | pQ
  · exact Or.inl ⟨mark_of_mem hv pP, mark_of_mem hv qP⟩
  · exact Or.inr ⟨_, Or.inr rfl, relay hv t qQ⟩
  exact Or.inr ⟨_, Or.inl rfl, relay hv t pQ⟩

end
end APulso.RelayEarlier
