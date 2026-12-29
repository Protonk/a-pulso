import APulso.RelayNames

/-! Select current triples with disjoint names, at a single date.
Each new deletion uses all names already selected, in addition to
the external list, which may be infinite. -/

namespace APulso.RelayStarts
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime RelayPositive RelayInterval
open RelayRoots RelayVertices RelayDeletion RelayNames
open RelayOrders (Order)
open scoped Classical
noncomputable section

variable {x : State} {Q : Set Lattice} {G : Finset Order} {A L α V ε : ℝ}

/-- At a fixed output k the sole additional coincidence of names
would use the input -k. At most one oriented pair does this. -/
private theorem fresh (h : Kept x Q G L α) (hl : 1 ≤ L) (hp : 0 < α) :
    ∃ e ∈ G, ¬ inc e (false, -e.1) := by
  have ne : G.Nonempty := by
    by_contra hn
    have pos := (mul_nonneg hp.le (Z_nn x)).trans_lt h.big
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at pos
    exact lt_irrefl _ pos
  obtain ⟨a,ha⟩ := ne
  have many := RelayApplication.uses h (zero_le_one.trans hl) (true,a.1) ⟨a,ha,rfl⟩
  have lower : 1 ≤ L * (1 + X x) * length a.1 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hl (le_add_of_nonneg_right (X_nn _)))
      (frequency_gap (distinct (h.positive a ha)).1)
  by_contra! bad
  have few : (G.filter fun e => inc e (true,a.1)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e he f hf
    obtain ⟨es,ei⟩ := Finset.mem_filter.mp he
    obtain ⟨fs,fi⟩ := Finset.mem_filter.mp hf
    change e.1 = a.1 at ei
    change f.1 = a.1 at fi
    refine determined h.oriented es fs (ei.trans fi.symm) (p := -a.1) ?_ ?_
    · rw [← ei]
      exact bad e es
    · rw [← fi]
      exact bad f fs
  exact (lower.trans_lt many).not_ge (by exact_mod_cast few)

private def eraseZero (F : Set Lattice) (S : Finset Lattice) : Set Lattice :=
  {k | k ≠ 0 ∧ (k ∈ F ∨ k ∈ S)}

private theorem allowed {F : Set Lattice} {S : Finset Lattice} {N : ℕ}
    (ha : 0 ≤ A)
    (valid : ∀ R : Finset Lattice, ↑R ⊆ F → (∑ k ∈ R, RelayLoss.weight k) ≤ A)
    (small : S.card ≤ 3*N) : Allowed x (A + 3*N) (eraseZero F S) := by
  refine ⟨fun h => h.1 rfl, ?_⟩
  intro R sub
  have first := valid (R.filter (· ∈ F)) (fun _ ha => (Finset.mem_filter.mp ha).2)
  have rest : R.filter (· ∉ F) ⊆ S := by
    intro k hk
    obtain ⟨hr,hf⟩ := Finset.mem_filter.mp hk
    exact (sub hr).2.resolve_left hf
  have more : (∑ k ∈ R with k ∉ F, RelayLoss.weight k) ≤ 3 * (N : ℝ) := by
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun k _ =>
      inv_le_one_of_one_le₀ (le_max_left _ _)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_le_card rest).trans small
  have eq : (∑ k ∈ R, (length k)⁻¹) = ∑ k ∈ R, RelayLoss.weight k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [RelayLoss.weight, max_eq_right (frequency_gap (sub hk).1)]
  rw [eq, ← Finset.sum_filter_add_sum_filter_not R (· ∈ F)]
  exact (add_le_add first more).trans (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (X_nn _)))

private theorem nodup {e : Order} (pos : 0 < c x e)
    (clean : ¬ inc e (false, -e.1)) : ((triple e).map key).Nodup := by
  obtain ⟨hk,_,_,kq,kp,qp⟩ := distinct pos
  have flip {a b : Lattice} (eq : a = -b) : b = -a := by rw [eq, neg_neg]
  have kq' : e.1 ≠ -e.2 := fun eq => clean (.inl (flip eq))
  have kp' : e.1 ≠ -(e.1-e.2) := fun eq => clean (.inr (flip eq))
  have qp' : e.2 ≠ -(e.1-e.2) := by
    intro eq
    apply hk
    rw [← sub_add_cancel e.1 e.2, add_comm]
    exact eq_neg_iff_add_eq_zero.mp eq
  simp [triple, key, -neg_sub, name_iff, kq, kp, qp, kq', kp', qp']

private theorem unlisted {k : Lattice} {F : Set Lattice} {S : Finset Lattice}
    (hk : k ≠ 0) (free : k ∉ signed (eraseZero F S)) :
    name k ∉ F ∧ name k ∉ S := by
  have hn : ¬(name k ∈ F ∨ name k ∈ S) := by
    intro h
    apply free
    rcases name_sign k with eq | eq <;> rw [eq] at h
    · exact .inl ⟨hk,h⟩
    · exact .inr ⟨neg_ne_zero.mpr hk,h⟩
  exact not_or.mp hn

variable {N : ℕ}

private theorem choose (h : Works x Q G (A + 3*N) L α V ε)
    (ha : 0 ≤ A) (hl : 3 ≤ L) (hp : 0 < α)
    {F : Set Lattice}
    (valid : ∀ S : Finset Lattice, ↑S ⊆ F → (∑ a ∈ S, RelayLoss.weight a) ≤ A)
    (S : Finset Lattice) (small : S.card ≤ 3*N) :
    ∃ e ∈ G, ((triple e).map key).Nodup ∧
      (∀ y ∈ triple e, y.1 = none ∧ y.2 ∈ Q) ∧
      (∀ k ∈ (triple e).map key, k ∉ F ∧ k ∉ S) := by
  have kept := h.1 _ (allowed ha valid small)
  obtain ⟨e,he,clean⟩ := fresh kept (by linarith) hp
  obtain ⟨hk,hq,hp',_⟩ := distinct (kept.positive e he)
  obtain ⟨ok,oq,op⟩ := kept.membership e he
  obtain ⟨mem,fk,fq,fp⟩ := mem_without.mp he
  refine ⟨e,mem,nodup (kept.positive e he) clean,?_,?_⟩
  · simp [triple,ok,oq,op]
  · intro k hmem
    simp only [triple, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, key] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact unlisted hk fk
    · exact unlisted hq fq
    · exact unlisted hp' fp

/-- Start N distinct current triples even after forbidding any list of
weight at most A. The same list of triples also records which three
nodes belong to each edge. -/
theorem start (h : Works x Q G (A + 3*N) L α V ε)
    (ha : 0 ≤ A) (hl : 3 ≤ L) (hp : 0 < α) (F : Set Lattice)
    (valid : ∀ S : Finset Lattice, ↑S ⊆ F → (∑ a ∈ S, RelayLoss.weight a) ≤ A) :
    ∃ xs : List Node, Ready G N xs ∧ xs.length = 3*N ∧ (xs.map key).Nodup ∧
      (∀ y ∈ xs, y.1 = none ∧ y.2 ∈ Q) ∧
      (∀ y ∈ xs, RelayLoss.weight (key y) ≤ 1) ∧
      Disjoint F ((xs.map key).toFinset : Set Lattice) := by
  suffices build : ∀ n ≤ N, ∃ xs : List Node, Ready G n xs ∧ xs.length = 3*n ∧
      (xs.map key).Nodup ∧ (∀ y ∈ xs, y.1 = none ∧ y.2 ∈ Q) ∧
      (∀ k ∈ xs.map key, k ∉ F) by
    obtain ⟨xs,ok,size,unique,mem,out⟩ := build N le_rfl
    refine ⟨xs,ok,size,unique,mem,fun _ _ => inv_le_one_of_one_le₀ (le_max_left _ _),?_⟩
    exact Set.disjoint_left.mpr fun k hk hxs => out k (List.mem_toFinset.mp hxs) hk
  intro n hn
  induction n with
  | zero => exact ⟨[],⟨[],rfl,by simp, rfl⟩,by simp⟩
  | succ n ih =>
    obtain ⟨xs,ready,size,unique,mem,out⟩ := ih (Nat.le_of_succ_le hn)
    have small : (xs.map key).toFinset.card ≤ 3*N := by
      refine (List.toFinset_card_le _).trans ?_
      rw [List.length_map, size]
      exact Nat.mul_le_mul_left _ (Nat.le_of_succ_le hn)
    obtain ⟨e,he,localUnique,marked,away⟩ := choose h ha hl hp valid _ small
    refine ⟨triple e ++ xs,?_,?_,?_,?_,?_⟩
    · obtain ⟨es,len,good,eq⟩ := ready
      refine ⟨e :: es,by simp [len],?_,by rw [List.flatMap_cons,eq]⟩
      intro a hmem
      rcases List.mem_cons.mp hmem with rfl | ha
      · exact he
      · exact good a ha
    · rw [List.length_append, size]
      simp only [triple, List.length_cons, List.length_nil]
      omega
    · rw [List.map_append, List.nodup_append]
      refine ⟨localUnique,unique,?_⟩
      rintro k hk _ hs rfl
      exact (away k hk).2 (List.mem_toFinset.mpr hs)
    · intro a hmem
      exact (List.mem_append.mp hmem).elim (marked a) (mem a)
    · rw [List.map_append]
      intro k hk
      exact (List.mem_append.mp hk).elim (fun hk => (away k hk).1) (out k)

end
end APulso.RelayStarts
