import APulso.RelayInterval

/-! Recover the local comparisons in (59) after screening a finite set
of splits. At a place whose share has fallen to a tenth, discard the
whole remaining incident set. A place can be used in this way only once. -/

namespace APulso.SquareRepair
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Finset RelayOrders RelayVertices RelayPeel
open scoped Classical
noncomputable section

variable {G F R : Finset Order} {w : Order → ℝ}

def Retains (w : Order → ℝ) (G R : Finset Order) : Prop :=
  ∀ e ∈ R, ∀ v, inc e v → total inc w G v < 10 * total inc w R v

/-- Record just the places used for removal. All their original edges
will be absent from the final set. -/
private theorem prune (w : Order → ℝ) (G F : Finset Order) :
    ∃ (R : Finset Order) (V : Finset (Bool × Lattice)), R ⊆ F ∧ Retains w G R ∧
      (∀ v ∈ V, ∃ e ∈ F, inc e v) ∧ (∀ v ∈ V, ∀ e ∈ R, ¬ inc e v) ∧
      10 * ((∑ e ∈ F, w e) - ∑ e ∈ R, w e) ≤ ∑ v ∈ V, total inc w G v := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases ok : Retains w G F
    · exact ⟨F,∅,Subset.rfl,ok,by simp,by simp,by simp⟩
    unfold Retains at ok
    push Not at ok
    obtain ⟨e,he,v,hv,small⟩ := ok
    let K := F.filter fun i => ¬inc i v
    have sub : K ⊆ F := filter_subset _ _
    have lt : K ⊂ F := ⟨sub,fun h => (mem_filter.mp (h he)).2 hv⟩
    obtain ⟨R,V,cut,keeps,seen,gone,cost⟩ := ih K lt
    have fresh : v ∉ V := by
      intro hv'
      obtain ⟨f,hf,hit⟩ := seen v hv'
      exact (mem_filter.mp hf).2 hit
    refine ⟨R,insert v V,cut.trans sub,keeps,?_,?_,?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl|old
      · exact ⟨e,he,hv⟩
      obtain ⟨f,hf,hit⟩ := seen u old
      exact ⟨f,sub hf,hit⟩
    · intro u hu f hf
      rcases mem_insert.mp hu with rfl|old
      · exact (mem_filter.mp (cut hf)).2
      exact gone u old f hf
    · rw [sum_insert fresh]
      have split : total inc w F v + (∑ i ∈ K, w i) = ∑ i ∈ F, w i :=
        sum_filter_add_sum_filter_not F (fun i => inc i v) w
      linarith only [split,cost,small]

private theorem triple (V : Finset (Bool × Lattice)) (e : Order) :
    (V.filter (inc e)).card ≤ 3 := by
  have sub : V.filter (inc e) ⊆ {(true,e.1),(false,e.2),(false,e.1-e.2)} := by
    rintro ⟨tag,k⟩ h
    have hit := (mem_filter.mp h).2
    cases tag <;> simpa [inc,eq_comm] using hit
  exact (card_le_card sub).trans (by
    apply (card_insert_le ..).trans
    have h := card_insert_le (false,e.2) ({(false,e.1-e.2)} : Finset (Bool × Lattice))
    rw [card_singleton] at h
    omega)

/-- Sum the original charges over places used in the repair. Each
missing split occurs at most three times. -/
private theorem charge (pos : ∀ e ∈ G, 0 ≤ w e) (V : Finset (Bool × Lattice))
    (gone : ∀ v ∈ V, ∀ e ∈ R, ¬ inc e v) :
    (∑ v ∈ V, total inc w G v) ≤ 3 * ∑ e ∈ G \ R, w e := by
  have eq (v) (hv : v ∈ V) : total inc w G v = total inc w (G \ R) v := by
    unfold total
    refine sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun h => ⟨⟨h.1,fun hr => gone v hv e hr h.2⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
  rw [sum_congr rfl eq]
  unfold total
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro e he
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast triple V e) (pos _ (mem_sdiff.mp he).1)

/-- If the initial screening leaves F, the repair to R loses at most
10/7 times the original loss, counting the screening itself. -/
theorem repair (sub : F ⊆ G) (pos : ∀ e ∈ G, 0 ≤ w e) :
    ∃ R ⊆ F, Retains w G R ∧
      7 * (∑ e ∈ G \ R, w e) ≤ 10 * ∑ e ∈ G \ F, w e := by
  obtain ⟨R,V,cut,keep,_,gone,cost⟩ := prune w G F
  refine ⟨R,cut,keep,?_⟩
  have all := cost.trans (charge pos V gone)
  linarith only [all,sum_sdiff (f := w) sub,sum_sdiff (f := w) (cut.trans sub)]

open RelayPositive RelayInterval RelayRoots RelayMarks RelayDeletion

variable {x : State} {P : Set Lattice} {K α₀ β δ : ℝ}

/-- A screened subset F need not pass the local comparison. The
repaired subset R does, with the original threshold divided by ten. -/
theorem kept (orig : Kept x P G (10*K) α₀) (sub : F ⊆ G)
    (cut : (∑ e ∈ G \ F, c x e) ≤ δ * ∑ e ∈ G, c x e)
    (room : δ < 7/10) (share : β ≤ (1-10*δ/7)*α₀) :
    ∃ R ⊆ F, Retains (c x) G R ∧
      7 * (∑ e ∈ G \ R, c x e) ≤ 10 * (∑ e ∈ G \ F, c x e) ∧ Kept x P R K β := by
  obtain ⟨R,rf,keep,loss⟩ := repair sub (fun e he => (orig.positive e he).le)
  have rg := rf.trans sub
  refine ⟨R,rf,keep,loss,orig.oriented.subset rg,
    fun e he => orig.membership e (rg he),fun e he => orig.positive e (rg he),?_,?_⟩
  · have positive : 0 < 1-10*δ/7 := by linarith only [room]
    have start := mul_le_mul_of_nonneg_right share (Z_nn x)
    rw [mul_assoc] at start
    refine (start.trans_lt (mul_lt_mul_of_pos_left orig.big positive)).trans_le ?_
    linarith only [cut,loss,sum_sdiff (f := c x) rg]
  · intro e he v hit
    have h := (orig.small e (rg he) v hit).trans (keep e he v hit)
    linarith only [h]

variable {u : ℝ → State} {f : ℝ → Coeffs} {s b t θ η M A L α : ℝ} {d : ℕ}

/-- Repair at the central date. Keep this graph on one open interval
before the list of forbidden names is specified. Each date may use any
permitted list, including an infinite one. -/
theorem interval (arc : Arc u f s b) (ht : t ∈ Set.Ioo s b) (hm : 0 ≤ M)
    (orig : Kept (u t) (marked u s θ η M d t) G (10*K) α₀) (sub : F ⊆ G)
    (cut : (∑ e ∈ G \ F, c (u t) e) ≤ δ * ∑ e ∈ G, c (u t) e)
    (room : δ < 7/10) (share : β ≤ (1-10*δ/7)*α₀)
    (ha : 0 ≤ A) (hl : 0 ≤ L) (large : L < K - 4*A) (reserve : α ≤ (1-4*A/K)*β) :
    ∃ R ⊆ F, Retains (c (u t)) G R ∧
      7 * (∑ e ∈ G \ R, c (u t) e) ≤ 10 * (∑ e ∈ G \ F, c (u t) e) ∧
      ∃ l r, t ∈ Set.Ioo l r ∧ Set.Ioo l r ⊆ Set.Ioo s b ∧ ∀ y ∈ Set.Ioo l r,
        Kept (u y) (marked u s θ η M d y) R K β ∧
        ∀ B, Allowed (u y) A B →
          Kept (u y) (marked u s θ η M d y) (without R (signed B)) L α := by
  obtain ⟨R,rf,keep,loss,h⟩ := kept orig sub cut room share
  obtain ⟨l,r,hit,inner,near⟩ := RelayOpen.interval arc ht hm R h.oriented h.membership
    h.positive h.big h.small
  refine ⟨R,rf,keep,loss,l,r,hit,inner,?_⟩
  intro y hy
  obtain ⟨orient,mem,pos,big,loc⟩ := near y hy
  refine ⟨⟨orient,mem,pos,big,loc⟩,?_⟩
  intro B ok
  obtain ⟨enough,strict⟩ := RelayDeletion.current R (c (u y)) (X_nn _) (Z_nn _)
    ha hl large reserve orient (fun e he => (pos e he).le) loc big B ok.1 ok.2
  exact ⟨orient.subset RelayDeletion.subset,
    fun e he => mem e (RelayDeletion.subset he),fun e he => pos e (RelayDeletion.subset he),
    enough,strict⟩

end
end APulso.SquareRepair
