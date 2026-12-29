import APulso.RelayDepth

/-! Application of §§1.33.13–19 to the actual forced motion.
A missed horizon supplies a nonempty open interval after any attained
prefix. The same current pairs work for all deletions there, and the
earlier orders may be chosen again for every receiving date. -/

namespace APulso.RelayApplication
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime MeasureTheory Set Filter
open scoped Classical
noncomputable section

open RelayRoots RelayMarks RelayLate RelayInterval RelayOrders RelayPositive
open RelayVertices
open RelayDeletion (without signed determined)

variable {a x : State} {g v : ℝ → State} {b H s θ η M β A L α V ε : ℝ} {d : ℕ}
  {Q : Set Lattice} {G : Finset Order}

/-- A place that survives has a strict lower bound on the number of
different pairs there. The input and output roles are kept separate. -/
theorem uses (h : Kept x Q G L α) (hl : 0 ≤ L) (v : Bool × Lattice)
    (seen : ∃ e ∈ G, inc e v) :
    L * (1 + X x) * length v.2 < ((G.filter fun e => inc e v).card : ℝ) := by
  let S := G.filter fun e => inc e v
  obtain ⟨e,he,iv⟩ := seen
  have ne : S.Nonempty := ⟨e, Finset.mem_filter.mpr ⟨he,iv⟩⟩
  have pos : 0 < ∑ e ∈ S, c x e := Finset.sum_pos
    (fun a ha => h.positive a (Finset.mem_filter.mp ha).1) ne
  have key (a : Order) (i : inc a v) : length v.2 ≤ longest a := by
    unfold inc at i
    split at i
    · rw [← i]; exact le_max_left _ _
    rcases i with eq|eq
    · rw [← eq]; exact le_max_of_le_right (le_max_right _ _)
    · rw [← eq]; exact le_max_of_le_right (le_max_left _ _)
  apply (mul_lt_mul_iff_left₀ pos).mp
  rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_lt_sum_of_nonempty ne
  intro a ha
  obtain ⟨mem,i⟩ := Finset.mem_filter.mp ha
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (key a i) (mul_nonneg hl (add_nonneg zero_le_one (X_nn _))))
    (h.positive a mem).le) (h.small a mem v i)

/-- Different uses of a single input give different outputs. -/
theorem outputs (h : Kept x Q G L α) (hl : 0 ≤ L) {k : Lattice} (hk : k ∈ inputs G) :
    L * (1 + X x) * length k <
      (((G.filter fun e => inc e (false,k)).image Prod.fst).card : ℝ) := by
  rw [Finset.card_image_of_injOn]
  · apply uses h hl (false,k)
    rcases Finset.mem_union.mp hk with i|i
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp i
      exact ⟨e,he,Or.inl rfl⟩
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp i
    exact ⟨e,he,Or.inr rfl⟩
  intro e he f hf eq
  obtain ⟨es,ei⟩ := Finset.mem_filter.mp he
  obtain ⟨fs,fi⟩ := Finset.mem_filter.mp hf
  exact determined h.oriented es fs eq ei fi

/-- Adjustable (50) for the actual capped rows, at every fixed
depth and from every attained start. -/
theorem excess (base : Prefix a g b H s v) (hb : 0 ≤ b)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H))
    (miss : forcedEndpoint g b H a = none) (ht : θ < 1) (he : 0 < η)
    (hm : 0 ≤ M) (d : ℕ) (hβ : β < 1) :
    RelaySurplus.Unbounded a g b H s θ η M d β :=
  RelayCritical.unbounded base hb cg miss he hm hβ (RelayDepth.uniform (v s)
    ((Primitive.continuous3 cg).mono (Icc_subset_Icc_left (hb.trans base.date.1))) ht hm he d).omitted

/-- (59) and (64) simultaneously. V bounds the sparse selections at the
current date. U controls earlier assignments along all attained prefixes. -/
theorem window {U : ℝ → ℝ} (base : Prefix a g b H s v) (hb : 0 ≤ b)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H))
    (miss : forcedEndpoint g b H a = none) (B : Budget a g b H U)
    (ht : θ ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ A) (hl : 0 ≤ L) (hv : 0 ≤ V)
    (hp : α ∈ Ioo (0 : ℝ) 1) (he : 0 < ε) (hm : 0 ≤ M) (hd : 0 < d) :
    Window a g b H s θ M d A L α V ε U := by
  refine RelayInterval.application base hb cg miss B ht.1 ha hl hv hp he hm hd ?_
  intro r w _ p η β e hβ
  exact excess p hb cg miss ht.2 e.1 hm d hβ.2

/-- Use the transported input at only one output at a time. We ask this
of the absolute sum, so keeping both orders of every selected unordered
pair is allowed when both input keys satisfy the rule. -/
def One (S : Lattice → Set Lattice) : Prop :=
  ∀ k j q, q ∈ S k → q ∈ S j → k = j

/-- A miss alone, with the prescribed regular force, supplies the
interval. No additional bound on the forced run is an input here. -/
theorem switching (base : Prefix a g b H s v) (hb : 0 ≤ b)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H))
    (miss : forcedEndpoint g b H a = none) (ht : θ ∈ Ioo (0 : ℝ) 1)
    (ha : 0 ≤ A) (hl : 0 ≤ L) (hp : α ∈ Ioo (0 : ℝ) 1) (he : 0 < ε)
    (hm : 0 ≤ M) (hd : 0 < d) :
    ∃ r e u η G l h, s ≤ r ∧ Prefix a g b H r u ∧ r < e ∧ Prefix a g b H e u ∧
      η ∈ Ioo (0 : ℝ) 1 ∧ l < h ∧ Ioo l h ⊆ Ioo r e ∧ ∀ t ∈ Ioo l h,
      (∀ S, One S → (∑' k, RelaySurplus.selected (u t) S k) < ε * Z (u t)) ∧
      ∀ F, Allowed (u t) A F →
        let J := without G (signed F)
        let I := inputs J
        Kept (u t) (marked u r θ η M d t) J L α ∧
        α ^ 2 < 312 * (∑ k ∈ I, length k * ‖(u t).val k‖ ^ 2) ∧
        0 < RelayActual.demand u r t θ η M d I ∧
        ∀ S : RelayMotion.Mask,
          (∀ k q, MeasurableSet {x | x ∈ Ioo r t ∧ q ∈ S x k}) →
          (∀ x ∈ Ioo r t, One (S x)) →
          RelayMotion.total (u t) I (RelayMotion.received u S r t) /
            RelayActual.demand u r t θ η M d I < ε := by
  have B := constant a ((Primitive.continuous3 cg).mono (Icc_subset_Icc_left hb)) zero_le_one
  obtain ⟨r,e,u,η,G,l,h,sr,p,heta,lh,inside,all⟩ :=
    window base hb cg miss B ht ha hl zero_le_one hp he hm hd
  obtain ⟨y,yl,yh⟩ := exists_between lh
  have re := (inside (show y ∈ Ioo l h from ⟨yl,yh⟩)).1.trans (inside ⟨yl,yh⟩).2
  refine ⟨r,e,u,η,G,l,h,sr,p.restrict ⟨base.date.1.trans sr,re.le⟩,re,p,heta,lh,inside,?_⟩
  intro t hit
  obtain ⟨works,receipt⟩ := all t hit
  refine ⟨fun S only => works.2 S (RelaySource.one_output S only),?_⟩
  intro F allowed
  have kept := works.1 F allowed
  obtain ⟨R,P,mem,high⟩ := kept.current
  have empty : RelayMotion.Selection (fun _ _ => ∅) (fun _ => 1) r t :=
    RelayMotion.one_output (by simp) (by simp)
  exact ⟨kept, RelayInputs.input_mass _ R P _ mem hp.1.le high,
    (receipt F allowed _ empty).1, fun S meas only =>
      (receipt F allowed S (RelayMotion.one_output meas only)).2⟩

end
end APulso.RelayApplication
