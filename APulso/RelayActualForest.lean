import APulso.RelayStarts
import APulso.RelayEarlier
import APulso.RelayPersistence

/-! One finite family of histories before choosing a forbidden list.
A whole earlier history, including its dates and ranks, survives on
one smaller interval of receiving dates. -/

namespace APulso.RelayActualForest
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime MeasureTheory Set Filter
open scoped Classical
noncomputable section

open scoped Topology
open RelayNames RelayForest RelayMarks RelayChoice RelayInterval
open RelayOrders (Order)

variable {u : ℝ → State} {f : ℝ → Coeffs} {s b t θ η M A L α D ε δ : ℝ}
  {d N : ℕ} {G : Finset Order} {I : Set ℝ}

theorem history {x : Node} {i : ℕ} {S : Finset Lattice}
    (arc : Arc u f s b) (hm : 0 ≤ M)
    (h : RelayChoice.History key (Split u s b θ η M t) d x i S) :
    ∀ᶠ J in (𝓝 t).smallSets, RelayChoice.History key (Fixed u s b θ η M J) d x i S := by
  induction h with
  | stop => exact Eventually.of_forall fun _ => .stop _
  | relay step follow _ ih =>
    filter_upwards [RelayPersistence.fixed arc hm step, ih] with J hj still
    exact .relay hj follow still
  | both step _ _ ih ik =>
    filter_upwards [RelayPersistence.fixed arc hm step, ih, ik] with J hj p q
    exact .both hj p q

theorem histories {xs : List Node} {S : Finset Lattice}
    (arc : Arc u f s b) (hm : 0 ≤ M)
    (h : Histories key (Split u s b θ η M t) d xs S) :
    ∀ᶠ J in (𝓝 t).smallSets, Histories key (Fixed u s b θ η M J) d xs S := by
  induction h with
  | nil => exact Eventually.of_forall fun _ => .nil
  | cons first full _ fresh ih =>
    filter_upwards [history arc hm first, ih] with J hf hs
    exact .cons hf full hs fresh

/-- A list may supply either sign of each forbidden name. -/
theorem names {F : Set Lattice} (ok : RelayLoss.Budget F A) :
    ∀ S : Finset Lattice, ↑S ⊆ name '' F → (∑ k ∈ S, RelayLoss.weight k) ≤ A := by
  intro S sub
  have pre (k) (hk : k ∈ S) : ∃ j ∈ F, name j = k := sub hk
  choose! p mem eq using pre
  have inj : Set.InjOn p (S : Set Lattice) := fun i hi j hj same =>
    (eq i hi).symm.trans ((congrArg name same).trans (eq j hj))
  have le := ok (S.image p) (by
    intro k hk
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hk
    exact mem a ha)
  rw [Finset.sum_image inj] at le
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun k hk =>
    (congrArg RelayLoss.weight (eq k hk)).symm.trans (weight_name _))) le

/-- Each member starts at N current triples from G and contains earlier
histories for all three rows of every triple. The signed inputs and
the earlier dates at every split are shared by the whole interval. -/
def Family (u : ℝ → State) (s b θ η M : ℝ) (d N : ℕ) (A : ℝ)
    (G : Finset Order) (I : Set ℝ) : Prop :=
  ∃ menu : Finset (Forest key (Fixed u s b θ η M I) d),
    (∀ h ∈ menu, Ready G N h.starts ∧
      (∑ k ∈ h.names, RelayLoss.weight k) ≤ reserve (3*N) d) ∧
    ∀ F : Set Lattice, RelayLoss.Budget F A →
      ∃ h ∈ menu, Disjoint (name '' F) (h.names : Set Lattice)

/-- Compactness of the lists is used at one date. Only finitely
many requirements on the moving date remain after that step. -/
theorem near (arc : Arc u f s b) (hit : t ∈ Ioo s b)
    (ht : 0 < θ) (hm : 0 ≤ M) (hd : 0 < δ) (slack : η + δ < 1)
    (room : 8 * (A + reserve (3*N) d) + 108 ≤ (δ * M)^2)
    (ha : 0 ≤ A) (hl : 3 ≤ L) (hp : 0 < α)
    (works : Works (u t) (marked u s θ η M d t) G (A+3*N) L α D ε) :
    ∀ᶠ J in (𝓝 t).smallSets, Family u s b θ η M d N A G J := by
  have choices := RelayEarlier.choose u s b t ht hm hd slack room
  have start (F : Set Lattice)
      (valid : ∀ S : Finset Lattice, ↑S ⊆ F → (∑ k ∈ S, RelayLoss.weight k) ≤ A) :
      ∃ xs : List Node, Ready G N xs ∧ xs.length ≤ 3*N ∧ (xs.map key).Nodup ∧
        (∀ x ∈ xs, ∃ j, Mark u s b θ η M t d j x) ∧
        (∀ x ∈ xs, RelayLoss.weight (key x) ≤ 1) ∧
        Disjoint F ((xs.map key).toFinset : Set Lattice) := by
    obtain ⟨xs,ok,size,diff,mem,bound,free⟩ := RelayStarts.start works ha hl hp F valid
    refine ⟨xs,ok,size.le,diff,?_,bound,free⟩
    intro x hx
    have eq : date t x = t := by simp [date,(mem x hx).1]
    exact mark_of_mem (eq.symm ▸ hit) (by rw [eq]; exact (mem x hx).2)
  obtain ⟨menu,ok,covers⟩ := RelayForest.finite_family RelayLoss.weight A d (3*N)
    (Ready G N) (RelayEarlier.empty u s b θ η M t) start choices
  have keep : ∀ᶠ J in (𝓝 t).smallSets, ∀ h ∈ menu,
      Histories key (Fixed u s b θ η M J) d h.starts h.inputs :=
    (eventually_all_finset menu).mpr fun h _ => histories arc hm h.histories
  filter_upwards [keep] with J still
  let move (h : {h // h ∈ menu}) : Forest key (Fixed u s b θ η M J) d :=
    ⟨h.val.starts,h.val.inputs,h.val.different,h.val.unused,still _ h.property⟩
  refine ⟨menu.attach.image move,?_,?_⟩
  · intro h hh
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hh
    exact ⟨(ok _ i.property).1,(ok _ i.property).2.2.2.2⟩
  intro F allow
  obtain ⟨h,mem,away⟩ := covers _ (names allow)
  exact ⟨move ⟨h,mem⟩,Finset.mem_image_of_mem _ (Finset.mem_attach ..),away⟩

end
end APulso.RelayActualForest
