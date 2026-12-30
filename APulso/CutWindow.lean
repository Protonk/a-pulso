import APulso.CutReach
import APulso.CutTransfer

/-! Restrict both ends of a transfer to finite sets. For a large
enough destination set, each omitted contribution is bounded by a
summable charge at its destination. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Finset Brocot Filter
open scoped Topology Classical
noncomputable section

def between (v : State) (F G : Finset Lattice) :=
  ∑ q ∈ G, ∑ p ∈ F, edge v p q

def price (v : State) (q : Lattice) :=
  profile 1 v.val q ^ 2 + inputSquares v q

theorem price_nn (v : State) (q : Lattice) : 0 ≤ price v q :=
  add_nonneg (sq_nonneg _) (inputSquares_nn _ _)

theorem total (v : State) :
    HasSum (price v) ((1 + energy v)*slopeSize v) := by
  rw [add_mul,one_mul]
  exact (squares v 1 (by decide)).add (inputSquares_sum v)

variable {b : ℝ} {F G : Finset Lattice}

theorem pay (v : State) (q : Lattice) (hb : 0 ≤ b)
    (size : Real.sqrt F.card ≤ b * length q) :
    (∑ p ∈ F, |edge v p q|) ≤ b * price v q := by
  apply (at_target v q F size).trans
  rw [mul_comm 2,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hb
  unfold price
  linarith only [sq_nonneg (profile 1 v.val q - Real.sqrt (inputSquares v q)),
    Real.sq_sqrt (inputSquares_nn v q)]

/-- Put all endpoints in G that could exceed the count b²|q|². -/
def Covers (b : ℝ) (F G : Finset Lattice) : Prop :=
  F ⊆ G ∧ ∀ q ∉ G, Real.sqrt F.card ≤ b * length q

theorem cancel (v : State) (sub : F ⊆ G) :
    between v F G = between v F (G \ F) := by
  rw [between,between,sum_sdiff_eq_sub sub,internal,sub_zero]

theorem arrive (v : State) (F : Finset Lattice) :
    Tendsto (between v F) atTop (𝓝 (out v F)) := by
  rw [out,← sum_neg_distrib]
  exact hasSum_sum (s := F) fun p _ => sent v p

theorem miss (v : State) (hb : 0 ≤ b) (c : Covers b F G) :
    |out v F - between v F G| ≤
      b * ((1 + energy v)*slopeSize v - ∑ q ∈ F, price v q) := by
  apply le_of_tendsto (((arrive v F).sub_const (between v F G)).abs)
  filter_upwards [eventually_ge_atTop G] with I hi
  change |between v F I - between v F G| ≤ _
  rw [between,between,← sum_sdiff_eq_sub (show G ⊆ I from hi)]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (fun q hq => (abs_sum_le_sum_abs ..).trans
    (pay v q hb (c.2 q (mem_sdiff.mp hq).2)))).trans ?_
  rw [← mul_sum, sum_sdiff_eq_sub (show G ⊆ I from hi)]
  apply mul_le_mul_of_nonneg_left _ hb
  exact sub_le_sub (((total v).summable.sum_le_tsum I
    (fun q _ => price_nn v q)).trans_eq (total v).tsum_eq)
    (sum_le_sum_of_subset_of_nonneg c.1 (fun q _ _ => price_nn v q))

def advance (a : ℝ) (F : Finset Lattice) :=
  F ∪ (cube ⌈a * Real.sqrt F.card⌉₊).filter fun q => length q < a * Real.sqrt F.card

theorem covers {a : ℝ} (ha : 0 < a) (F : Finset Lattice) :
    Covers a⁻¹ F (advance a F) := by
  refine ⟨subset_union_left, fun q h => ?_⟩
  rw [le_inv_mul_iff₀ ha]
  by_contra! lo
  apply h
  refine mem_union_right _ (mem_filter.mpr ⟨?_,lo⟩)
  rw [mem_cube]
  exact_mod_cast (radius_le q).trans (lo.le.trans (Nat.le_ceil _))

end
end APulso.CutFlow
