import APulso.LineCrowd
import APulso.LineSignal

/-! From an output discrepancy on one actual motion to many
aligned pairs on each of many lines in one band, at one date. -/

namespace APulso.LineDemand
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Filter Finset LineOutput LineMatch LineScale
open scoped Topology Classical
noncomputable section

variable {u g : ℝ → State} {s T δ C : ℝ} {k : Lattice} {F : Finset Lattice}

/-- The same functional and the same finite selection work against
every permitted deletion. -/
structure Supply (x : Coeffs) (k : Lattice) (f : Test) (c δ C : ℝ)
    (Q F : Finset Lattice) : Prop where
  unit : ‖f‖ ≤ 1
  inputs : ∀ p ∈ F, p ∉ Q ∧ k-p ∉ Q ∧ Aligned x k f c p
  total : δ/2 * length k < ∑ p ∈ F, f (term x k p)
  remains : ∀ A : Finset Lattice, Thin C A →
    δ/4 * length k < ∑ p ∈ F \ A, f (term x k p)

theorem Supply.many {x : Coeffs} {f : Test} {c : ℝ} {Q : Finset Lattice}
    (w : Supply x k f c δ C Q F) (hd : 0 < δ) (hk : k ≠ 0)
    {L m : ℝ} (hm : 0 ≤ m) (le : 5*L + LineCover.cost k m ≤ C) :
    ∃ n, LineCrowd.Many k L m F n := by
  apply LineCrowd.find hk hm
  intro thin
  have t : Thin C F := fun n =>
    (thin n).trans (mul_le_mul_of_nonneg_right le (by positivity))
  have bad := w.remains F t
  simp only [Finset.sdiff_self, sum_empty] at bad
  exact (not_lt.mpr (mul_nonneg (by positivity) (norm_nonneg _))) bad

/-- Use the direction of the discrepancy itself. -/
def direction (z : CVec) : Test := ‖z‖⁻¹ • innerSL ℝ z

theorem unit (z : CVec) : ‖direction z‖ ≤ 1 := by
  rw [direction,norm_smul,innerSL_apply_norm,norm_inv,norm_norm]
  by_cases h : ‖z‖ = 0
  · simp [h]
  exact (inv_mul_cancel₀ h).le

theorem read (z : CVec) : direction z z = ‖z‖ := by
  rw [direction,smul_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq,
    smul_eq_mul,sq]
  by_cases h : ‖z‖ = 0
  · simp [h]
  exact inv_mul_cancel_left₀ h _

/-- The threshold for lateness is uniform in the output. For a
fixed k one can therefore ask for any prescribed numbers L and m
in Supply.many by setting C = 5L + 343 m radius(k). -/
theorem discrepancy (h : Run u g s T) (hd : 0 < δ) (hc : 0 ≤ C) (Q : Finset Lattice) :
    ∀ᶠ t in 𝓝[<] T, ∀ k : Lattice,
      δ * length k < ‖bilinear (u t).val (u t).val k -
        bilinear (trace u T) (trace u T) k‖ →
      ∃ F : Finset Lattice,
        Supply (u t).val k (direction (bilinear (u t).val (u t).val k -
          bilinear (trace u T) (trace u T) k))
          (δ / (8*(RelayLate.reserve (u s) g s T + 1))) δ C Q F := by
  obtain ⟨N,cut⟩ := small h hc (show 0 < δ/4 by positivity)
  filter_upwards [extract h hd (Q ∪ cube (2^N)), Ico_mem_nhdsLT h.lt] with t get ht k big
  let z := bilinear (u t).val (u t).val k - bilinear (trace u T) (trace u T) k
  let f := direction z
  have hf := unit z
  obtain ⟨F,inF,total⟩ := get k f hf (big.trans_eq (read z).symm)
  refine ⟨F,hf,fun p hp => ?_,total,?_⟩
  · obtain ⟨a,b,c⟩ := inF p hp
    exact ⟨fun e => a (mem_union_left _ e),fun e => b (mem_union_left _ e),c⟩
  intro A thin
  have hi : ∀ p ∈ F ∩ A, (2:ℝ)^N ≤ length p := by
    intro p hp
    by_contra! lo
    apply (inF p (mem_inter.mp hp).1).1
    apply mem_union_right
    rw [mem_cube]
    exact_mod_cast (radius_le p).trans lo.le
  have lost : (∑ p ∈ F ∩ A, f (term (u t).val k p)) ≤ δ/4 * length k :=
    (sum_le_sum (fun _ _ => (le_abs_self _).trans (test_bound hf _))).trans
      (cut t ht k _ (thin.mono inter_subset_right) hi)
  rw [← sum_inter_add_sum_sdiff F A] at total
  linarith only [total,lost]

end
end APulso.LineDemand
