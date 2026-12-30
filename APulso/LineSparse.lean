import APulso.LineScale
import APulso.TerminalMass

/-! Any selection of at most C R² rows at each dyadic radius R
has a uniformly small high tail. The selection can change with
the date and the radius. -/

namespace APulso.LineScale
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Set Filter
open scoped Topology Classical
noncomputable section

def Majorized (d : ℕ → ℝ) (x : Coeffs) : Prop :=
  ∀ (n : ℕ) (p : Lattice), (2:ℝ)^n ≤ length p → length p < 2 * (2:ℝ)^n →
    (2:ℝ)^(2*n) * ‖x p‖^2 ≤ d n

variable {d : ℕ → ℝ} {C : ℝ} {F : Finset Lattice} {x : Coeffs}
  {s T : ℝ} {u g : ℝ → State}

theorem Envelope.trace_bound (env : Envelope u s T d) (h : Run u g s T) :
    Majorized d (trace u T) := by
  intro n p lo hi
  apply le_of_tendsto (((h.tendsto p).norm.pow 2).const_mul _)
  filter_upwards [Ico_mem_nhdsLT h.lt] with t ht using env.row t ht n p lo hi

/-- Each row can be taken from its own attained date, or even
from the weak trace. The resulting array need not be a state. -/
theorem Envelope.assemble (env : Envelope u s T d) (h : Run u g s T)
    (hx : ∀ p, x p = trace u T p ∨ ∃ t ∈ Ico s T, x p = (u t).val p) :
    Majorized d x := by
  intro n p lo hi
  rcases hx p with e|⟨t,ht,e⟩
  · rw [e]
    exact env.trace_bound h n p lo hi
  · rw [e]
    exact env.row t ht n p lo hi

theorem Thin.shell (thin : Thin C F) (nn : ∀ n, 0 ≤ d n)
    (major : Majorized d x) (n : ℕ) :
    ∑ p ∈ band F n, ‖x p‖^2 ≤ C * d n := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (2:ℝ)^(2*n))
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _p ∈ band F n, d n := Finset.sum_le_sum fun p hp =>
      major n p (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
    _ = ((band F n).card : ℝ) * d n := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (thin n) (nn n)).trans_eq (by ring)

theorem Thin.high (thin : Thin C F) (hc : 0 ≤ C) (nn : ∀ n, 0 ≤ d n)
    (sm : Summable d) (major : Majorized d x)
    {N : ℕ} (high : ∀ p ∈ F, (2:ℝ)^N ≤ length p) :
    ∑ p ∈ F, ‖x p‖^2 ≤ C * ((∑' i, d i) - ∑ i ∈ Finset.range N, d i) := by
  have large : ∀ᶠ m : ℕ in atTop, ∀ p ∈ F, length p < (2:ℝ)^m := by
    exact (eventually_all_finset F).mpr fun p _ =>
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually (eventually_gt_atTop _)
  obtain ⟨m,top,nm⟩ := (large.and (eventually_ge_atTop N)).exists
  let v (n : ℕ) := ∑ p ∈ band F n, ‖x p‖^2
  have low (p) (hp : p ∈ F) := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans (high p hp)
  have empty : ∑ i ∈ Finset.range N, v i = 0 := by
    change (∑ i ∈ Finset.range N, ∑ p ∈ SquarePartition.band length F ((2:ℝ)^i), ‖x p‖^2) = _
    rw [← SquarePartition.below length (fun p => ‖x p‖^2) F N low]
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hF,lt⟩ := Finset.mem_filter.mp hp
    exact (lt.not_ge (high p hF)).elim
  have sub : Finset.range N ⊆ Finset.range m := Finset.range_mono nm
  have cut : (∑ p ∈ F, ‖x p‖^2) = ∑ i ∈ Finset.range m \ Finset.range N, v i := by
    rw [Finset.sum_sdiff_eq_sub sub,empty,sub_zero]
    exact SquarePartition.partition length _ F low top
  rw [cut]
  apply (Finset.sum_le_sum (fun i _ => thin.shell nn major i)).trans
  rw [← Finset.mul_sum,Finset.sum_sdiff_eq_sub sub]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (sm.sum_le_tsum _ fun i _ => nn i) le_rfl) hc

theorem Envelope.sparse (env : Envelope u s T d) (hc : 0 ≤ C)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ N : ℕ, ∀ x, Majorized d x → ∀ F, Thin C F →
      (∀ p ∈ F, (2:ℝ)^N ≤ length p) → (∑ p ∈ F, ‖x p‖^2) < ε := by
  have dec := (env.summable.hasSum.tendsto_sum_nat.const_sub (∑' i, d i)).const_mul C
  rw [sub_self,mul_zero] at dec
  obtain ⟨N,small⟩ := (dec.eventually (gt_mem_nhds pos)).exists
  exact ⟨N,fun _ major _ thin high => (thin.high hc env.nonneg env.summable major high).trans_lt small⟩

end
end APulso.LineScale
