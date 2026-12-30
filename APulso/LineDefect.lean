import APulso.LineOutput
import APulso.TerminalMass

/-! Compare every ordered contribution at one fixed output with
its value on the limiting Fourier array. The projection lets each
input pay with its parallel and perpendicular parts separately. -/

namespace APulso.LineDefect
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Filter
open LineOutput (term)
open scoped Topology InnerProductSpace
noncomputable section

def proj (k : Lattice) : CVec →L[ℂ] CVec :=
  LinearMap.toContinuousLinearMap {
    toFun := projection k
    map_add' := fun a b => by simp only [projection,inner_add_right,add_div,add_smul]; abel
    map_smul' := fun c a => by
      simp only [projection,inner_smul_right,smul_sub,smul_smul,mul_div_assoc,RingHom.id_apply] }

theorem parallel (k : Lattice) (z : CVec) :
    ‖z‖^2 - ‖proj k z‖^2 = ‖z - proj k z‖^2 := by
  have perp : inner ℂ (z - proj k z) (proj k z) = 0 := by
    have eq : z - proj k z = (inner ℂ (freq k) z / (length k : ℂ)^2) • freq k := by
      change z - projection k z = _
      rw [projection, sub_sub_cancel]
    rw [eq, inner_smul_left, show inner ℂ (freq k) (proj k z) = 0 from projected_transverse k z,
      mul_zero]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ perp
  rw [sub_add_cancel] at h
  rw [sub_eq_iff_eq_add, sq, sq, sq]
  exact h

/-- Charge the parallel part of the transporting input and the
perpendicular part of the transported input, both relative to k. -/
def cost (x : Coeffs) (k p : Lattice) : ℝ :=
  length k / 2 * (‖x p‖^2 - ‖proj k (x p)‖^2 + ‖proj k (x (k-p))‖^2)

variable {x y : Coeffs} {E D : ℝ}

theorem cost_sum (sx : HasSum (fun p => ‖x p‖^2) E) (k : Lattice) :
    HasSum (cost x k) (length k / 2 * E) := by
  have s : Summable (fun p => ‖proj k (x p)‖^2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun p => pow_le_pow_left₀ (norm_nonneg _) (LocalH3.projection_norm k (x p)) 2) sx.summable
  have both := (sx.sub s.hasSum).add ((Equiv.subLeft k).hasSum_iff.mpr s.hasSum)
  rw [sub_add_cancel] at both
  exact both.mul_left _

theorem factor (a : admissible x) (k p : Lattice) :
    ‖-Complex.I * inner ℂ (freq (k-p)) (x p)‖ ≤ length k * ‖x p - proj k (x p)‖ := by
  have sub : freq (k-p) = freq k - freq p := by
    ext i
    fin_cases i <;> simp [freq]
  have size : ‖freq k‖ = length k := by
    simp [length, EuclideanSpace.norm_eq, vector, freq, Fin.sum_univ_three, Complex.norm_intCast]
  have h := norm_inner_le_norm (𝕜 := ℂ) (freq k) (x p - projection k (x p))
  rw [inner_sub_right, projected_transverse, sub_zero, size] at h
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, sub, inner_sub_left, a.2.2, sub_zero]
  exact h

theorem term_le (a : admissible x) (k p : Lattice) :
    ‖term x k p‖ ≤ cost x k p := by
  change ‖proj k (advectTerm x x k p)‖ ≤ _
  rw [advectTerm, map_smul, norm_smul, cost, parallel]
  refine (mul_le_mul_of_nonneg_right (factor a k p) (norm_nonneg _)).trans ?_
  have sq := sq_nonneg (‖x p - proj k (x p)‖ - ‖proj k (x (k-p))‖)
  linarith only [mul_nonneg (show 0 ≤ length k from norm_nonneg _) sq]

/-- Square summability suffices at a fixed output, including for
the limiting array where the higher norms may be unavailable. -/
theorem term_sum (a : admissible x) (sx : HasSum (fun p => ‖x p‖^2) E) (k : Lattice) :
    HasSum (term x k) (bilinear x x k) := by
  have raw : Summable (advectTerm x x k) := by
    refine Summable.of_norm_bounded ((sx.add ((Equiv.subLeft k).hasSum_iff.mpr sx)).mul_left
      (length k)).summable ?_
    intro p
    rw [advectTerm, norm_smul]
    have h : ‖x p - proj k (x p)‖ ≤ ‖x p‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [← parallel]
      exact sub_le_self _ (sq_nonneg _)
    have nn : 0 ≤ length k := norm_nonneg _
    refine (mul_le_mul_of_nonneg_right
      ((factor a k p).trans (mul_le_mul_of_nonneg_left h nn)) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ nn
    change _ ≤ ‖x p‖^2 + ‖x (k-p)‖^2
    nlinarith only [sq_nonneg (‖x p‖ - ‖x (k-p)‖), sq_nonneg ‖x p‖, sq_nonneg ‖x (k-p)‖]
  exact (proj k).hasSum raw.hasSum

/-- Include both orders whenever at least one input belongs to P. -/
def cut (k : Lattice) (P : Finset Lattice) := P ∪ P.image (k-·)

theorem capture (x : Coeffs) (k : Lattice) (P : Finset Lattice) :
    length k / 2 * (∑ p ∈ P, ‖x p‖^2) ≤ ∑ p ∈ cut k P, cost x k p := by
  have swap (p) (hp : p ∈ cut k P) : k-p ∈ cut k P := by
    rcases Finset.mem_union.mp hp with h|h
    · exact Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ h))
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
    rw [sub_sub_cancel]
    exact Finset.mem_union.mpr (.inl hq)
  have rev : (∑ p ∈ cut k P, ‖proj k (x (k-p))‖^2) =
      ∑ p ∈ cut k P, ‖proj k (x p)‖^2 :=
    Finset.sum_nbij' (k-·) (k-·) swap swap (fun _ _ => sub_sub_cancel _ _)
      (fun _ _ => sub_sub_cancel _ _) (fun _ _ => rfl)
  unfold cost
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, rev, sub_add_cancel]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => sq_nonneg _))
    (div_nonneg (norm_nonneg _) zero_le_two)

theorem rest (sx : HasSum (fun p => ‖x p‖^2) E) (P : Finset Lattice) :
    TerminalMass.tail x P = E - ∑ p ∈ P, ‖x p‖^2 := by
  rw [eq_sub_iff_add_eq, add_comm, ← sx.tsum_eq]
  exact sx.summable.sum_add_tsum_subtype_compl P

private theorem compare (a : admissible x) (sx : HasSum (fun p => ‖x p‖^2) E)
    (b : admissible y) (sy : HasSum (fun p => ‖y p‖^2) D) (k : Lattice) (P : Finset Lattice) :
    (∑' p, ‖term x k p - term y k p‖) ≤
      length k / 2 * (TerminalMass.tail x P + TerminalMass.tail y P) +
        ∑ p ∈ cut k P, ‖term x k p - term y k p‖ := by
  have diff := ((term_sum a sx k).sub (term_sum b sy k)).summable.norm
  have all := ((cost_sum sx k).add (cost_sum sy k)).sub diff.hasSum
  have nn (p) : 0 ≤ cost x k p + cost y k p - ‖term x k p - term y k p‖ :=
    sub_nonneg.mpr ((norm_sub_le _ _).trans (add_le_add (term_le a k p) (term_le b k p)))
  have seen := (all.summable.sum_le_tsum (cut k P) (fun p _ => nn p)).trans_eq all.tsum_eq
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at seen
  rw [rest sx, rest sy]
  linarith only [seen, capture x k P, capture y k P]

theorem thin (k : Lattice) (P : Finset Lattice) :
    LineScale.Thin (2 * (P.card : ℝ)) (cut k P) := by
  intro n
  have le : (LineScale.band (cut k P) n).card ≤ 2 * P.card := by
    rw [two_mul]
    exact (Finset.card_filter_le _ _).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
  exact (show ((LineScale.band (cut k P) n).card : ℝ) ≤ 2 * (P.card : ℝ) by exact_mod_cast le).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two))

variable {u g : ℝ → State} {s T ε : ℝ}

theorem trace_sum (h : Run u g s T) :
    HasSum (fun p => ‖trace u T p‖^2) (TerminalMass.mass (trace u T)) := by
  rw [h.limit_mass]
  exact TerminalMass.squares h.limit

/-- Pick a fixed head P of the trace, then include its partners k−P.
This second cut can move with k and still has at most twice as many
rows. A single late interval works simultaneously for all outputs. -/
theorem orders (h : Run u g s T) (pos : 0 < ε) :
    ∀ᶠ t in 𝓝[<] T, ∀ k : Lattice, (∑' p, ‖term (u t).val k p - term (trace u T) k p‖) ≤
      (TerminalMass.gap u g s T / 2 + ε) * length k := by
  obtain ⟨P,hP⟩ := ((trace_sum h).eventually (lt_mem_nhds
    (sub_lt_self _ (half_pos pos)))).exists
  have small : TerminalMass.tail (trace u T) P < ε/2 := by
    rw [rest (trace_sum h)]
    exact sub_lt_comm.mp hP
  have late := (h.tail_limit P).eventually
    (gt_mem_nhds (add_lt_add_right small (TerminalMass.gap u g s T)))
  have move := LineOutput.substitution h (by positivity : 0 ≤ 2 * (P.card : ℝ)) (half_pos pos)
  filter_upwards [late,move] with t ht hm k
  have tails := add_lt_add ht small
  have nn : 0 ≤ length k / 2 := div_nonneg (norm_nonneg _) zero_le_two
  have rate := mul_le_mul_of_nonneg_left tails.le nn
  refine (compare (u t).property.1 (LineSupply.energy_sum (u t)) h.admissible
    (trace_sum h) k P).trans ?_
  exact (add_le_add rate (hm k _ (thin k P))).trans_eq (by ring)

theorem uniform (h : Run u g s T) (pos : 0 < ε) :
    ∀ᶠ t in 𝓝[<] T, ∀ k : Lattice,
      ‖bilinear (u t).val (u t).val k - bilinear (trace u T) (trace u T) k‖ ≤
        (TerminalMass.gap u g s T / 2 + ε) * length k := by
  filter_upwards [orders h pos] with t ht k
  have total := (term_sum (u t).property.1 (LineSupply.energy_sum (u t)) k).sub
    (term_sum h.admissible (trace_sum h) k)
  rw [← total.tsum_eq]
  exact (norm_tsum_le_tsum_norm total.summable.norm).trans (ht k)

theorem bound (h : Run u g s T) (k : Lattice) (pos : 0 < ε) :
    ∀ᶠ t in 𝓝[<] T, ‖bilinear (u t).val (u t).val k - bilinear (trace u T) (trace u T) k‖ <
      length k * TerminalMass.gap u g s T + ε := by
  have nn : 0 ≤ length k := norm_nonneg _
  have p : 0 < ε / (length k + 1) := by positivity
  filter_upwards [uniform h p] with t ht
  refine (ht k).trans_lt ?_
  have eq := div_mul_cancel₀ ε (by positivity : length k + 1 ≠ 0)
  linarith only [eq,p,mul_nonneg nn h.gap_nonneg]

theorem tendsto (h : Run u g s T) (k : Lattice) (zero : TerminalMass.gap u g s T = 0) :
    Tendsto (fun t => bilinear (u t).val (u t).val k) (𝓝[<] T)
      (𝓝 (bilinear (trace u T) (trace u T) k)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  simpa only [dist_eq_norm, zero, mul_zero, zero_add] using bound h k pos

end
end APulso.LineDefect
