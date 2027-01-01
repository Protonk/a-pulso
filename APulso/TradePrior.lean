import APulso.CompanyTrade
import APulso.HistoryRelative

/-! An earlier receipt into an outsider can be paid entirely from
outside the company. Deduct the finite list directly from signed work
before taking its positive part. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set Filter
open scoped InnerProductSpace
noncomputable section

variable {u g : ℝ → State} {s T b₀ x y t A l ε : ℝ} {B : Lattice → ℝ}
  {F : Finset Lattice} {p : Lattice} {k : ℕ}

/-- For p outside F, add back its signed deliveries to F. The remainder
is its net nonlinear receipt from rows outside F. -/
def outsideIn (v : State) (F : Finset Lattice) (p : Lattice) :=
  max (LineWork.work v p + exteriorWork v F 1 p) 0

theorem outsideIn_nn (v : State) (F : Finset Lattice) (p : Lattice) :
    0 ≤ outsideIn v F p := le_max_right ..

theorem outsideIn_cont (run : Run u g s T) (sx : s ≤ x) (xy : x ≤ y) (yt : y < T)
    (F : Finset Lattice) (p : Lattice) :
    ContinuousOn (fun q => outsideIn (u q) F p) (Icc x y) := by
  have arc := (run.arc y ⟨sx.trans xy,yt⟩).restrict sx le_rfl
  have work : ContinuousOn (fun q => LineWork.work (u q) p) (Icc x y) :=
    ((OutputMass.row_cont arc.regular p).inner (𝕜 := ℝ)
      (PairDuhamel.nonlinear_cont arc p)).const_mul 2
  exact (work.add (exteriorWork_cont run sx xy yt F 1 p)).sup continuousOn_const

/-- A list of size at most k/l² fits the deduction already made in
the signed earlier rate. All the other edges retain their signs. -/
theorem earlierSigned_le_outsideIn (hv : Allowance B) (ha : 1 ≤ A) (hl : 0 < l)
    (off : p ∉ F) (size : l^2 * (F.card : ℝ) ≤ k) (u g : ℝ → State) (q : ℝ) :
    earlierSigned u g B A l k p q ≤ outsideIn (u q) F p := by
  let v := u q
  have raw : -exteriorWork v F 1 p ≤ ∑ i ∈ F, |edge v i p| := by
    rw [exteriorWork, if_neg off, one_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => (reverse v i p).symm.le.trans (le_abs_self _)
  have sc : Real.sqrt (F.card * Brocot.inputSquares v p) * l ≤
      Real.sqrt (k * Brocot.inputSquares v p) := by
    rw [mul_comm, ← Real.sqrt_sq hl.le, ← Real.sqrt_mul (sq_nonneg _), ← mul_assoc]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right size (Brocot.inputSquares_nn v p))
  have cost : -exteriorWork v F 1 p ≤ inputCost B A k v p / l := by
    refine (le_div_iff₀ hl).mpr ((mul_le_mul_of_nonneg_right
      (raw.trans (edge_list_cost (le_refl F.card) v p)) hl.le).trans ?_)
    rw [mul_assoc, inputCost]
    have an := zero_le_one.trans ha
    have pn : 0 ≤ length p := norm_nonneg _
    have mc := mixCost_nn hv v p
    exact (mul_le_mul_of_nonneg_left sc (by positivity)).trans (le_add_of_nonneg_left
      (by positivity))
  refine (min_le_right ..).trans (le_max_of_le_left ?_)
  rw [sub_eq_add_neg]
  exact add_le_add le_rfl (neg_le.mp cost)

theorem EarlierOrder.outsideIn_scaled (order : EarlierOrder u g s b₀ t B A l ε k p)
    (run : Run u g s T) (hb : b₀ ∈ Ico s T) (tt : t < T) (hv : Allowance B)
    (ha : 1 ≤ A) (hl : l ∈ Ioo (0:ℝ) 1) (_he : ε ∈ Ioo (0:ℝ) 1)
    (off : p ∉ F) (size : l^2 * (F.card : ℝ) ≤ k) :
    (1-ε)*‖(u t).val p‖^2 ≤ ∫ q in b₀..t, outsideIn (u q) F p := by
  obtain ⟨τ,hτ,_,paid,_⟩ := order
  have bt := hτ.1.trans hτ.2.le
  have cont := outsideIn_cont run hb.1 bt tt F p
  have sub := cont.mono (Icc_subset_Icc_left hτ.1)
  refine paid.2.le.trans ((intervalIntegral.integral_mono_on hτ.2.le
    (earlierSigned_integrable run hv (hb.1.trans hτ.1) hτ.2.le tt A l k p)
    (sub.intervalIntegrable_of_Icc hτ.2.le)
    (fun q _ => earlierSigned_le_outsideIn hv ha hl.1 off size u g q)).trans ?_)
  exact intervalIntegral.integral_mono_interval hτ.1 hτ.2.le le_rfl
    (Eventually.of_forall fun _ => outsideIn_nn ..) (cont.intervalIntegrable_of_Icc bt)

theorem EarlierOrder.outsideIn (order : EarlierOrder u g s b₀ t B A l ε k p)
    (run : Run u g s T) (hb : b₀ ∈ Ico s T) (tt : t < T) (hv : Allowance B)
    (ha : 1 ≤ A) (hl : l ∈ Ioo (0:ℝ) 1) (he : ε ∈ Ioo (0:ℝ) 1)
    (off : p ∉ F) (size : F.card ≤ k) :
    (1-ε)*‖(u t).val p‖^2 ≤ ∫ q in b₀..t, outsideIn (u q) F p :=
  order.outsideIn_scaled run hb tt hv ha hl he off
    ((mul_le_of_le_one_left (by positivity) (pow_le_one₀ hl.1.le hl.2.le)).trans
      (Nat.cast_le.mpr size))

end
end APulso.CutFlow
