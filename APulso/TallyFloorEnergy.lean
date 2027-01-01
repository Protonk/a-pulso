import APulso.TallyClockEnergy
import APulso.TallyEnvelope

/-! Use the score bound with a minimum duration on each attained
prefix. The same constant works for all minimum durations. -/

namespace APulso.CutFlow
open Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set Real
noncomputable section

/-- Energy above R is controlled while its diffusion time is at least
d. Dissipation is controlled on intervals at least that long. -/
structure FloorEnergy (u : ℝ → State) (r T d L C : ℝ) : Prop where
  one : 1 ≤ C
  scale : 1 ≤ L
  tail : ∀ z ∈ Ico r T, ∀ R : ℝ, 1 ≤ R → d*R^2 ≤ 1 → ∀ F : Finset Lattice,
    (∀ p ∈ F, R ≤ length p) → R * (∑ p ∈ F, ‖(u z).val p‖^2) ≤ C*L
  diss : ∀ x y, r ≤ x → x < y → y < T → d ≤ y-x →
    (∫ q in x..y, Brocot.slopeSize (u q)) ≤ C*L*√(y-x)

variable {u g : ℝ → State} {s r T : ℝ}

/-- Move a fixed factor from the clock to the constant in both estimates. -/
theorem FloorEnergy.reweight {d L B C : ℝ} (h : FloorEnergy u r T d (C*L) B)
    (co : 1 ≤ C) (lo : 1 ≤ L) : FloorEnergy u r T d L (B*C) := by
  refine ⟨one_le_mul_of_one_le_of_one_le h.one co,lo,?_,?_⟩
  · intro z hz R ro fits F high
    rw [mul_assoc]
    exact h.tail z hz R ro fits F high
  intro x y rx xy yt long
  rw [mul_assoc B]
  exact h.diss x y rx xy yt long

/-- Enlarging the cutoff by K costs at most the same factor in the
tail bound. Use one as the smallest cutoff when d ≤ 1. -/
theorem FloorEnergy.tail_scaled {d L C K : ℝ} (h : FloorEnergy u r T d L C)
    (small : d ≤ 1) (ko : 1 ≤ K) (z : ℝ) (hz : z ∈ Ico r T)
    (R : ℝ) (ro : 1 ≤ R) (fits : d*R^2 ≤ K^2) (F : Finset Lattice)
    (high : ∀ p ∈ F, R ≤ length p) :
    R * (∑ p ∈ F, ‖(u z).val p‖^2) ≤ K*C*L := by
  have kp := zero_lt_one.trans_le ko
  let q := max 1 (R/K)
  have qr : q ≤ R := max_le ro (div_le_self (zero_le_one.trans ro) ko)
  have rq : R ≤ K*q := (div_le_iff₀' kp).mp (le_max_right ..)
  have size : d*q^2 ≤ 1 := by
    unfold q
    rcases le_total 1 (R/K) with left|right
    · rw [max_eq_right left,div_pow,← mul_div_assoc]
      exact (div_le_one (sq_pos_of_pos kp)).mpr fits
    simpa [max_eq_left right] using small
  have paid := h.tail z hz q (le_max_left ..) size F (fun p hp => qr.trans (high p hp))
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_right rq (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left paid kp.le

/-- Each estimate closes its prefix at the date it uses, strictly
before T. The initial date itself is allowed in the tail estimate. -/
theorem floor_energy (run : Run u g s T) (hr : r ∈ Ico s T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ d L : ℝ, 1 ≤ L → ClockFloor u r T d L → FloorEnergy u r T d L C := by
  obtain ⟨C,one,cap⟩ := prefix_floor_energy run hr
  refine ⟨C,one,?_⟩
  intro d L lo clock
  have closed (b) (hb : b ∈ Ico r T) := cap b hb d L lo
    (fun x y rx xy yb => clock x y rx xy (yb.trans_lt hb.2))
  exact ⟨one,lo,fun z hz => (closed z hz).1 z ⟨hz.1,le_rfl⟩,
    fun x y rx xy yt => (closed y ⟨rx.trans xy.le,yt⟩).2 x y rx xy le_rfl⟩

end
end APulso.CutFlow
