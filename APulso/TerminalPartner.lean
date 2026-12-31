import APulso.TerminalLaplacian
import APulso.TerminalMass
import APulso.TerminalList

/-! Compare the negative Laplacian of the running velocity with that
of a fixed attained state. The fourth derivative can be placed on the
fixed state. This works up to a left trace without a join. -/

namespace APulso.TerminalPartner
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Set Filter RelayBalanceX TerminalLaplacian
open TerminalRows TerminalJoin TerminalDigit TerminalDates TerminalList TerminalHead
open scoped Topology InnerProductSpace
noncomputable section

scoped instance realHilbert : InnerProductSpace ℝ Hilbert :=
  InnerProductSpace.rclikeToReal ℂ Hilbert

def fourth (a : State) : Hilbert :=
  pack 4 a.val (lower_order a.property.1.1 (by decide) a.property.2)

theorem shift (a : State) (y z : Hilbert) (hz : ∀ k, z k = length k ^ 2 • y k) :
    inner ℝ (lap a) y = inner ℝ (plain a) z := by
  suffices inner ℂ (lap a) y = inner ℂ (plain a) z from congrArg Complex.re this
  change (∑' k, inner ℂ (lap a k) (y k)) = ∑' k, inner ℂ (plain a k) (z k)
  apply tsum_congr
  intro k
  rw [mode,plain_mode,hz,← Complex.coe_smul,← Complex.coe_smul,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal]

theorem transfer (a b : State) :
    inner ℝ (lap a) (lap b) = inner ℝ (plain a) (fourth b) := by
  apply shift
  intro k
  rw [mode,smul_smul,← pow_add]
  rfl

variable {u g : ℝ → State} {s T : ℝ}

/-- Pairing the negative Laplacian with a fixed H² test has a left
limit at T. The trace supplies this limit even without a join. -/
theorem tendsto_lap_pairing_h2 (h : Run u g s T) {y : Hilbert} (reg : regular 2 y) :
    Tendsto (fun t => inner ℝ (lap (u t)) y) (𝓝[<] T)
      (𝓝 (inner ℝ h.limit (pack 2 y reg))) := by
  simp_rw [fun r => shift (u r) y (pack 2 y reg) (fun _ => rfl)]
  exact (Complex.continuous_re.tendsto _).comp (h.weak _)

@[deprecated (since := "2026-12-31")] alias smooth := tendsto_lap_pairing_h2

theorem fixed (h : Run u g s T) (b : State) :
    Tendsto (fun t => inner ℝ (lap (u t)) (lap b)) (𝓝[<] T)
      (𝓝 (inner ℝ h.limit (fourth b))) := by
  simp_rw [transfer]
  exact (Complex.continuous_re.tendsto _).comp (h.weak (fourth b))

theorem settles (h : Run u g s T) : Settles (fun t => lap (u t)) s T := by
  intro t _
  simp_rw [unit,real_inner_smul_right]
  exact ⟨_,(fixed h (u t)).const_mul _⟩

theorem large (h : Run u g s T) (miss : ¬ Joins u g s T) :
    Large (fun t => lap (u t)) T := by
  intro r hr B
  let v := max s r
  have hv : v ∈ Ico s T := ⟨le_max_left ..,max_lt h.lt hr⟩
  have cont := ((lowerOperator 1).continuous.comp_continuousOn (h.arc v hv).regular).norm
  obtain ⟨K,bound⟩ := isCompact_Icc.bddAbove_image cont
  by_contra! late
  apply miss
  refine (criterion h).mpr ⟨max K B,fun t ht => ?_⟩
  rcases le_or_gt t v with tv|vt
  · exact le_max_of_le_left (bound (mem_image_of_mem _ (show t ∈ Icc s v from ⟨ht.1,tv⟩)))
  · exact le_max_of_le_right (late t ⟨(le_max_right s r).trans_lt vt,ht.2⟩)

/-- An admissible cost using the prefix energy budget. The fourth
derivative appears only on the state at the fixed earlier date. -/
def allowance (u g : ℝ → State) (s T r : ℝ) : ℝ :=
  ‖lap (u r)‖⁻¹ * (Real.sqrt (RelayLate.reserve (u s) g s T) * ‖fourth (u r)‖)

theorem costs (h : Run u g s T) :
    Costs (fun t => lap (u t)) s T (allowance u g s T) := by
  intro r _ t ht
  have bound : ‖plain (u t)‖ ≤ Real.sqrt (RelayLate.reserve (u s) g s T) := by
    apply Real.le_sqrt_of_sq_le
    have eq : ‖plain (u t)‖ ^ 2 = energy (u t) :=
      congrArg (· ^ 2) (PeriodicL2.unweight_norm (u t).property.1.1 (fun _ => rfl))
    exact eq.trans_le (h.energy_le ht)
  rw [unit,real_inner_smul_right,transfer,abs_mul,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_right bound (norm_nonneg _))) (by positivity)

/-- One list of dates, before any choice of orders or multipliers. -/
theorem list (h : Run u g s T) (miss : ¬ Joins u g s T) :
    ∃ a b K, Dates (fun r => lap (u r)) s T a b K :=
  TerminalDates.select h.lt (costs h) (large h miss)

theorem at_state (h : Run u g s T) {v : State} (eq : trace u T = v.val)
    (b : State) :
    Tendsto (fun r => inner ℝ (lap (u r)) (unit (lap b))) (𝓝[<] T)
      (𝓝 (inner ℝ (lap v) (unit (lap b)))) := by
  have same : h.limit = plain v := by
    apply lp.ext
    funext k
    rw [h.limit_mode,plain_mode,eq]
  have ht := fixed h b
  rw [same,← transfer] at ht
  simp_rw [unit,real_inner_smul_right]
  exact ht.const_mul _

/-- Evaluating the single completed sum at an exact candidate state
gives zero if each letter has limiting comparison zero. -/
theorem candidate (h : Run u g s T) {v : State} (eq : trace u T = v.val)
    {t p c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1)
    (zero : ∀ n, Vanishes (fun r => lap (u r)) T (letters (fun r => lap (u r)) t p c n)) :
    inner ℝ (lap v) (value (letters (fun r => lap (u r)) t p c)) = 0 := by
  let z := letters (fun r => lap (u r)) t p c
  have bound (n : ℕ) : ‖z n‖ ≤ 1 := mix_le _ _ (hc n)
  have each (n : ℕ) : inner ℝ (lap v) (z n) = 0 := by
    apply tendsto_nhds_unique _ (zero n)
    simp only [z,letters,mix,real_inner_smul_right,inner_sub_right]
    exact ((at_state h eq (u (t n))).sub ((at_state h eq (u (p n))).const_mul _)).const_mul _
  have heads (n : ℕ) : inner ℝ (lap v) (head z n) = 0 := by
    simp [head,inner_sum,real_inner_smul_right,each]
  have lim := (tendsto_const_nhds (x := lap v)).inner (𝕜 := ℝ) (tends bound)
  exact tendsto_nhds_unique lim (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (heads n).symm))

end
end APulso.TerminalPartner
