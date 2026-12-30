import APulso.TerminalProbe
import APulso.TerminalEnergy
import APulso.RelayBalanceX

/-! At a finite terminal date, the settled rows form a vector in
ℓ². The discrepancy between the limiting energy and the squared
norm of this vector measures precisely the failure of strong
convergence. No continuation at the terminal date is assumed. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Filter Set RelayBalanceX TerminalMass
open scoped Topology InnerProductSpace
noncomputable section

def TerminalMass.gap (u g : ℝ → State) (s T : ℝ) : ℝ :=
  closing u g s T - mass (TerminalRows.trace u T)

/-- The limiting squared distance to a fixed test vector. -/
def TerminalMass.reading (u : ℝ → State) (T : ℝ) (w : Hilbert) : ℝ :=
  limUnder (𝓝[<] T) (fun t => ‖plain (u t) - w‖ ^ 2)

/-- Reversing the order of the two limits gives zero for every path. -/
theorem TerminalMass.tails_first (u : ℝ → State) (T : ℝ) :
    Tendsto (fun t => limUnder atTop (fun F => tail (u t).val F)) (𝓝[<] T) (𝓝 0) := by
  have zero (t : ℝ) : Tendsto (fun F => tail (u t).val F) atTop (𝓝 0) := by
    have eq : (u t).val = ⇑(plain (u t)) := funext fun k => (plain_mode (u t) k).symm
    simp_rw [eq, tail_eq]
    rw [← sub_self (‖plain (u t)‖ ^ 2)]
    exact tendsto_const_nhds.sub (squares (plain (u t)))
  simp_rw [(zero _).limUnder_eq]
  exact tendsto_const_nhds

namespace TerminalRows.Run
variable {u g : ℝ → State} {s T : ℝ}

private theorem modes (h : Run u g s T) (k : Lattice) :
    Tendsto (fun t => plain (u t) k) (𝓝[<] T) (𝓝 (trace u T k)) := by
  simp_rw [plain_mode]
  exact h.tendsto k

private theorem total (h : Run u g s T) :
    Tendsto (fun t => ‖plain (u t)‖ ^ 2) (𝓝[<] T) (𝓝 (closing u g s T)) := by
  have eq (x : State) : ‖plain x‖ ^ 2 = energy x :=
    congrArg (· ^ 2) (PeriodicL2.unweight_norm x.property.1.1 (fun _ => rfl))
  simp_rw [eq]
  exact h.energy_limit

/-- The vector of settled coefficients without Sobolev weights. -/
def limit (h : Run u g s T) : Hilbert := ⟨trace u T, TerminalMass.mem h.modes h.total⟩

theorem limit_mode (h : Run u g s T) (k : Lattice) : h.limit k = trace u T k := rfl

theorem limit_mass (h : Run u g s T) : mass (trace u T) = ‖h.limit‖ ^ 2 :=
  (squares h.limit).tsum_eq

theorem gap_nonneg (h : Run u g s T) : 0 ≤ gap u g s T :=
  sub_nonneg.mpr (mass_le h.modes h.total)

theorem weak (h : Run u g s T) (w : Hilbert) :
    Tendsto (fun t => inner ℂ (plain (u t)) w) (𝓝[<] T) (𝓝 (inner ℂ h.limit w)) := by
  have bound : Tendsto (fun t => ‖plain (u t)‖) (𝓝[<] T) (𝓝 (Real.sqrt (closing u g s T))) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using h.total.sqrt
  exact weak_of_rows (x := fun t => plain (u t)) (v := h.limit) h.modes bound.isBoundedUnder_le w

/-- Every fixed vector sees the same excess in squared distance. -/
theorem distance (h : Run u g s T) (w : Hilbert) :
    Tendsto (fun t => ‖plain (u t) - w‖ ^ 2) (𝓝[<] T)
      (𝓝 (gap u g s T + ‖h.limit - w‖ ^ 2)) := by
  rw [gap, h.limit_mass]
  exact distance_of_rows h.modes h.total w

theorem strong_iff (h : Run u g s T) :
    Tendsto (fun t => plain (u t)) (𝓝[<] T) (𝓝 h.limit) ↔ gap u g s T = 0 := by
  constructor
  · intro strong
    rw [gap, h.limit_mass, sub_eq_zero]
    exact tendsto_nhds_unique h.total (strong.norm.pow 2)
  intro eq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [eq, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_zero,
    Real.sqrt_sq (norm_nonneg _)] using (h.distance h.limit).sqrt

/-- For a fixed cut, first take the left limit in time. -/
theorem tail_limit (h : Run u g s T) (F : Finset Lattice) :
    Tendsto (fun t => tail (u t).val F) (𝓝[<] T)
      (𝓝 (gap u g s T + tail (trace u T) F)) := by
  have eq (v : State) : v.val = ⇑(plain v) := funext fun k => (plain_mode v k).symm
  simp_rw [eq]
  change Tendsto _ _ (𝓝 (gap u g s T + tail h.limit F))
  rw [tail_eq, gap, h.limit_mass, sub_add_sub_cancel]
  exact outside h.modes h.total F

/-- Let the finite set grow only after taking the limit in time. -/
theorem tails (h : Run u g s T) :
    Tendsto (fun F : Finset Lattice => limUnder (𝓝[<] T) (fun t => tail (u t).val F))
      atTop (𝓝 (gap u g s T)) := by
  have eq (F : Finset Lattice) :
      limUnder (𝓝[<] T) (fun t => tail (u t).val F) =
        closing u g s T - ∑ k ∈ F, ‖h.limit k‖ ^ 2 := by
    rw [(h.tail_limit F).limUnder_eq]
    change gap u g s T + tail h.limit F = _
    rw [tail_eq, gap, h.limit_mass, sub_add_sub_cancel]
  simp_rw [eq]
  rw [gap, h.limit_mass]
  exact tendsto_const_nhds.sub (squares h.limit)

/-- With zero discrepancy, a fixed finite set catches all but ε of
the energy at every sufficiently late date. -/
theorem tight (h : Run u g s T) (zero : gap u g s T = 0) {ε : ℝ} (pos : 0 < ε) :
    ∃ F : Finset Lattice, ∀ᶠ t in 𝓝[<] T, tail (u t).val F < ε := by
  have lt : gap u g s T < ε := zero ▸ pos
  obtain ⟨F,hF⟩ := (h.tails.eventually (gt_mem_nhds lt)).exists
  rw [(h.tail_limit F).limUnder_eq] at hF
  exact ⟨F, (h.tail_limit F).eventually (gt_mem_nhds hF)⟩

/-- It suffices to catch all but ε of the energy at dates arbitrarily
close to T. The finite set may depend on ε. -/
theorem strong_iff_tight (h : Run u g s T) :
    Tendsto (fun t => plain (u t)) (𝓝[<] T) (𝓝 h.limit) ↔
      ∀ ε : ℝ, 0 < ε → ∃ F : Finset Lattice, ∃ᶠ t in 𝓝[<] T, tail (u t).val F < ε := by
  rw [h.strong_iff]
  constructor
  · intro zero ε pos
    obtain ⟨F,hF⟩ := h.tight zero pos
    exact ⟨F,hF.frequently⟩
  intro small
  by_contra ne
  have pos := lt_of_le_of_ne h.gap_nonneg (Ne.symm ne)
  obtain ⟨F,hF⟩ := small _ (half_pos pos)
  have lt := (half_lt_self pos).trans_le
    (le_add_of_nonneg_right (show 0 ≤ tail (trace u T) F from tsum_nonneg fun _ => sq_nonneg _))
  obtain ⟨_,lo,hi⟩ := (hF.and_eventually ((h.tail_limit F).eventually (lt_mem_nhds lt))).exists
  exact lo.not_ge hi.le

/-- A joined arc has zero discrepancy. No converse is asserted. -/
theorem gap_zero (h : Run u g s T) {v : ℝ → State} (agree : EqOn v u (Ico s T))
    (arc : Arc v (fun r => (g r).val) s T) : gap u g s T = 0 := by
  have eq : h.limit = plain (v T) := by
    apply lp.ext
    funext k
    rw [h.limit_mode, plain_mode, h.trace_eq agree arc]
  rw [← h.strong_iff, eq]
  have cont := (lowerOperator 3).continuous.comp_continuousOn arc.regular
  have incl : 𝓝[<] T ≤ 𝓝[Icc s T] T := nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT h.lt)
  refine ((cont T (right_mem_Icc.mpr h.lt.le)).tendsto.mono_left incl).congr' ?_
  filter_upwards [Ico_mem_nhdsLT h.lt] with t ht using congrArg plain (agree ht)

variable {v f : ℝ → State} {r U : ℝ}

/-- The discrepancy depends only on the motion just before T. -/
theorem gap_congr (h : Run u g s T) (j : Run v f r T) (agree : v =ᶠ[𝓝[<] T] u) :
    gap v f r T = gap u g s T := by
  have eq := tendsto_nhds_unique j.energy_limit (h.energy_limit.congr'
    (agree.symm.mono (fun _ e => congrArg APulso.energy e)))
  rw [gap, gap, h.trace_congr agree, eq]

theorem reading_eq (h : Run u g s T) (w : Hilbert) :
    reading u T w = gap u g s T + ‖h.limit - w‖ ^ 2 := (h.distance w).limUnder_eq

theorem reading_zero (h : Run u g s T) : reading u T 0 = closing u g s T := by
  rw [h.reading_eq, sub_zero, gap, h.limit_mass, sub_add_cancel]

/-- For a given pair of runs, testing at their two limiting vectors
suffices to identify both the rows and the total limiting energy. -/
theorem two_tests (h : Run u g s T) (j : Run v f r U)
    (x : reading u T h.limit = reading v U h.limit)
    (y : reading u T j.limit = reading v U j.limit) :
    trace u T = trace v U ∧ closing u g s T = closing v f r U := by
  rw [h.reading_eq, j.reading_eq, sub_self, norm_zero, norm_sub_rev] at x
  rw [h.reading_eq, j.reading_eq, sub_self, norm_zero] at y
  have eq : h.limit = j.limit := sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (by linarith only [x,y])))
  have rows : trace u T = trace v U := congrArg (fun z : Hilbert => ⇑z) eq
  rw [eq,sub_self,norm_zero,gap,gap,rows] at y
  exact ⟨rows, by linarith only [y]⟩

theorem probes_iff (h : Run u g s T) (j : Run v f r U) :
    (∀ w : Hilbert, reading u T w = reading v U w) ↔
      trace u T = trace v U ∧ closing u g s T = closing v f r U := by
  refine ⟨fun same => h.two_tests j (same _) (same _), ?_⟩
  rintro ⟨rows,total⟩ w
  have eq : h.limit = j.limit := lp.ext rows
  rw [h.reading_eq, j.reading_eq, eq, gap, gap, rows, total]

end TerminalRows.Run
end
end APulso
