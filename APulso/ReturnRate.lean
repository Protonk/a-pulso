import APulso.ClosedDrive
import APulso.CoastReplay
import APulso.ReplayAction
import APulso.RowAction
import APulso.VerticalScale

/-! An unforced return to the driven rows. The initial field, the kick and
the subsequent force all omit the row that produces the new signal. -/

namespace APulso.Nine
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability DrivenRows Set Filter
open scoped Topology
noncomputable section

variable {a : ℝ → ℝ} {v : ℝ → State} {ε : ℝ}

/-- Release is already inside a coast. Neither the forcing nor the direct
heat response is present during the last eighth of a unit of time. -/
theorem ClosedDrive.coasting (ha : ClosedDrive a)
    (hv : Transverse a (deriv a + a) (1/2) 1 ε v) {t : ℝ} (ht : t ∈ Ioc (7/8:ℝ) 1) :
    1 - t ∈ (flowPrefix (v t)).attained ∧ PeriodicIVP.flow.value (v t) (1 - t) = v 1 := by
  apply (hv.path.restrict (show 1/2 ≤ t by linarith [ht.1]) le_rfl).identify_coast ht.2
  intro x hx
  exact (rest (ha.at_rest x (ht.1.trans_le hx.1)).2).1

private theorem direct_heard (ha : ClosedDrive a)
    (hz : RowSystem (change v a ε) a ε (1/2) 1)
    (small : |ε| * (1-1/2) < 1) (live : (row (v 1) 2).re ≠ 0) (ne : ε ≠ 0) :
    ∃ t ∈ Ioo (1/2:ℝ) 1, response 2 (1/2) t (input a (1/2)) ≠ 0 := by
  by_contra! quiet
  have off (t : ℝ) (ht : t ∈ Ico (1/2:ℝ) 1) : a t = 0 := by
    rcases ht.1.eq_or_lt with h|h
    · exact (ha.before _ h.ge).1
    have mem : t ∈ Ioo (1/2:ℝ) 1 := ⟨h,ht.2⟩
    have ca := ha.smooth.continuous
    have D := response_deriv 2 (1/2)
      (show Continuous (input a (1/2)) by unfold input; fun_prop) t
    have z : (fun x => response 2 (1/2) x (input a (1/2))) =ᶠ[𝓝 t] fun _ => 0 :=
      by filter_upwards [isOpen_Ioo.mem_nhds mem] with x hx using quiet x hx
    have eq := D.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq z)
    rw [quiet t mem] at eq
    simpa [input,Real.exp_ne_zero] using eq
  have endrow : change v a ε 2 1 = 0 := by
    apply RowSystem.closed_zero (e := feed (change v a ε) ε (1/2)) (by norm_num)
      small hz.cont hz.feed_cont hz.bounded hz.init _ feed_bound
    intro i t ht
    simpa [input,off t ht] using hz.law i t ht
  rw [change,row_rest (ha.after _ le_rfl).1,sub_zero,div_eq_zero_iff,
    or_iff_left (show (ε:ℂ) ≠ 0 by exact_mod_cast ne)] at endrow
  exact live (by rw [endrow,Complex.zero_re])

private theorem center_closed (atEnd : a 1 = 0) (hz : RowSystem (change v a ε) a ε (1/2) 1)
    (small : |ε| * (1-1/2) < 1) (ne : ε ≠ 0) (center : (row (v 1) 0).re = 0) :
    row (v 1) 0 = 0 := by
  have h := congrArg Complex.im (hz.parity (by norm_num) small 0)
  simp [change,x_row,atEnd] at h
  rw [neg_div] at h
  apply Complex.ext center
  exact (div_eq_zero_iff.mp (show (row (v 1) 0).im / ε = 0 by linarith)).resolve_right ne

/-- Action of the attained transverse replay from the kick to the release. -/
def replayAction (v : ℝ → State) : ℝ := ∫ t in (1/2:ℝ)..1, wiener (v t).val ^ 2

/-- A return is observed on the fresh coast with elapsed clock zero at
release. Both the stored coefficient and the signed slope are prescribed. -/
structure Revival (a : ℝ → ℝ) (B D U : ℝ) (v : ℝ → State) : Prop where
  direct_heard : ∃ t ∈ Ioo (1/2:ℝ) 1, response 2 (1/2) t (input a (1/2)) ≠ 0
  empty : row (v (1/2)) 2 = 0
  signal : SignalReturn (1/2) 1 v
  center : row (v 1) 0 = 0
  stored : (row (v 1) 2).re = B
  positive : 0 < B
  rate : HasDerivWithinAt (fun t => test (PeriodicIVP.flow.value (v 1) t)) D (Ici 0) 0
  heard : ∀ᶠ t in 𝓝[>] (0:ℝ), test (PeriodicIVP.flow.value (v 1) t) ≠ 0
  cost : 2 * |D| ≤ (replayAction v)^2 ∧ replayAction v ≤ U

/-- The parallel experiment has zero reading on its entire coast. -/
theorem parallel_silent {w : State} {s H : ℝ} (h : w = carrier ε s H) {t : ℝ} (ht : 0 ≤ t) :
    test (PeriodicIVP.flow.value w t) = 0 := by
  rw [h,carrier,kick_coast _ ht,test_kick]

/-- The original two records agree. The edited runs both arrive and have
strictly ordered positive fresh readings. The blue coast starts moving
the signed test at rate D, having spent at most U on its replay. -/
structure ReturnExperiment (ε B D U : ℝ) (a : ℝ → ℝ) : Prop where
  drive : ClosedDrive a
  budget : 3 * ((∫ t in (0:ℝ)..1, |(deriv a + a) t|) + |ε|) < 1
  matched : record (ux a) (ux (deriv a + a)) = record (uy a) (uy (deriv a + a))
  comparison : Separation a (deriv a + a) (1/2) 1 ε (Revival a B D U)

private theorem experiment {B ρ : ℝ} (ha : ClosedDrive a) (hp : 0 < B)
    (he : |ε| ≤ 1/8) (ne : ε ≠ 0) (hρ : ρ ≤ 1/8) (pos : 0 < ρ)
    (hg : (∫ t in (0:ℝ)..1, |(deriv a + a) t|) ≤ ρ)
    (cost : (∫ t in (1/2:ℝ)..1, wiener (ux a t).val ^ 2) ≤ ρ^2)
    (fitted : ∀ v, RowSystem (change v a ε) a ε (1/2) 1 →
      test (v 1) = 0 ∧ (row (v 1) 0).re = 0 ∧ (row (v 1) 2).re = B) :
    ReturnExperiment ε B (ε * Real.exp (-(1-1/2)) / 2 * B) (16 * (max |ε| ρ)^2) a := by
  have hs : (0:ℝ) ≤ 1/2 := by norm_num
  have st : (1/2:ℝ) < 1 := by norm_num
  have small : |ε| * (1-1/2) < 1 := by linarith
  have h0 := (ha.before 0 hs).1
  have h1 := (ha.after 1 le_rfl).1
  have budget : 3 * ((∫ t in (0:ℝ)..1, |(deriv a + a) t|) + |ε|) < 1 := by linarith
  refine ⟨ha,budget,record_of_return ha.before (ha.after 1 le_rfl) ha.impulse,?_⟩
  have price := discount_of_budget ha.diff ha.cont h0 h1 ⟨hs,st.le⟩ budget
  apply rotate_of_witness ha.diff ha.cont h0 h1 hs st price
  intro v hv jump
  have base := x_arc _ _ ha.diff (1/2) 1
  have sys := change_system base hv jump ne
  have path : Transverse a (deriv a + a) (1/2) 1 ε v := ⟨hv,jump⟩
  obtain ⟨quiet,center,stored⟩ := fitted v sys
  have live := stored.trans_ne hp.ne'
  have signal := signalReturn_of_rows sys h1 ne st.le small quiet (.inr live)
  have closed := center_closed h1 sys small ne center
  have positive : 0 < observable (v 1) :=
    observable_pos_of_planar ⟨kick_plane _, kick_flat _⟩
      (by rw [kick_G]; exact Real.exp_pos _) (vertical_replay hv jump 1 ⟨st.le,le_rfl⟩)
  obtain ⟨rate,heard⟩ := row_revival path base st ne small closed quiet live positive
  have lower := (row_action path st.le).2.2
  rw [stored] at rate lower
  refine ⟨⟨direct_heard ha sys small live ne,?_,signal,closed,stored,hp,rate,heard,?_⟩,
    signal.distinct ε⟩
  · simp only [jump,row,addKick,Pi.add_apply,PiLp.add_apply,kick_flat,add_zero]
    exact (x_row _ _ _).trans (if_neg (by decide))
  · have up := base.action_after_kick hv st.le (r := max |ε| ρ)
      (pos.le.trans (le_max_right _ _)) (max_le he hρ)
      (by rw [jump, show (addKick (ux a (1/2)) (kick ε)).val - (ux a (1/2)).val =
        (kick ε).val from add_sub_cancel_left _ _, kick_size]; exact le_max_left _ _)
      (cost.trans (pow_le_pow_left₀ pos.le (le_max_right _ _) _))
    exact ⟨by unfold replayAction; linarith only [lower], up⟩

/-- Fix a small nonzero kick, of either sign. Every vertical scale up to
1/8 gives an exact prescribed second row and an exact signed derivative. -/
theorem row_return :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ ε in 𝓝[≠] (0:ℝ), ∀ ρ ∈ Ioc (0:ℝ) (1/8),
      ∃ a, ReturnExperiment ε (ρ*c*ε^2) (ε * Real.exp (-(1-1/2)) / 2 * (ρ*c*ε^2))
        (16 * (max |ε| ρ)^2) a := by
  obtain ⟨a,b,d,ha,hb,hd,basis⟩ := row_basis
  obtain ⟨δ,hδ,size⟩ := drive_size ha hb hd
  obtain ⟨c,hc,fit⟩ := basis δ hδ
  have tiny : ∀ᶠ ε in 𝓝[≠] (0:ℝ), |ε| < 1/8 :=
    (continuous_abs.continuousWithinAt (x := (0:ℝ))).tendsto.eventually_lt_const (by norm_num)
  refine ⟨c,hc,?_⟩
  filter_upwards [fit,tiny,self_mem_nhdsWithin] with ε h he ne
  have nz : ε ≠ 0 := ne
  obtain ⟨p,q,r,hp,hq,hr,read⟩ := h
  intro ρ hρ
  obtain ⟨drive,force,cost⟩ := size p q r hp hq hr ρ hρ.1
  exact ⟨_, experiment drive (mul_pos (mul_pos hρ.1 hc) (sq_pos_of_ne_zero nz))
    he.le nz hρ.2 hρ.1 force cost (read ρ hρ.1)⟩

/-- Every small positive target in row two can also be prescribed directly.
The cube of the action budget is proportional to the square of the target. -/
theorem prescribed_storage :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B in 𝓝[>] (0:ℝ),
      ∃ (ε D U : ℝ) (a : ℝ → ℝ), 0 < ε ∧ 0 < D ∧ U^3 = C * B^2 ∧
        ReturnExperiment ε B D U a := by
  obtain ⟨c,hc,fit⟩ := row_return
  let e (B : ℝ) := (B/c) ^ ((3:ℝ)⁻¹)
  have he (B : ℝ) (h : 0 < B) : 0 < e B := by unfold e; positivity
  have lim : Tendsto e (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : Continuous e := by unfold e; fun_prop (disch := norm_num)
    have h0 : e 0 = 0 := by simp [e,Real.zero_rpow]
    simpa [h0] using (h.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have kick : Tendsto e (𝓝[>] (0:ℝ)) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨lim,?_⟩
    filter_upwards [self_mem_nhdsWithin] with B hB using (he B hB).ne'
  refine ⟨16^3 / c^2, by positivity, ?_⟩
  filter_upwards [kick.eventually fit,lim.eventually_lt_const (by norm_num : (0:ℝ) < 1/8),
    self_mem_nhdsWithin] with B h small hb
  have pos := he B hb
  have cube : e B ^ 3 = B / c := by
    simpa [e] using Real.rpow_inv_natCast_pow (div_nonneg (le_of_lt (show 0 < B from hb)) hc.le :
      0 ≤ B / c) (by decide : (3:ℕ) ≠ 0)
  have stored : e B * c * e B ^ 2 = B := by
    calc
      _ = e B ^ 3 * c := by ring
      _ = B := by rw [cube,div_mul_cancel₀ _ hc.ne']
  obtain ⟨a,A⟩ := h (e B) ⟨pos,small.le⟩
  rw [stored,abs_of_pos pos,max_self] at A
  have hp : 0 < B := hb
  refine ⟨_,_,_,a,pos,by positivity,?_,A⟩
  rw [mul_pow,← pow_mul,mul_comm 2, pow_mul,cube,div_pow]
  ring

/-- Every sufficiently small signed slope can be prescribed. The required
replay action has the square-root order forced by `slope_cost`. -/
theorem prescribed_revival :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D in 𝓝[≠] (0:ℝ),
      ∃ (ε B : ℝ) (a : ℝ → ℝ), ε ≠ 0 ∧ ReturnExperiment ε B D (C * √|D|) a := by
  obtain ⟨c,hc,fit⟩ := row_return
  let k := Real.exp (-(1-1/2)) / 2 * c
  have hk : 0 < k := by unfold k; positivity
  let e (D : ℝ) := √(√(|D| / k))
  have he (D : ℝ) (hD : D ≠ 0) : 0 < e D := by unfold e; positivity
  have lim : Tendsto e (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    have h : Continuous e := by unfold e; fun_prop
    simpa [show e 0 = 0 by simp [e]] using (h.continuousWithinAt
      (s := {(0:ℝ)}ᶜ) (x := 0)).tendsto
  have plus : Tendsto e (𝓝[≠] (0:ℝ)) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨lim,?_⟩
    filter_upwards [self_mem_nhdsWithin] with D hD using (he D hD).ne'
  have minus : Tendsto (fun D => -e D) (𝓝[≠] (0:ℝ)) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using lim.neg,?_⟩
    filter_upwards [self_mem_nhdsWithin] with D hD using neg_ne_zero.mpr (he D hD).ne'
  refine ⟨16 / √k, by positivity, ?_⟩
  filter_upwards [plus.eventually fit,minus.eventually fit,
    lim.eventually_lt_const (by norm_num : (0:ℝ) < 1/8),self_mem_nhdsWithin] with D P N small nz
  have pos := he D nz
  have sq : e D ^ 2 = √(|D| / k) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have power : k * e D ^ 4 = |D| := by
    rw [show e D ^ 4 = (e D ^ 2)^2 by ring,sq,Real.sq_sqrt (by positivity)]
    field_simp
  have size : 16 * e D ^ 2 = 16 / √k * √|D| := by
    rw [sq,Real.sqrt_div (abs_nonneg D)]
    ring
  rcases (show D ≠ 0 from nz).lt_or_gt with h|h
  · obtain ⟨a,A⟩ := N (e D) ⟨pos,small.le⟩
    have rate : -e D * Real.exp (-(1-1/2)) / 2 * (e D*c*(-e D)^2) = D := by
      rw [abs_of_neg h] at power
      unfold k at power
      linear_combination -power
    rw [rate,abs_neg,abs_of_pos pos,max_self,size] at A
    exact ⟨_,_,a,neg_ne_zero.mpr pos.ne',A⟩
  · obtain ⟨a,A⟩ := P (e D) ⟨pos,small.le⟩
    have rate : e D * Real.exp (-(1-1/2)) / 2 * (e D*c*e D^2) = D := by
      rw [abs_of_pos h] at power
      unfold k at power
      linear_combination power
    rw [rate,abs_of_pos pos,max_self,size] at A
    exact ⟨_,_,a,pos.ne',A⟩

end
end APulso.Nine
