import APulso.WatchCompany
import APulso.WatchMoments

/-! Repeat the forcing exactly. Subtract one cosine from the
launch. The edited closing velocity is independent of all the bits,
but the discounted switch-off value determines every bit. -/

namespace APulso.WatchWater
open Toromi Toromi.Sobolev Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Real Set MeasureTheory
noncomputable section

variable {d H : ℝ} {Q m : ℕ}

def edit (a : ℝ → Amplitudes) (t : ℝ) : Amplitudes :=
  fun i => a t i - if i = 3 then exp (-5*t) else 0

def replay (d : ℝ) (Q : ℕ) (e : Excursion) (t : ℝ) :=
  water (edit (amplitudes d Q e) t)

theorem launch (d : ℝ) (Q : ℕ) (e : Excursion) :
    replay d Q e 0 = addKick (film d Q e 0) (Wave.cosine (mode 3) (-1)) := by
  apply Subtype.ext
  funext k
  change (water _).val k = (water _).val k + (Wave.cosine _ _).val k
  rw [rows, rows, Fin.sum_univ_four, Fin.sum_univ_four]
  simp [edit, amplitudes, show (0:Fin 4) ≠ 3 by decide, show (1:Fin 4) ≠ 3 by decide,
    show (2:Fin 4) ≠ 3 by decide]
  rw [Wave.cosine_scaled _ (_ - 1), Pi.smul_apply, sub_smul, one_smul,
    Wave.cosine_scaled _ (-1), Pi.smul_apply, neg_smul, one_smul,
    Wave.cosine_scaled _ (packet d Q (e.x 0) 3), Pi.smul_apply]
  abel

private theorem unchanged (a : ℝ → Amplitudes) (ha : ∀ i, ContDiff ℝ 1 (fun t => a t i)) :
    forcing (edit a) = forcing a := by
  funext t
  unfold forcing
  apply congrArg water
  funext i
  by_cases h : i = 3
  · have diff := ((ha i).differentiable one_ne_zero t).hasDerivAt
    have drop := ((hasDerivAt_id' t).const_mul (-5)).exp
    simp only [edit, h, if_true]
    subst i
    rw [(diff.fun_sub drop).deriv]
    ring
  · simp [edit, h]

/-- The force is unchanged, even during the pulse. -/
theorem replay_arc (d : ℝ) (Q : ℕ) (e : Excursion) (s T : ℝ) :
    Arc (replay d Q e) (fun t => (forcing (amplitudes d Q e) t).val) s T := by
  rw [← unchanged _ (smooth d Q e)]
  apply (driven (edit (amplitudes d Q e)) _ s T).1
  intro i
  have hi := smooth d Q e i
  by_cases h : i = 3
  · simp only [edit, h, if_true]
    subst i
    exact hi.sub (by fun_prop)
  · simpa [edit, h] using hi

def fourth (d : ℝ) (Q : ℕ) (x : ℝ) := packet d Q x 3

theorem fourth_cont (d : ℝ) (Q : ℕ) : Continuous (fourth d Q) :=
  (packet_smooth d Q 3).continuous

theorem fourth_eq (d : ℝ) (Q : ℕ) (x : ℝ) :
    fourth d Q x = d * move Q x := by
  simp [fourth, packet, levels, show (3:Fin 4) ≠ 0 by decide, show (3:Fin 4) ≠ 1 by decide]
  ring

theorem fourth_drop (hd : 0 < d) (hq : 8 ≤ Q) (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
    fourth d Q x < fourth d Q 0 := by
  rw [fourth_eq, fourth_eq]
  apply mul_lt_mul_of_pos_left _ hd
  have v := (tilt_bounds (by exact_mod_cast hq : (8:ℝ) ≤ Q) ⟨hx.1.le,hx.2⟩).1.1
  have base : move Q 0 = 7/4 := by norm_num [move, tilt, denom]
  have pos : 0 < denom (tilt Q x) := by unfold denom; nlinarith
  rw [base, move, div_lt_iff₀ pos]
  unfold denom
  nlinarith [hx.1]

def base (d : ℝ) (Q : ℕ) := d * (6*(Q:ℝ)+5)

theorem edited_mass (hd : 0 < d) (small : d ≤ 1/8) (hq : 8 ≤ Q) (e : Excursion)
    {t : ℝ} (tmax : t ≤ 1/10) :
    wiener (replay d Q e t).val = base d Q - 2*fourth d Q (e.x t) + exp (-5*t) := by
  have q : (8:ℝ) ≤ Q := by exact_mod_cast hq
  have le := (tilt_bounds q (e.range t)).2.2
  have nn : 0 ≤ fourth d Q (e.x t) := by
    rw [fourth_eq]; exact mul_nonneg hd.le (tilt_bounds q (e.range t)).2.1
  have neg : fourth d Q (e.x t) - exp (-5*t) ≤ 0 := by
    rw [fourth_eq]
    nlinarith [mul_le_mul_of_nonneg_left le hd.le, add_one_le_exp (-5*t)]
  have old := mass_fixed hd q (e.range t)
  rw [scene, mass, Fin.sum_univ_four] at old
  rw [replay, mass, Fin.sum_univ_four]
  simp only [edit, amplitudes, show (0:Fin 4) ≠ 3 by decide, show (1:Fin 4) ≠ 3 by decide,
    show (2:Fin 4) ≠ 3 by decide, ↓reduceIte, sub_zero]
  unfold base fourth at *
  rw [abs_of_nonpos neg]
  rw [abs_of_nonneg nn] at old
  linarith

/-- The unweighted terms include the whole square of the moving
part. Only its product with the heat response can tell the time. -/
def unweighted (d : ℝ) (Q : ℕ) (x : ℝ) := (base d Q - 2 * fourth d Q x)^2
def fixed (d : ℝ) (Q : ℕ) (t : ℝ) := 2 * base d Q * exp (-5*t) + exp (-5*t)^2

theorem action (hd : 0 < d) (small : d ≤ 1/8) (hq : 8 ≤ Q) (e : Excursion)
    (hH : 0 < H) (short : H ≤ 1/10) :
    (∫ t in 0..H, wiener (replay d Q e t).val ^ 2) =
      ((∫ t in 0..H, unweighted d Q (e.x t)) + ∫ t in 0..H, fixed d Q t) -
        4 * ∫ t in 0..H, exp (-5*t) * fourth d Q (e.x t) := by
  have ce : Continuous e.x := continuous_iff_continuousAt.mpr fun t => (e.rate t).continuousAt
  have cf := (fourth_cont d Q).comp ce
  have cu : Continuous (fun t => unweighted d Q (e.x t)) := by
    unfold unweighted; exact (continuous_const.sub (cf.const_mul 2)).pow 2
  have cp : Continuous (fixed d Q) := by unfold fixed; fun_prop
  have cw : Continuous (fun t => exp (-5*t) * fourth d Q (e.x t)) :=
    Continuous.mul (by fun_prop) cf
  have both : Continuous (fun t => unweighted d Q (e.x t) + fixed d Q t) := cu.add cp
  rw [← intervalIntegral.integral_add (cu.intervalIntegrable _ _) (cp.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (both.intervalIntegrable _ _) ((cw.const_mul 4).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hH.le]
  intro t ht
  dsimp only
  rw [edited_mass hd small hq e (ht.2.trans short)]
  simp only [unweighted, fixed]
  ring

def answer (d : ℝ) (Q : ℕ) (hH : 0 < H) (bits : Fin m → Bool) :=
  let u := replay d Q (phasePlan hH bits)
  arcWeight u 0 H * observable (u H)

theorem same_close (d : ℝ) (Q : ℕ) (hH : 0 < H) (a b : Fin m → Bool) :
    replay d Q (phasePlan hH a) H = replay d Q (phasePlan hH b) H := by
  have off : H ∉ Ioo 0 H := fun h => (lt_irrefl H h.2)
  apply congrArg water
  funext i
  simp only [edit, amplitudes, phasePlan_outside hH a off, phasePlan_outside hH b off]

theorem same_displacement (d : ℝ) (Q : ℕ) (hH : 0 < H) (a b : Fin m → Bool) (i : Fin 4) :
    (∫ t in 0..H, amplitudes d Q (phasePlan hH a) t i) =
      ∫ t in 0..H, amplitudes d Q (phasePlan hH b) t i :=
  phasePlan_integral hH (packet_smooth d Q i).continuous a b

/-- One fixed kick, the original drive, one discounted answer.
The decoder need not know in advance which name it will be asked. -/
theorem read_all (hd : 0 < d) (small : d ≤ 1/8) (hq : 8 ≤ Q) (hH : 0 < H)
    (endTime : H ≤ 1/10) (hm : 0 < m) (short : 5*(H/m) < 1 / 2^(m+1)) :
    Function.Injective (answer (m := m) d Q hH) := by
  intro a b eq
  have pos : 0 < observable (replay d Q (phasePlan hH b) H) := by
    rw [replay, reading]
    exact exp_pos _
  dsimp only [answer] at eq
  rw [same_close d Q hH a b] at eq
  have same := mul_right_cancel₀ pos.ne' eq
  unfold arcWeight at same
  have bill := neg_injective (exp_injective same)
  have cu : Continuous (unweighted d Q) :=
    (continuous_const.sub ((fourth_cont d Q).const_mul 2)).pow 2
  rw [action hd small hq _ hH endTime, action hd small hq _ hH endTime,
    phasePlan_integral hH cu a b] at bill
  apply phasePlan_injective hH hm (fourth_cont d Q) (fourth_drop hd hq) short
  dsimp only
  linarith only [bill]

/-- A single function of the edited reply can answer a later choice
of any watch. It predicts the original run, for every legal rounding.
The quantitative finite lookup is in OneReading.decode. -/
theorem after_sealing (hd : 0 < d) (small : d ≤ 1/8) (hq : 8 ≤ Q) (hH : 0 < H)
    (endTime : H ≤ 1/10) (hm : 0 < m) (short : 5*(H/m) < 1 / 2^(m+1)) :
    ∃ listen : ℝ → Fin m → Bool, ∀ (bits : Fin m → Bool) (i : Fin m) (q : Reports),
      Legal d (film d Q (phasePlan hH bits) (early H i)) q →
      (Rings Q q ↔ listen (answer d Q hH bits) i = true) := by
  have get := Function.leftInverse_invFun (read_all hd small hq hH endTime hm short)
  refine ⟨Function.invFun (answer d Q hH), fun bits i q legal => ?_⟩
  rw [get bits]
  exact roster hd hq hH bits i legal

/-- One explicit scale for a hundred names. -/
theorem hundred :
    let N : ℕ := 2^50
    let Q := 8*N^3
    let d : ℝ := 1/(8192*N^2)
    let H : ℝ := 1/(N:ℝ)^2
    ∃ (hH : 0 < H) (listen : ℝ → Fin 100 → Bool),
      ∀ (bits : Fin 100 → Bool) (i : Fin 100) (q : Reports),
        Legal d (film d Q (phasePlan hH bits) (early H i)) q →
        (Rings Q q ↔ listen (answer d Q hH bits) i = true) := by
  dsimp only
  have hH : 0 < 1 / ((↑((2:ℕ)^50):ℝ)^2) := by positivity
  refine ⟨hH, after_sealing ?_ ?_ ?_ hH ?_ ?_ ?_⟩ <;> norm_num

end
end APulso.WatchWater
