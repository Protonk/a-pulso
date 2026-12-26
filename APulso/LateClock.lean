import APulso.LateTones
import APulso.LateColumn
import APulso.LateRelease

/-! Prescribe the readings on a finite arithmetic progression. Work with
the remaining change to the limiting amplitude. At date zero this is L
itself, so one row of the interpolation problem imposes L = 0. -/

namespace APulso.Slice.Late
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Filter Real
open scoped Topology
noncomputable section

variable {m : ℕ} {B T : ℝ}

def basis (r : ℝ) (i : Fin m) :=
  ((band 1 m).scale r).pair ((band (freq i) (freq i)).scale r)

private theorem alive (m : ℕ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i : Fin m, 0 < observable (basis r i) := by
  apply eventually_all.mpr
  intro i
  filter_upwards [(band 1 m).price_small (band (freq i) (freq i))
    (show 0 < 5 * (1/64:ℝ) by norm_num)] with r size
  exact (price_ceiling (r := 1/64) le_rfl size).1

private theorem solve (m : ℕ) (pos : 0 < T) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ y : Fin m → ℝ, ∃ b : Fin (m+1) → ℝ,
      (∑ i, sineMode.amplitude (basis r i) * b i = 0) ∧
      ∀ l, ∑ i, sineMode.center (basis r i) (freq l * T) * b i = y l := by
  let A (r : ℝ) (i j : Fin (m+1)) :=
    (sineMode.amplitude (basis r j) - sineMode.center (basis r j) (i.val*T)) / r^2
  have col (i j : Fin (m+1)) : Tendsto (fun r => A r i j) (𝓝[>] 0)
      (𝓝 (exp (-(2*(freq j:ℝ)^2)*(i.val*T)))) := by
    rw [← overlap_tone j]
    have l := column_limit (band 1 (m+1)) (band (freq j) (freq j))
      (rapid _ _) (rapid _ _) (show 0 ≤ (i.val:ℝ)*T by positivity)
    rw [show tones 1 (m+1) 0 = 0 by simp [tones],zero_mul,Complex.zero_re,sub_zero] at l
    exact l
  filter_upwards [interpolate pos A col,self_mem_nhdsWithin] with r solve hr y
  have rp : 0 < r := hr
  let d : Fin (m+1) → ℝ := Fin.cons 0 (fun l => -y l)
  obtain ⟨b,hb⟩ := solve (fun i => d i / r^2)
  have eq (l : Fin (m+1)) :
      (∑ i, sineMode.amplitude (basis r i) * b i) -
        ∑ i, sineMode.center (basis r i) (l.val*T) * b i = d l := by
    apply (div_left_inj' (show r^2 ≠ 0 by positivity)).mp
    simpa only [A,div_mul_eq_mul_div,← Finset.sum_div,sub_mul,Finset.sum_sub_distrib]
      using hb l
  have kill : ∑ i, sineMode.amplitude (basis r i) * b i = 0 := by
    have z (i : Fin (m+1)) : sineMode.center (basis r i) 0 = 0 := by
      simp [SlowMode.center,basis,start]
    simpa only [Fin.val_zero,Nat.cast_zero,zero_mul,z,Finset.sum_const_zero,sub_zero,
      d,Fin.cons_zero] using eq 0
  refine ⟨b,kill,fun l => ?_⟩
  have e := eq l.succ
  rw [kill,zero_sub] at e
  exact neg_injective e

/-- Fix the budget, the number of readings and their exact spacing.
One wind then works for every list of targets. The vertical input
and the common positive factor may depend on the list. -/
theorem clock (m : ℕ) (pos : 0 < T) (budget : 0 < B) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ y : Fin m → ℝ, ∃ a : Fin (m+1) → ℝ,
      Record B (fun i => freq i * T) y
        (((band 1 (m+1)).scale r).pair
          (Band.combine (fun j => (band (freq j) (freq j)).scale r) a)) := by
  filter_upwards [solve m pos,alive (m+1),wind_small (band 1 (m+1)) budget]
    with r h live small y
  obtain ⟨b,kill,read⟩ := h y
  exact realize _ _ b small live (fun _ => by positivity) kill read

/-- The same first-shell meter reads positive at any prescribed T > 0
and negative at 2T, despite a zero reading at release and zero limiting
amplitude. The release may depend on T. -/
theorem reversal (pos : 0 < T) (budget : 0 < B) :
    ∃ x : State, 3 * minusOne x.val < B ∧ exp (-B) < observable x ∧
      sineMode.signal x 0 = 0 ∧ sineMode.amplitude x = 0 ∧
      0 < sineMode.signal x T ∧ sineMode.signal x (2*T) < 0 ∧
      ∃ s ∈ Set.Ioo T (2*T), sineMode.signal x s = 0 := by
  obtain ⟨r,h⟩ := (clock 2 pos budget).exists
  obtain ⟨a,w⟩ := h (fun i => if i = 0 then 1 else -1)
  obtain ⟨c,cp,v⟩ := w.values
  have first := v 0
  have last := v 1
  norm_num [freq,SlowMode.center] at first last
  have up := pos_of_mul_pos_right (first.trans_gt cp) (exp_pos _).le
  have down := neg_of_mul_neg_right (last.trans_lt (neg_neg_of_pos cp)) (exp_pos _).le
  refine ⟨_,w.price,w.floor,w.start,w.zero,up,down,?_⟩
  have cont := sineMode.signal_cont (SlowMode.global_of_floor w.floor.le (2*T) (by positivity))
  exact intermediate_value_Ioo' (by linarith : T ≤ 2*T)
    (cont.mono (Set.Icc_subset_Icc pos.le le_rfl)) ⟨down,up⟩

end
end APulso.Slice.Late
