import APulso.SineWindow
import APulso.LateWindows

/-! Choose the wind once. The length of the experiment and the open
windows can be specified later. The dates are chosen before the desired
values. Only the initial vertical profile varies with the targets. -/

namespace APulso.Slice.Late
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure Toromi.GlobalControl
open Set Filter Real
open scoped Topology
noncomputable section

variable {n m : ℕ} {B r c a b : ℝ}

def oddFreq (i : Fin n) := 2*i.val+1

def row (c : ℝ) (i : Fin n) (j : ℤ) :=
  (c:ℂ) * grad (tones (oddFreq i) (oddFreq i)) j

theorem row_band (c : ℝ) (i : Fin n) : Band (row c i) :=
  (band (oddFreq i) (oddFreq i)).scale c

theorem row_symmetry (c : ℝ) (i : Fin n) : OddSines (row c i) := by
  constructor
  · intro j
    simp only [row,grad,tones]
    split <;> simp
  intro j
  by_cases hj : Even j
  · obtain ⟨k,hk⟩ := hj
    have off : ¬ (oddFreq i ≤ j.natAbs ∧ j.natAbs ≤ oddFreq i) := by
      unfold oddFreq
      omega
    simp [row,grad,tones,off]
  simp [row,grad,tones,hj]

theorem row_separate (hc : c ≠ 0) (x : Fin n → ℝ)
    (zero : ∀ j : ℤ, ∑ i, (x i:ℂ) * row c i j = 0) (i : Fin n) : x i = 0 := by
  have e := zero (oddFreq i)
  rw [Finset.sum_eq_single i] at e
  · have hn : (oddFreq i:ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by unfold oddFreq; omega)
    simpa [row,grad,tones,hc,hn,Complex.I_ne_zero] using e
  · intro l _ ne
    have off : ¬ (oddFreq l ≤ oddFreq i ∧ oddFreq i ≤ oddFreq l) := by
      unfold oddFreq
      omega
    simp [row,grad,tones,off]
  simp

private theorem spans (hr : r ≠ 0) (hc : c ≠ 0)
    (live : ∀ i : Fin (m+1), 0 < observable (under r (row_band c i)))
    (ha : 0 ≤ a) (ab : a < b) (x : Fin (m+1) → ℝ)
    (silent : ∀ t ∈ Ioo a b, ∑ i,
      sineMode.center (under r (row_band c i)) t * x i = 0) (i : Fin (m+1)) : x i = 0 := by
  let u (l : Fin (m+1)) := rows 1 1 (PeriodicIVP.flow.value (under r (row_band c l)))
  let z (j : ℤ) (t : ℝ) := ∑ l, (x l : ℂ) * u l j t
  have each (l : Fin (m+1)) : Current (u l) (Current.sineWind r) 1 :=
    under_current _ (live l)
  have law : Current z (Current.sineWind r) 1 :=
    Current.combine (each 0).rapid each (fun l => (x l : ℂ))
  have init (j : ℤ) : z j 0 = ∑ l, (x l:ℂ) * row c l j := by
    simp [z,u,under,Band.init]
  have symm : OddSines (fun j => z j 0) := by
    constructor
    · intro j
      simp [init,Complex.re_sum,fun l => (row_symmetry c l).imag j]
    intro j
    simp only [init,fun l => (row_symmetry c l).reflect j,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have shut (t : ℝ) (ht : t ∈ Ioo a b) : (z 0 t).im = 0 := by
    have e := silent t ht
    simp only [SlowMode.center,sineMode_signal,meanRow,mul_assoc,← Finset.mul_sum] at e
    have w := (mul_eq_zero.mp e).resolve_left (exp_pos _).ne'
    simpa [z,u,Complex.im_sum,mul_comm,Finset.sum_neg_distrib] using w
  exact row_separate hc x (fun j => (init j).symm.trans (detect law symm hr ha ab shut j)) i

/-- A single sine wind works for every finite family of open windows.
For each length m, use only the first m+1 odd vertical tones. -/
theorem one_wind (budget : 0 < B) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ m : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ a b : Fin m → ℝ, (∀ i, 0 ≤ a i) → (∀ i, a i < b i) →
      ∃ t : Fin m → ℝ, (∀ i, t i ∈ Ioo (a i) (b i)) ∧
        ∀ y : Fin m → ℝ, ∃ x : Fin (m+1) → ℝ,
          Record B t y (under r (Band.combine (row_band c) x)) := by
  filter_upwards [wind_small (band 1 1) budget,self_mem_nhdsWithin] with r small hr m
  have rp : 0 < r := hr
  have all : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ i : Fin (m+1),
      0 < observable (under r (row_band c i)) := by
    apply eventually_all.mpr
    intro i
    filter_upwards [cargo_small (wind r) (band (oddFreq i) (oddFreq i)) small] with c h
    apply lt_of_lt_of_le _ (terminal_floor _)
    apply sub_pos.mpr
    exact h.trans_le ((min_le_right _ _).trans (sub_le_self _ (exp_pos _).le))
  obtain ⟨c,live,hc⟩ := (all.and (show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from self_mem_nhdsWithin)).exists
  refine ⟨c,hc,fun a b ha ab => ?_⟩
  let v (i : Fin (m+1)) := under r (row_band c i)
  obtain ⟨t,dates,solve⟩ := windows (fun i => sineMode.amplitude (v i))
    (fun s i => sineMode.center (v i) s) a b (fun i => spans rp.ne' hc.ne' live (ha i) (ab i))
  refine ⟨t,dates,fun y => ?_⟩
  obtain ⟨x,kill,read⟩ := solve y
  exact realize (wind r) (row_band c) x small live
    (fun i => (ha i).trans (dates i).1.le) kill read

end
end APulso.Slice.Late
