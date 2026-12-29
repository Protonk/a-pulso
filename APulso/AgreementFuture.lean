import APulso.AgreementKernel
import APulso.StripSilence

/-! With the same odd values and the same vertical prescription, equality
of the first odd rates settles equality of the odd rows at every later
date of the common interval. The initial date resets the origin. -/

namespace APulso.Agreement
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open Slice Set Filter
noncomputable section

variable {H d : ℝ} {K : ℕ} {u v : ℝ → State} {f g : ℝ → Coeffs}

theorem overShear.along (init : overShear (u 0) d) (hu : Arc u f 0 H)
    (vf : ∀ t ∈ Ico 0 H, Vertical (f t)) :
    ∀ t ∈ Icc 0 H, overShear (u t) (d * Real.exp (-t)) := by
  have h := hu.vertical_difference (coast one_pos (2*d) H)
    (fun _ _ => wind_plane _ _) (fun t ht => by rw [sub_zero]; exact vf t ht)
    (by rw [breeze_zero]; exact init)
  simpa [overShear,breeze,mul_assoc] using h

/-- Only the input along this line has to agree. -/
theorem strip_sub (hu : Arc u f 0 H) (hv : Arc v g 0 H)
    (vu : overShear (u 0) d) (vv : overShear (v 0) d)
    (vf : ∀ t ∈ Ico 0 H, Vertical (f t)) (vg : ∀ t ∈ Ico 0 H, Vertical (g t))
    (same : ∀ j, ∀ t ∈ Ico 0 H, f t (key K 1 j) 2 = g t (key K 1 j) 2) :
    Strip (rows K 1 u - rows K 1 v) (fun _ : Unit => 1) K d H := by
  refine ⟨fun j => (row_continuous hu K j).sub (row_continuous hv K j), ?_, ?_⟩
  · obtain ⟨M,hm⟩ := row_bound hu K
    obtain ⟨N,hn⟩ := row_bound hv K
    exact ⟨M+N, fun j t ht => (norm_sub_le _ _).trans (add_le_add (hm j t ht) (hn j t ht))⟩
  intro j t ht
  have tc := Ico_subset_Icc_self ht
  have a := row_law hu ht (vu.along hu vf t tc) K j
  have b := row_law hv ht (vv.along hv vg t tc) K j
  apply (a.sub b).congr_deriv
  simp [key_sq, same j t ht, Complex.real_smul]
  ring

/-- If transport vanishes, restrict the strip to a single row before
using uniqueness. Other initial rows are free. -/
private theorem independent {z : ℤ → ℝ → ℂ} {r : ℝ}
    (hz : Strip z (fun _ : Unit => 1) r d H) (off : d = 0 ∨ r = 0)
    (j : ℤ) (zero : z j 0 = 0) : ∀ t ∈ Icc 0 H, z j t = 0 := by
  let y (i : ℤ) := if i = j then z i else 0
  have h : Strip y (fun _ : Unit => 1) r d H := by
    constructor
    · intro i
      unfold y
      split
      · exact hz.cont i
      · exact continuousOn_const
    · obtain ⟨M,hM⟩ := hz.bounded
      refine ⟨M,fun i t ht => ?_⟩
      unfold y
      split
      · exact hM i t ht
      · simpa using (norm_nonneg _).trans (hM i t ht)
    intro i t ht
    have e := hz.law i t ht
    by_cases eq : i = j
    · rcases off with rfl|rfl <;> simpa [y,eq] using e
    · rcases off with rfl|rfl <;> simp [y,eq] <;> exact hasDerivWithinAt_const t (Ici t) (0:ℂ)
  simpa [y] using h.silent (fun i => by by_cases eq : i = j <;> simp [y,eq,zero]) j

/-- Equality of the odd rates at one point is equivalent to equality
of the odd values on the entire remaining interval, including its end. -/
theorem odd_future_iff (hu : Arc u f 0 H) (hv : Arc v f 0 H) (hH : 0 < H)
    (vu : overShear (u 0) d) (vv : overShear (v 0) d)
    (vf : ∀ t ∈ Ico 0 H, Vertical (f t))
    (odd : ∀ j : ℤ, rows K 1 u (2*j+1) 0 = rows K 1 v (2*j+1) 0) :
    (∀ j : ℤ, rowRate K u 0 (2*j+1) = rowRate K v 0 (2*j+1)) ↔
      ∀ j : ℤ, ∀ t ∈ Icc 0 H, rows K 1 u (2*j+1) t = rows K 1 v (2*j+1) t := by
  constructor
  · intro r
    have hz := strip_sub (K := K) hu hv vu vv vf vf (fun _ _ _ => rfl)
    have cases := (odd_rates_iff hu hv ⟨le_rfl,hH⟩ vu vv odd).mp r
    intro j t ht
    apply sub_eq_zero.mp
    rcases or_assoc.mpr cases with off|even
    · exact independent hz (by simpa using off) _ (sub_eq_zero.mpr (odd j)) t ht
    apply hz.silent _ (2*j+1) t ht
    intro i
    rcases Int.even_or_odd i with ⟨k,rfl⟩|⟨k,rfl⟩
    · rw [← two_mul]
      exact sub_eq_zero.mpr (even k)
    · exact sub_eq_zero.mpr (odd k)
  intro h j
  exact EventuallyEq.derivWithin_eq (eventually_of_mem (Icc_mem_nhdsGE hH) (h j)) (odd j)

end
end APulso.Agreement
