import APulso.AfterContact
import APulso.ContactSilence

/-! One sufficiently large observation of the central row certifies
a lower bound with an integrable error on the entire coast. -/

namespace APulso.Interference.Cosine
open APulso.Slice Set Real
open Complex (I)
noncomputable section

namespace Contact

variable {z : ℤ → ℝ → ℂ} {s t T M : ℝ}

private theorem variation (h : Chain z 1 1 2 T)
    (bound : ∀ j, ∀ t ∈ Icc 0 T, ‖scaled z j t‖ ≤ M)
    (hs : 0 ≤ s) (ht : t ≤ T) (st : s ≤ t) :
    ‖scaled z 0 t - scaled z 0 s‖ ≤ (exp (-s) - exp (-t)) * (2*M) := by
  let f := fun x => scaled z 0 x - scaled z 0 s
  have c : ContinuousOn f (Icc s t) :=
    ((scaled_cont h 0).mono (Icc_subset_Icc hs ht)).sub continuousOn_const
  let g := fun x => -I * (exp (-x) : ℂ) * (scaled z (-1) x + scaled z 1 x)
  have d (x) (hx : x ∈ Ico s t) : HasDerivWithinAt f (g x) (Ici x) x := by
    have mem : x ∈ Ico 0 T := ⟨hs.trans hx.1,hx.2.trans_le ht⟩
    simpa [f,g] using (scaled_rate h 0 mem).sub_const (scaled z 0 s)
  let p := fun x => (exp (-s) - exp (-x)) * (2*M)
  have rate (x) : HasDerivAt p (exp (-x) * (2*M)) x := by
    simpa [p] using (((hasDerivAt_id' x).neg.exp.const_sub (exp (-s))).mul_const (2*M))
  have start : ‖f s‖ ≤ p s := by simp [f,p]
  apply image_norm_le_of_norm_deriv_right_le_deriv_boundary c d start rate _ (right_mem_Icc.mpr st)
  intro u hu
  have mem : u ∈ Icc 0 T := ⟨hs.trans hu.1,hu.2.le.trans ht⟩
  exact scaled_source (bound _ _ mem) (bound _ _ mem) u

theorem compare_power (h : Chain z 1 1 2 T)
    (bound : ∀ j, ∀ t ∈ Icc 0 T, ‖scaled z j t‖ ≤ M)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖scaled z 0 s‖^2 - 4*M^2*exp (-s) ≤ ‖scaled z 0 t‖^2 + 4*M^2*exp (-t) := by
  have nn := (norm_nonneg _).trans (bound 0 s hs)
  have cmp : ‖scaled z 0 s‖ - ‖scaled z 0 t‖ ≤ (exp (-s) + exp (-t)) * (2*M) := by
    apply (norm_sub_norm_le ..).trans
    rcases le_total t s with ts | st
    · apply (variation h bound ht.1 hs.2 ts).trans
      exact mul_le_mul_of_nonneg_right (by linarith [exp_pos (-s)]) (by positivity)
    rw [norm_sub_rev]
    apply (variation h bound hs.1 ht.2 st).trans
    exact mul_le_mul_of_nonneg_right (by linarith [exp_pos (-t)]) (by positivity)
  have add : ‖scaled z 0 s‖ + ‖scaled z 0 t‖ ≤ 2*M :=
    (add_le_add (bound _ _ hs) (bound _ _ ht)).trans_eq (two_mul _).symm
  linarith only [mul_le_mul cmp add (by positivity) (by positivity)]

end Contact

namespace ComplexCoast
open Contact

def ceiling (B : ℝ) := exp 4 * (2 * B)

def visible (c : ℤ → ℂ) (B δ : ℝ) :=
  ∀ t : ℝ, 0 ≤ t → δ ≤ ‖scaled (path c) 0 t‖^2 + 4*(ceiling B)^2*exp (-t)

variable {c : ℤ → ℂ} {B δ s t : ℝ} (cap : ∀ j, ‖c j‖ ≤ B)
include cap

theorem scaled_box (j : ℤ) (ht : 0 ≤ t) : ‖scaled (path c) j t‖ ≤ ceiling B := by
  apply scaled_bound (chain cap t ht) ⟨_,fun i _ => box cap i⟩ _ j (right_mem_Icc.mpr ht)
  intro i
  simpa [path,initial] using cap i

theorem one_reading (hs : 0 ≤ s)
    (hit : δ ≤ ‖scaled (path c) 0 s‖^2 - 4*(ceiling B)^2 * exp (-s)) :
    visible c B δ := by
  intro t ht
  exact hit.trans (compare_power (chain cap (max s t) (hs.trans (le_max_left ..)))
    (fun j _ hu => scaled_box cap j hu.1) ⟨hs,le_max_left ..⟩ ⟨ht,le_max_right ..⟩)

def deadline (B δ : ℝ) := 12 * (ceiling B)^2 / δ

theorem after_deadline (pos : 0 < δ) (v : visible c B δ)
    (late : deadline B δ < t) : order (path c) 0 t < 0 := by
  unfold deadline at late
  have ht : 0 ≤ t := le_trans (by positivity) late.le
  have b := contact_allowance (chain cap t ht) ht (fun j _ hu => scaled_box cap j hu.1)
    (δ := δ) (A := 4*(ceiling B)^2) (by positivity) (fun u hu => v u hu.1)
  exact neg_of_mul_neg_right (b.trans_lt (by linarith only [(div_lt_iff₀ pos).mp late]))
    (exp_pos _).le

end ComplexCoast
end
end APulso.Interference.Cosine
