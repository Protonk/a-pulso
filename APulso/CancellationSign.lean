import APulso.CancellationRate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A first nonzero right derivative of finite order determines
the local sign. Only a finite interval to the right is used. -/

namespace APulso.Agreement
open Set Filter
open scoped Topology

variable {g : ℕ → ℝ → ℝ} {m : ℕ} {s H t : ℝ}

/-- The finite family of rates through the first nonzero one has a
common sign on one right neighbourhood. Order zero is allowed. -/
theorem right_sign (ht : t ∈ Ico s H)
    (cont : ∀ k ≤ m, ContinuousOn (g k) (Ico s H))
    (law : ∀ k < m, ∀ x ∈ Ico s H, HasDerivWithinAt (g k) (g (k+1) x) (Ici x) x)
    (quiet : ∀ k < m, g k t = 0) (hit : g m t ≠ 0) :
    ∀ᶠ x in 𝓝[>] t, ∀ k ≤ m, 0 < g m t * g k x := by
  let f (k : ℕ) (x : ℝ) := g m t * g k x
  have cf (k) (hk : k ≤ m) : ContinuousOn (f k) (Ico s H) :=
    (cont k hk).const_mul _
  have top : ∀ᶠ x in 𝓝[>] t, 0 < f m x := by
    have c : ContinuousWithinAt (f m) (Ioi t) t :=
      (cf m le_rfl _ ht).mono_of_mem_nhdsWithin (by
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)]
          with x hx hxH using ⟨ht.1.trans (le_of_lt hx),hxH⟩)
    exact c.eventually (lt_mem_nhds (show 0 < f m t from mul_self_pos.mpr hit))
  obtain ⟨b,hb,pos⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp top
  have lower (n k : ℕ) (eq : k+n = m) :
      ∀ x ∈ Ioo t b, x < H → 0 < f k x := by
    induction n generalizing k with
    | zero =>
      rw [show k = m by omega]
      exact fun x hx _ => pos hx
    | succ n ih =>
      intro x hx hH
      have sub : Icc t x ⊆ Ico s H :=
        fun y hy => ⟨ht.1.trans hy.1,hy.2.trans_lt hH⟩
      have c := (cf (k+1) (by omega)).mono sub
      have integral := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1.le
        ((cf k (by omega)).mono sub) (f' := f (k+1))
        (fun y hy => ((law k (by omega) y (sub ⟨hy.1.le,hy.2.le⟩)).const_mul _).Ioi_of_Ici)
        (c.intervalIntegrable_of_Icc hx.1.le)
      have zero : f k t = 0 := by simp [f,quiet k (by omega)]
      rw [zero,sub_zero] at integral
      rw [← integral]
      have up := ih (k+1) (by omega)
      exact intervalIntegral.integral_pos hx.1 c
        (fun _ hy => (up _ ⟨hy.1,hy.2.trans_lt hx.2⟩ (hy.2.trans_lt hH)).le)
        ⟨x,⟨hx.1.le,le_rfl⟩,up x hx hH⟩
  filter_upwards [Ioo_mem_nhdsGT hb,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)]
    with x hx hxH k hk using lower (m-k) k (by omega) x hx hxH

/-- Zeros arbitrarily close on the right exclude a first nonzero
derivative of every finite order. -/
theorem zero_of_frequent (ht : t ∈ Ico s H)
    (cont : ∀ k, ContinuousOn (g k) (Ico s H))
    (law : ∀ k, ∀ x ∈ Ico s H, HasDerivWithinAt (g k) (g (k+1) x) (Ici x) x)
    (zeros : ∃ᶠ x in 𝓝[>] t, g 0 x = 0) : ∀ k, g k t = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_contra hit
    have pos := right_sign ht (fun l _ => cont l) (fun l _ => law l) ih hit
    obtain ⟨x,hx,hp⟩ := (zeros.and_eventually pos).exists
    simpa [hx] using hp 0 (Nat.zero_le k)

end APulso.Agreement
