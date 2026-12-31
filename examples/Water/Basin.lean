import Water.Sweep

/-! One joint step of the sealed pool. In one of n equal slabs use n
times its depth and flux, so that the initial depth is h. The scaling
cancels from donor fractions. Both axes use the same initial water. -/

namespace Water.Basin
open Touch
noncomputable section

/-- Signed faces point to the right, or down for the other axis. -/
def outgoing (l r : ℝ) := max (-l) 0 + max r 0

/-- Bound *gross* departures. The cell's momentum favours one face
exactly as much as it hinders the other. The directional bound A covers
the two local face speeds and every slab in the central cell. -/
theorem axis {h l r m L R a b A : ℝ}
    (hh : 0 ≤ h) (ha : a ≤ A) (hb : b ≤ A)
    (left : |L| ≤ a*l) (centre : |m| ≤ A*h) (right : |R| ≤ b*r) :
    outgoing (massFlux L m a l h) (massFlux m R b h r) ≤ A*h := by
  have neg : max (-(massFlux L m a l h)) 0 ≤ (A*h-m)/2 := by
    apply max_le
    · unfold massFlux
      linarith [(abs_le.mp left).1, mul_le_mul_of_nonneg_right ha hh]
    · linarith [(abs_le.mp centre).2]
  have pos : max (massFlux m R b h r) 0 ≤ (A*h+m)/2 := by
    apply max_le
    · unfold massFlux
      linarith [(abs_le.mp right).2, mul_le_mul_of_nonneg_right hb hh]
    · linarith [(abs_le.mp centre).1]
  unfold outgoing
  linarith

/-- Apply `axis` twice. At least 24 percent of the original slab
remains, even before counting arrivals. This protects both the dye
left behind and the provisional depth used for the vertical remap. -/
theorem budget {h t A B l r u d : ℝ} (hh : 0 < h) (ht : 0 ≤ t)
    (clock : t*(A+B) ≤ 19/25)
    (x : outgoing l r ≤ A*h) (y : outgoing u d ≤ B*h) :
    t*(outgoing l r + outgoing u d)/h ≤ 19/25 ∧
    6/25*h ≤ h + t*((l-r)+(u-d)) := by
  have spent : t*(outgoing l r + outgoing u d) ≤ 19/25*h := by
    linarith [mul_le_mul_of_nonneg_left (add_le_add x y) ht,
      mul_le_mul_of_nonneg_right clock hh.le]
  refine ⟨(div_le_iff₀ hh).mpr spent, ?_⟩
  have lower (a b : ℝ) : -outgoing a b ≤ a-b := by
    unfold outgoing
    linarith [le_max_left (-a) (0:ℝ), le_max_left b (0:ℝ)]
  linarith [mul_le_mul_of_nonneg_left (add_le_add (lower l r) (lower u d)) ht]

/-- Width shared by a provisional donor slab and a recipient slab. -/
def overlap (l r a b : ℝ) := max 0 (min r b - max l a)

private theorem width {l r a b : ℝ} (hl : l ≤ r) (ha : a ≤ b) :
    overlap l r a b = max l (min r b) - max l (min r a) := by
  unfold overlap
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- Any new partition covering the donor preserves its entire payload.
Use mg for dye, or thickness times velocity for either momentum. -/
theorem remap {n : ℕ} {l r : ℝ} (payload : ℝ) (cut : ℕ → ℝ)
    (slab : l < r) (ordered : ∀ i < n, cut i ≤ cut (i+1))
    (top : cut 0 ≤ l) (bottom : r ≤ cut n) :
    ∑ i ∈ Finset.range n, overlap l r (cut i) (cut (i+1)) / (r-l) * payload = payload := by
  rw [← Finset.sum_mul, ← Finset.sum_div]
  have total : ∑ i ∈ Finset.range n, overlap l r (cut i) (cut (i+1)) = r-l := by
    refine Eq.trans (Finset.sum_congr rfl fun i hi =>
      width slab.le (ordered i (Finset.mem_range.mp hi))) ?_
    rw [Finset.sum_range_sub (fun i => max l (min r (cut i)))]
    rw [min_eq_left bottom, max_eq_right slab.le, max_eq_left ((min_le_right _ _).trans top)]
  rw [total, div_self (sub_ne_zero.mpr slab.ne'), one_mul]

end
end Water.Basin
