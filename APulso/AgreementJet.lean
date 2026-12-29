import APulso.OddPair
import APulso.OpeningSign

/-! The difference from a half turn keeps the odd rows. The rate of inflow
into one odd row separates the two neighbouring even rows, even at a tie.
All derivatives used here are from the right. -/

namespace APulso.Agreement
open APulso.OddPair Set Filter
open scoped Topology
noncomputable section

def rightRate (f : ℝ → ℝ) (s : ℝ) := derivWithin f (Ici s) s

/-- The odd rate after removing the diagonal and the prescribed row. -/
def inflow (d l r : ℝ → ℝ) (s : ℝ) := d s * (l s - r s)

/-- The rows l, m, r have indices 2k, 2k+1, 2k+2. Only the two outside
values and the two even input values at the chosen point enter the rates.
At k = 0 the reflected outside value is -m t. -/
structure Window (k : ℕ) (t : ℝ) (d l m r : ℝ → ℝ) (x y p q : ℝ) : Prop where
  shear : HasDerivWithinAt d (-d t) (Ici t) t
  left : HasDerivWithinAt l (-rate (2*k) * l t + d t * (x - m t) + p) (Ici t) t
  right : HasDerivWithinAt r (-rate (2*k+2) * r t + d t * (m t - y) + q) (Ici t) t

variable {k : ℕ} {t x y p q : ℝ} {d l m r : ℝ → ℝ}

/-- Contributions to the change of inflow from the three odd values and
the two even inputs. No differentiability of the input is assumed. -/
def correction (d x m y p q : ℝ) := d^2 * (x - 2*m + y) + d * (p - q)

/-- The horizontal decay adds one to the diagonal. -/
theorem Window.transfer_rate (h : Window k t d l m r x y p q) :
    HasDerivWithinAt (inflow d l r)
      (4 * ↑(2*k+1 : ℕ) * (d t * l t) - (1 + rate (2*k+2)) * inflow d l r t +
       correction (d t) x (m t) y p q) (Ici t) t := by
  apply (h.shear.mul (h.left.sub h.right)).congr_deriv
  simp only [Pi.sub_apply, inflow, correction, rate]
  push_cast
  ring

/-- Division by the gap in the two diagonal rates recovers the two
incoming products even if the shear is zero. -/
theorem Window.products (h : Window k t d l m r x y p q) :
    let T := inflow d l r
    let E := correction (d t) x (m t) y p q
    d t * l t = (rightRate T t + (1 + rate (2*k+2)) * T t - E) / (4 * ↑(2*k+1 : ℕ)) ∧
    d t * r t = (rightRate T t + (1 + rate (2*k)) * T t - E) / (4 * ↑(2*k+1 : ℕ)) := by
  have hn : 4 * (↑(2*k+1 : ℕ) : ℝ) ≠ 0 := by positivity
  dsimp only [rightRate]
  rw [h.transfer_rate.derivWithin (uniqueDiffWithinAt_Ici t)]
  constructor
  · apply (eq_div_iff hn).mpr
    ring
  · apply (eq_div_iff hn).mpr
    simp only [rate, inflow]
    push_cast
    ring

/-- The second division requires only the shear to be nonzero. -/
theorem Window.values (h : Window k t d l m r x y p q) (hd : d t ≠ 0) :
    let T := inflow d l r
    let E := correction (d t) x (m t) y p q
    l t = (rightRate T t + (1 + rate (2*k+2)) * T t - E) / (4 * ↑(2*k+1 : ℕ)) / d t ∧
    r t = (rightRate T t + (1 + rate (2*k)) * T t - E) / (4 * ↑(2*k+1 : ℕ)) / d t := by
  dsimp only
  rw [← h.products.1, ← h.products.2]
  exact ⟨(eq_div_iff hd).mpr (mul_comm _ _), (eq_div_iff hd).mpr (mul_comm _ _)⟩

/-- The law holds also for the difference of two histories under the same
input. Only the middle row has to obey it throughout a right neighbourhood. -/
def MiddleLaw (k : ℕ) (t : ℝ) (d l m r : ℝ → ℝ) : Prop :=
  ∀ᶠ s in 𝓝[≥] t, HasDerivWithinAt m
    (-rate (2*k+1) * m s + inflow d l r s) (Ici s) s

theorem MiddleLaw.first (h : MiddleLaw k t d l m r) :
    HasDerivWithinAt m (-rate (2*k+1) * m t + inflow d l r t) (Ici t) t :=
  h.self_of_nhdsWithin self_mem_Ici

theorem MiddleLaw.zero_iff (h : MiddleLaw k t d l m r) (hd : d t ≠ 0) (zero : m t = 0) :
    rightRate m t = 0 ↔ l t = r t := by
  rw [rightRate, h.first.derivWithin (uniqueDiffWithinAt_Ici t)]
  simp [zero, inflow, hd, sub_eq_zero]

/-- Recover the rate of the middle rate by differentiating the inflow. -/
theorem Window.second (h : Window k t d l m r x y p q) (hm : MiddleLaw k t d l m r) :
    HasDerivWithinAt (rightRate m)
      (-rate (2*k+1) * rightRate m t +
        (4 * ↑(2*k+1 : ℕ) * (d t * l t) - (1 + rate (2*k+2)) * inflow d l r t +
          correction (d t) x (m t) y p q)) (Ici t) t := by
  have hm' : HasDerivWithinAt m (rightRate m t) (Ici t) t := by
    rw [rightRate, hm.first.derivWithin (uniqueDiffWithinAt_Ici t)]
    exact hm.first
  apply ((hm'.const_mul (-rate (2*k+1))).add h.transfer_rate).congr_of_eventuallyEq_of_mem
    _ self_mem_Ici
  exact hm.mono fun s hs => hs.derivWithin (uniqueDiffWithinAt_Ici s)

/-- Equal neighbours cancel the first rate. Both outer rows remain in
the second rate and may cancel the contribution of the common value. -/
theorem Window.tie (h : Window k t d l m r x y 0 0) (hm : MiddleLaw k t d l m r)
    (zero : m t = 0) (same : l t = r t) :
    HasDerivWithinAt m 0 (Ici t) t ∧
    HasDerivWithinAt (rightRate m)
      (d t * (4 * ↑(2*k+1 : ℕ) * l t + d t * (x + y))) (Ici t) t := by
  have first : HasDerivWithinAt m 0 (Ici t) t := by
    simpa [inflow, zero, same] using hm.first
  refine ⟨first, (h.second hm).congr_deriv ?_⟩
  rw [rightRate, first.derivWithin (uniqueDiffWithinAt_Ici t)]
  simp only [zero, inflow, correction, ← same]
  ring

/-- If two histories agree on the odd values and have the same input,
their difference obeys this relation, including for the first odd row. -/
theorem Window.two_rates (h : Window k t d l m r 0 0 0 0) (hm : MiddleLaw k t d l m r)
    (zero : m t = 0) :
    rightRate (rightRate m) t +
      (1 + rate (2*k+1) + rate (2*k+2)) * rightRate m t =
      4 * ↑(2*k+1 : ℕ) * d t * l t := by
  rw [rightRate, (h.second hm).derivWithin (uniqueDiffWithinAt_Ici t), rightRate,
    hm.first.derivWithin (uniqueDiffWithinAt_Ici t)]
  simp only [zero, correction]
  ring


/-- A nonzero common value with all three odd rows zero forces a nonzero
second derivative. This includes the reflected first window. -/
theorem Window.curvature (h : Window k t d l m r 0 0 0 0) (hm : MiddleLaw k t d l m r)
    (zero : m t = 0) (same : l t = r t) (hd : d t ≠ 0) (hl : l t ≠ 0) :
    rightRate m t = 0 ∧
    HasDerivWithinAt (rightRate m) (4 * ↑(2*k+1 : ℕ) * d t * l t) (Ici t) t ∧
    rightRate (rightRate m) t ≠ 0 := by
  have first := (hm.zero_iff hd zero).mpr same
  have next : HasDerivWithinAt (rightRate m) (4 * ↑(2*k+1 : ℕ) * d t * l t) (Ici t) t := by
    apply (h.tie hm zero same).2.congr_deriv
    ring
  refine ⟨first, next, ?_⟩
  rw [rightRate, next.derivWithin (uniqueDiffWithinAt_Ici t)]
  exact mul_ne_zero (mul_ne_zero (by positivity) hd) hl

/-- On a continuing unforced row, the sign immediately to the right of
the tie is that of the incoming product. -/
theorem Window.departure (h : Window k t d l m r 0 0 0 0)
    (cont : ContinuousOn m (Ici t))
    (law : ∀ s ≥ t, HasDerivWithinAt m
      (-rate (2*k+1) * m s + inflow d l r s) (Ici s) s)
    (zero : m t = 0) (same : l t = r t) (hd : d t ≠ 0) (hl : l t ≠ 0) :
    ∀ᶠ s in 𝓝[>] t, 0 < d t * l t * m s := by
  have hm : MiddleLaw k t d l m r := by
    filter_upwards [self_mem_nhdsWithin] with s hs using law s hs
  obtain ⟨first, next, nz⟩ := h.curvature hm zero same hd hl
  rw [rightRate, next.derivWithin (uniqueDiffWithinAt_Ici t)] at nz
  have shift {f : ℝ → ℝ} {a b : ℝ}
      (hf : HasDerivWithinAt f b (Ici (t+a)) (t+a)) :
      HasDerivWithinAt (fun x => f (t+x)) b (Ici a) a := by
    have dx : HasDerivWithinAt (fun x => t+x) 1 (Ici a) a :=
      ((hasDerivAt_id' a).const_add t).hasDerivWithinAt
    simpa only [Function.comp_def, one_smul] using hf.scomp a dx
      (fun x hx => show t+a ≤ t+x from add_le_add le_rfl hx)
  have rate' (a : ℝ) (ha : 0 ≤ a) :
      HasDerivWithinAt (fun x => m (t+x)) (rightRate m (t+a)) (Ici a) a := by
    have row := law (t+a) (le_add_of_nonneg_right ha)
    rw [rightRate, row.derivWithin (uniqueDiffWithinAt_Ici _)]
    exact shift row
  have motion := Crosswind.opening_sign
    (f := fun a => m (t+a)) (g := fun a => rightRate m (t+a))
    (cont.comp (by fun_prop)
      (fun a ha => show t ≤ t+a from le_add_of_nonneg_right ha)) rate'
    (by simpa) (by simpa) (shift (by simpa only [add_zero] using next)) nz
  obtain ⟨δ, hδ, pos⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp motion
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t hδ)] with s hs
  have hp : 0 < 4 * ↑(2*k+1 : ℕ) * d t * l t * m (t + (s-t)) :=
    pos ⟨sub_pos.mpr hs.1, by linarith only [hs.2]⟩
  rw [add_sub_cancel, mul_assoc, mul_assoc, ← mul_assoc (d t)] at hp
  exact pos_of_mul_pos_right hp (by positivity)

end
end APulso.Agreement
