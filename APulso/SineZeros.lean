import APulso.AuxiliaryRows
import APulso.SineFrame
import APulso.ConfluentRolle

/-! The fitted coefficients transfer zeros between rows. At a highest
occupied initial row the fit is already exact and its last coefficient
is constant. These two facts bound the number of positive zeros. -/

namespace APulso.Slice.Exact
open Current Late Filter Real Toromi.GlobalControl
open scoped Topology
noncomputable section

variable {r t : ℝ} {m : ℕ} {u : ℕ → Field} {z : Field}

/-- If no higher row is occupied initially, the last coefficient of
this fit is the initial entry itself at every later date. -/
theorem last_top (cols : ∀ k, Column r k (u k))
    (hr : r ≠ 0) (small : |r| < 1/4) (hz : Current z (sineWind r) 1)
    (s : OddSines (fun j => z j 0)) (J : ℕ) (high : ∀ i : ℕ, J < i → z i 0 = 0)
    (ht : 0 ≤ t) :
    last (fun k => traceRows (u k)) (traceRows z) J t = traceRows z J 0 := by
  have basis := frame cols hr small
  have hv := evolves hr hz s
  obtain ⟨x,hx⟩ := basis.solution hv J ht
  rw [basis.fits hv J ht x hx]
  let w := sectionRows u x
  have other := section_symm cols x
  let d (j : ℤ) (t : ℝ) := w j t - z j t
  have symm : OddSines (fun j => d j 0) := by
    refine ⟨fun j => ?_,fun j => ?_⟩
    · simp only [d,w,Complex.sub_re,other.imag,s.imag,sub_self]
    simp only [d,w,other.reflect,s.reflect,mul_sub]
  have low (i : Fin (J+1)) : traceRows d i.val t = 0 := by
    change (w i.val t - z i.val t).im = 0
    rw [Complex.sub_im,sub_eq_zero]
    exact (combine_trace (fun k => u k.val) x i.val t).trans (hx i)
  have off (j : ℕ) (hj : J < j) : d j 0 = 0 := by
    simp [d,w,section_high cols x j hj,high j hj]
  have zero := split ((section_flow cols x).sub hz) symm small ht J off low J
  have eq : w J 0 = z J 0 := sub_eq_zero.mp zero
  exact (section_init cols x (Fin.last J)).symm.trans (congrArg Complex.im eq)

private theorem pivot (col : Column r 0 z) (small : |r| < 1/4) (ht : 0 ≤ t) :
    1 - 4*|r| ≤ exp t * traceRows z 0 t := by
  apply col.flow.pivot_bound small _ ht
  intro j
  rcases le_or_gt 0 j with h|h
  · simpa only [Int.natAbs_of_nonneg h,Int.natAbs_eq_zero] using col.initial j.natAbs
  have off : z (-j) 0 = 0 := by
    simpa only [Int.natAbs_of_nonneg (neg_nonneg.mpr h.le),if_neg
      (show (-j).natAbs ≠ 0 by omega)] using col.initial (-j).natAbs
  simpa [off,h.ne] using col.symm.reflect (-j)

theorem last_limit (cols : ∀ k, Column r k (u k)) (hr : r ≠ 0)
    (small : |r| < 1/4) (hz : Current z (sineWind r) 1)
    (s : OddSines (fun j => z j 0))
    (top : Tendsto (fun t => exp t * (z 0 t).im) atTop (𝓝 0)) :
    Tendsto (last (fun k => traceRows (u k)) (traceRows z) 0) atTop (𝓝 0) := by
  have lim := top.abs.div_const (1 - 4*|r|)
  rw [abs_zero,zero_div] at lim
  apply squeeze_zero_norm' _ lim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have bound := pivot (cols 0) small ht
  have gap : 0 < 1 - 4*|r| := by linarith
  rw [(frame cols hr small).first (evolves hr hz s) ht,Real.norm_eq_abs,
    ← mul_div_mul_left _ _ (exp_pos t).ne',abs_div,abs_of_pos (gap.trans_le bound)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) gap bound

private theorem zero_of_observations {n : ℕ} {d : Fin n → ℝ} (hr : r ≠ 0) (small : |r| < 1/4)
    (cheap : 3 * minusOne (Late.wind r).shear.val < 1)
    (hz : Current z (sineWind r) 1) (s : OddSines (fun j => z j 0))
    (even : ∀ i : ℕ, z ((2*i:ℕ):ℤ) 0 = 0)
    (high : ∀ j : ℕ, 2*m+1 < j → z j 0 = 0)
    (enough : n = m+1 ∨ n = m ∧ Tendsto (fun t => exp t * (z 0 t).im) atTop (𝓝 0))
    (ord : Monotone d) (pos : ∀ i, 0 < d i)
    (jets : ∀ i k, i ≤ k → d i = d k →
      iteratedDeriv (k.val-i.val) (fun t => (z 0 t).im) (d i) = 0)
    (j : ℤ) : z j 0 = 0 := by
  choose u cols using auxiliary cheap
  let f := last (fun k => traceRows (u k)) (traceRows z)
  have basis := frame cols hr small
  have hv := evolves hr hz s
  have first (i : ℕ) : f (2*i) 0 = 0 := by
    unfold f
    rw [basis.initial hv,traceRows,even,Complex.zero_im]
  have zeros := basis.fit_zeros hv ord pos jets
  have clear (k : ℕ) (hk : k ≤ m) (off : ∀ i : ℕ, 2*k+1 < i → z i 0 = 0) :
      ∀ i : ℕ, 2*k ≤ i → z i 0 = 0 := by
    obtain ⟨t,ht,hit⟩ : ∃ t : ℝ, 0 < t ∧ f (2*k+1) t = 0 := by
      rcases enough with rfl | ⟨rfl,top⟩
      · exact (basis.transfer hv).odd_zero_finite first pos zeros k hk
      exact (basis.transfer hv).odd_zero_with_repeats first
        (last_limit cols hr small hz s top) pos zeros k hk
    unfold f at hit
    rw [last_top cols hr small hz s _ off ht.le] at hit
    intro i hi
    rcases hi.eq_or_lt with rfl|lt
    · exact even k
    rcases (show 2*k+1 ≤ i by omega).eq_or_lt with rfl|gt
    · exact Complex.ext (s.imag _) hit
    exact off _ gt
  have descend (k : ℕ) (hk : k ≤ m) (off : ∀ i : ℕ, 2*k+1 < i → z i 0 = 0) :
      ∀ i : ℕ, z i 0 = 0 := by
    induction k with
    | zero => exact fun i => clear 0 hk off i (by omega)
    | succ k ih => exact ih (by omega) (fun i hi => clear _ hk off i (by omega))
  have all := descend m le_rfl high
  rcases le_total 0 j with hj|hj
  · simpa only [Int.natAbs_of_nonneg hj] using all j.natAbs
  have other : z (-j) 0 = 0 := by
    simpa only [Int.natAbs_of_nonneg (neg_nonneg.mpr hj)] using all (-j).natAbs
  simpa [other] using s.reflect (-j)

/-- A profile with zero leading amplitude and m positive zeros counted
with multiplicity must vanish if it uses only the first m+1 odd modes.
For a block of equal dates i through k, test order k-i at that date. -/
theorem zero_test_with_repeats {d : Fin m → ℝ} (hr : r ≠ 0) (small : |r| < 1/4)
    (cheap : 3 * minusOne (Late.wind r).shear.val < 1)
    (hz : Current z (sineWind r) 1) (s : OddSines (fun j => z j 0))
    (even : ∀ i : ℕ, z ((2*i:ℕ):ℤ) 0 = 0)
    (high : ∀ j : ℕ, 2*m+1 < j → z j 0 = 0)
    (top : Tendsto (fun t => exp t * (z 0 t).im) atTop (𝓝 0))
    (ord : Monotone d) (pos : ∀ i, 0 < d i)
    (jets : ∀ i k, i ≤ k → d i = d k →
      iteratedDeriv (k.val-i.val) (fun t => (z 0 t).im) (d i) = 0)
    (j : ℤ) : z j 0 = 0 := by
  exact zero_of_observations hr small cheap hz s even high (.inr ⟨rfl,top⟩) ord pos jets j

/-- On the first m+1 odd sines, m+1 positive zeros counted with
multiplicity force zero input, whatever the limiting amplitude. -/
theorem zero_test_finite {d : Fin (m+1) → ℝ} (hr : r ≠ 0) (small : |r| < 1/4)
    (cheap : 3 * minusOne (Late.wind r).shear.val < 1)
    (hz : Current z (sineWind r) 1) (s : OddSines (fun j => z j 0))
    (even : ∀ i : ℕ, z ((2*i:ℕ):ℤ) 0 = 0)
    (high : ∀ j : ℕ, 2*m+1 < j → z j 0 = 0)
    (ord : Monotone d) (pos : ∀ i, 0 < d i)
    (jets : ∀ i k, i ≤ k → d i = d k →
      iteratedDeriv (k.val-i.val) (fun t => (z 0 t).im) (d i) = 0)
    (j : ℤ) : z j 0 = 0 := by
  exact zero_of_observations hr small cheap hz s even high (.inl rfl) ord pos jets j

/-- On the first m+1 odd sines a nonzero profile with zero leading
amplitude cannot have m distinct positive zeros of its mean reading. -/
theorem zero_test (hr : r ≠ 0) (small : |r| < 1/4)
    (cheap : 3 * minusOne (Late.wind r).shear.val < 1)
    (hz : Current z (sineWind r) 1) (s : OddSines (fun j => z j 0))
    (even : ∀ i : ℕ, z ((2*i:ℕ):ℤ) 0 = 0)
    (high : ∀ j : ℕ, 2*m+1 < j → z j 0 = 0)
    (top : Tendsto (fun t => exp t * (z 0 t).im) atTop (𝓝 0))
    {d : Fin m → ℝ} (ord : StrictMono d) (pos : ∀ i, 0 < d i)
    (zeros : ∀ i, (z 0 (d i)).im = 0) (j : ℤ) : z j 0 = 0 := by
  apply zero_test_with_repeats hr small cheap hz s even high top ord.monotone pos _ j
  intro i k _ eq
  obtain rfl := ord.injective eq
  simpa using zeros i

end
end APulso.Slice.Exact
