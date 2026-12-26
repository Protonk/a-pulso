import APulso.SineZeros

/-! A single positive clock can supply all m observations by reading
successive derivatives there. -/

namespace APulso.Slice.Exact
open Current Late Filter Real Toromi.GlobalControl
open scoped Topology
noncomputable section

variable {r t : ℝ} {m : ℕ} {z : Field}

/-- At a single positive clock, the value and derivatives through
order m−1 replace m distinct readings in the zero test. -/
theorem confluent_zero_test (hr : r ≠ 0) (small : |r| < 1/4)
    (cheap : 3 * minusOne (Late.wind r).shear.val < 1)
    (hz : Current z (sineWind r) 1) (s : OddSines (fun j => z j 0))
    (even : ∀ i : ℕ, z ((2*i:ℕ):ℤ) 0 = 0)
    (high : ∀ j : ℕ, 2*m+1 < j → z j 0 = 0)
    (top : Tendsto (fun t => exp t * (z 0 t).im) atTop (𝓝 0))
    (ht : 0 < t) (jets : ∀ k < m, iteratedDeriv k (fun s => (z 0 s).im) t = 0)
    (j : ℤ) : z j 0 = 0 :=
  zero_test_with_repeats hr small cheap hz s even high top (d := fun _ => t)
    monotone_const (fun _ => ht) (fun i k _ _ => jets (k.val-i.val) (by omega)) j

end
end APulso.Slice.Exact
