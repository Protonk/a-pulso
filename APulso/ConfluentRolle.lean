import APulso.RowRolle
import APulso.RowMatch
import APulso.RowJets

/-! Convert derivatives at repeated dates to the zero rows needed by
Rolle's theorem. No higher derivatives of the fitted coefficients
are required. -/

namespace APulso.Slice.Exact
noncomputable section

variable {r : ℝ} {m : ℕ} {d : Fin m → ℝ}

/-- Vanishing derivatives of the measured row imply consecutive zero
rows of the fit. We need only the values of those fits at the date. -/
theorem Frame.fit_zeros {U : Columns} {v : Trace} {hr : r ≠ 0}
    (basis : Frame (rates hr) U) (hv : Evolves (rates hr) v)
    (ord : Monotone d) (pos : ∀ i, 0 < d i)
    (jets : ∀ i k, i ≤ k → d i = d k → iteratedDeriv (k.val-i.val) (v 0) (d i) = 0) :
    RowZeros (last U v) 0 d := by
  refine ⟨ord,fun i k ik eq => ?_⟩
  have block (p : ℕ) (hp : p < k.val-i.val+1) : iteratedDeriv p (v 0) (d i) = 0 := by
    let l : Fin m := ⟨i.val+p,by omega⟩
    have il : i ≤ l := Nat.le_add_right _ _
    have lk : l ≤ k := by change i.val+p ≤ k.val; omega
    have same : d i = d l := le_antisymm (ord il) ((ord lk).trans_eq eq.symm)
    simpa [l] using jets i l il same
  rw [zero_add]
  apply basis.fits hv _ (pos i).le (fun _ => 0)
  intro l
  rw [hv.rows_of_jets (pos i) block l.val l.isLt]
  simp

end
end APulso.Slice.Exact
