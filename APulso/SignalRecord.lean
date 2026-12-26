import APulso.SignalReturn

/-! Even the two complex terminal readings, together with the direct
response of the original x-wave, do not recover the edited fresh G. -/

namespace APulso.Nine
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure DrivenRows
open scoped Topology
noncomputable section

/-- Isolate the original vertical cosine in x, then compute the direct
heat response per unit kick. The parallel background has no such wave. -/
def xResponse (u : ℝ → State) :=
  response 2 (1/2) 1 (input (fun t => 2 * (row (u t) 0).re) (1/2))

theorem xResponse_x (a : ℝ → ℝ) :
    xResponse (ux a) = response 2 (1/2) 1 (input a (1/2)) := by
  have eq : (fun t => 2 * (row (ux a t) 0).re) = a := by
    funext t
    simp [x_row]
    ring
  rw [xResponse,eq]

theorem xResponse_y (a : ℝ → ℝ) : xResponse (uy a) = 0 := by
  have zero (t : ℝ) : row (uy a t) 0 = 0 := by
    simp [row,uy,Wave.cosine,Wave.harmonic,Wave.rows,yMode,key]
  simp [xResponse,zero,response,input]

/-- Allow the reader the record, the direct response and both actual
driven rows at H. Even with a prescribed kick and positive replies
there is no exact reader on the strict-budget runs from rest. -/
theorem no_reader_with_rows :
    ∀ᶠ ε in 𝓝[≠] (0:ℝ), ¬ ∃ read : Record → ℝ → ℂ → ℂ → ℝ,
      ∀ u g v : ℝ → State, Continuous (fun t => hilbert5 (g t)) → (u 0).val = 0 →
      3 * ((∫ t in (0:ℝ)..1, minusOne (g t).val) + |ε|) < 1 →
      Arc u (fun t => (g t).val) 0 1 →
      v (1/2) = addKick (u (1/2)) (kick ε) → Arc v (fun t => (g t).val) (1/2) 1 →
      0 < observable (v 1) →
      read (record u g) (xResponse u) (row (v 1) 1) (row (v 1) (-1)) = observable (v 1) := by
  obtain ⟨_,_,examples⟩ := simultaneous_return
  filter_upwards [examples] with ε examplePair
  obtain ⟨p,q,_,h⟩ := examplePair
  rintro ⟨read,correct⟩
  have pair := h.comparison
  obtain ⟨v,w,jx,hx,jy,hy,_,_,finish,witness,_,pos,lt,_⟩ := pair.replay
  have rx := correct _ _ v pair.continuous_x pair.start.1 (by
    simpa only [ux,Wave.cosine_size,xLength,xNorm,inv_one,one_mul,mul_one] using h.budget)
    pair.original_x jx hx pos
  have ry := correct _ _ w pair.continuous_y pair.start.2 (by
    simpa only [uy,Wave.cosine_size,yLength,yNorm,inv_one,one_mul,mul_one] using h.budget)
    pair.original_y jy hy (pos.trans lt)
  rw [h.matched,xResponse_x,h.direct_zero,witness.driven.1,witness.driven.2] at rx
  have zero (i : ℤ) : row (w 1) i = 0 := by rw [finish,row_carrier]
  rw [xResponse_y,zero,zero] at ry
  exact lt.ne (rx.symm.trans ry)

end
end APulso.Nine
