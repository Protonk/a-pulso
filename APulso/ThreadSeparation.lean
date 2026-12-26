import APulso.Nine
import APulso.VerticalReplay
import APulso.ThreadRows
import APulso.ThreadProfile

/-! At the filmed kick size, the original background profile need only
keep one sign during the replay. Vertical scaling certifies arrival.
One signed Fourier coefficient detects a surviving vertical field. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set
noncomputable section

namespace Nine

variable {a a' : ℝ → ℝ} {s H : ℝ} {v : ℝ → State}

/-- A single physical coefficient at (1,0,0) sees the change.
The original vertical wave may still be moving at the horizon. -/
theorem four_center (da : ∀ t, HasDerivAt a (a' t) t)
    (st : s < H) (short : 19*(H-s)^2 < 8)
    (pos : ∀ t ∈ Icc s H, 0 ≤ a t) (hit : ∃ t ∈ Ico s H, 0 < a t)
    (hv : Transverse a (a'+a) s H 4 v) :
    (row (v H) 0).re < a H / 2 := by
  have rows := change_system (x_arc a a' da s H) hv.path hv.jump (by norm_num)
  have neg := rows.four_negative st short pos hit
  norm_num [change,x_row,Complex.div_re,Complex.normSq_apply] at neg
  linarith

/-- A wave returning to rest leaves a negative central coefficient. -/
theorem four_survives (da : ∀ t, HasDerivAt a (a' t) t)
    (hH : a H = 0) (st : s < H) (short : 19*(H-s)^2 < 8)
    (pos : ∀ t ∈ Icc s H, 0 ≤ a t) (hit : ∃ t ∈ Ico s H, 0 < a t)
    (hv : Transverse a (a'+a) s H 4 v) :
    ∃ m : ℤ, row (v H) m ≠ 0 := by
  refine ⟨0,fun eq => ?_⟩
  have neg := four_center da st short pos hit hv
  simp [eq,hH] at neg

private theorem half_window (st : s < H) (short : H-s ≤ 1/2) : 19*(H-s)^2 < 8 := by
  linarith [pow_le_pow_left₀ (sub_nonneg.mpr st.le) short 2]

/-- Every transverse replay has a nonzero terminal vertical row. -/
theorem four_hit (da : ∀ t, HasDerivAt a (a' t) t)
    (hH : a H = 0) (st : s < H) (short : H-s ≤ 1/2)
    (pos : ∀ t ∈ Icc s H, 0 ≤ a t) (hit : ∃ t ∈ Ico s H, 0 < a t)
    (hv : Transverse a (a'+a) s H 4 v) :
    ∃ m : ℤ, row (v H) m ≠ 0 :=
  four_survives da hH st (half_window st short) pos hit hv

/-- A fixed kick of four separates the two orientations for every
returning excursion with a nonnegative nonzero short suffix. -/
theorem rotate_four_window (da : ∀ t, HasDerivAt a (a' t) t) (ca' : Continuous a')
    (h0 : a 0 = 0) (hH : a H = 0) (_hs : 0 ≤ s) (st : s < H) (short : 19*(H-s)^2 < 8)
    (pos : ∀ t ∈ Icc s H, 0 ≤ a t) (hit : ∃ t ∈ Ico s H, 0 < a t) :
    Separation a (a'+a) s H 4 (fun v => ∃ m : ℤ, row (v H) m ≠ 0) := by
  refine ⟨rest h0,rest hH,x_force a a' da ca',y_force a a' da ca',
    x_arc a a' da 0 H,y_arc a a' da 0 H,?_,same_action a 0,same_G a,?_⟩
  · intro t
    rw [ux,uy,Wave.cosine_size,Wave.cosine_size,xLength,yLength,xNorm,yNorm]
  obtain ⟨v,hv,global⟩ := transverse_all a a' da ca' st.le 4
  let w t := addKick (uy a t) (carrier 4 s t)
  have finish : w H = carrier 4 s H := by
    apply Subtype.ext
    change (uy a H).val + _ = _
    rw [(rest hH).2,zero_add]
  have witness := four_survives da hH st short pos hit hv
  have vertical := vertical_replay hv.path hv.jump
  refine ⟨v,w,hv.jump,hv.path,by unfold w; rw [carrier_start],
    parallel a a' da 4 s H (carrier_arc 4 s H),vertical,rfl,finish,witness,?_,global,?_,?_⟩
  · rw [finish]; exact test_kick _
  · rw [finish,carrier]
    apply observable_lt_of_planar (by rw [kick_G]; exact Real.exp_pos _)
      (kick_plane _) (kick_flat _) (vertical H (right_mem_Icc.mpr st.le))
    intro eq
    obtain ⟨m,ne⟩ := witness
    apply ne
    rw [eq,row,kick_flat]
  · rw [finish]; exact kick_G _

theorem rotate_four (da : ∀ t, HasDerivAt a (a' t) t) (ca' : Continuous a')
    (h0 : a 0 = 0) (hH : a H = 0) (hs : 0 ≤ s) (st : s < H) (short : H-s ≤ 1/2)
    (pos : ∀ t ∈ Icc s H, 0 ≤ a t) (hit : ∃ t ∈ Ico s H, 0 < a t) :
    Separation a (a'+a) s H 4 (fun v => ∃ m : ℤ, row (v H) m ≠ 0) :=
  rotate_four_window da ca' h0 hH hs st (half_window st short) pos hit

end Nine

namespace Thread
open Nine

/-- The two threads shown on the page, with their original clocks,
actual replay size and strictly ordered fresh readings. -/
theorem separation :
    Separation a (a'+a) (1/2) 1 4 (fun v => ∃ m : ℤ, row (v 1) m ≠ 0) :=
  rotate_four a_deriv a'_cont a_zero a_one (by norm_num) (by norm_num) (by norm_num)
    a_nonneg ⟨3/4,by norm_num,a_pos _ (by norm_num)⟩

/-- Starting a new clock at the horizon, the gold shear has action 8/e. -/
theorem gold_reading : observable (carrier 4 (1/2) 1) = Real.exp (-8 / Real.exp 1) := by
  rw [carrier,kick_G,speed,mul_pow,←Real.exp_nat_mul]
  norm_num
  rw [Real.exp_neg]
  ring

end Thread
end
end APulso
