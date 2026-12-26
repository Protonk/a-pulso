import APulso.Nine
import APulso.VerticalReplay
import APulso.ThreadRows
import APulso.ThreadProfile

/-! At the filmed kick size, the original background profile need only
keep one sign during the replay. Vertical scaling certifies arrival.
Two central Fourier observations detect a surviving vertical field. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set
noncomputable section

namespace Nine

variable {a a' : ℝ → ℝ} {s H : ℝ} {v : ℝ → State}

/-- Every transverse replay has a nonzero terminal vertical row. -/
theorem four_hit (da : ∀ t, HasDerivAt a (a' t) t)
    (hH : a H = 0) (st : s < H) (short : H-s ≤ 1/2)
    (pos : ∀ t ∈ Icc s H, 0 ≤ a t) (hit : ∃ t ∈ Ico s H, 0 < a t)
    (hv : Transverse a (a'+a) s H 4 v) :
    ∃ m : ℤ, row (v H) m ≠ 0 := by
  have rows := change_system (x_arc a a' da s H) hv.path hv.jump (by norm_num)
  have witness := rows.four_detect st short pos hit
  by_contra! quiet
  have z (m : ℤ) : change v a 4 m H = 0 := by
    simp [change,quiet,x_row,hH]
  simp [z] at witness

/-- A fixed kick of four separates the two orientations for every
returning excursion with a nonnegative nonzero short suffix. -/
theorem rotate_four (da : ∀ t, HasDerivAt a (a' t) t) (ca' : Continuous a')
    (h0 : a 0 = 0) (hH : a H = 0) (_hs : 0 ≤ s) (st : s < H) (short : H-s ≤ 1/2)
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
  have witness := four_hit da hH st short pos hit hv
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
