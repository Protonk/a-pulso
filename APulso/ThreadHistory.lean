import APulso.ThreadPrefix
import APulso.ThreadWindow
import APulso.TracerPair
import APulso.EraseReturn

/-! What a movie of vertical speeds determines about material positions.
We allow different signed velocity profiles before and after the push.
The initial line is at height zero and the push is at one half. -/

namespace APulso.Thread
open Nine Toromi Toromi.SuccessorProcedure Toromi.TorusSeries Real Set
noncomputable section

variable {T : ℝ} {b c b' g k : ℝ → ℝ} {v w : ℝ → State} {S : Set ℝ}

/-- If initial heights are free, two continuous, opposite assignments
can agree at every observed label for all time. The same velocity field
carries both. This does not prescribe an earlier original drive. -/
theorem free_heights (v : ℝ → State) (miss : ¬ Covers S) :
    ∃ z : ℝ → ℝ, Continuous z ∧ (∀ r, z (π-r) = -z r) ∧
      z (-π/2) = 0 ∧ z (3*π/2) = 0 ∧
      (∀ r ∈ S, ∀ t, tracer v (z r) r t = tracer v 0 r t) ∧
      ∃ r ∈ Icc (-π/2) (3*π/2), ∀ t, tracer v (z r) r t 2 ≠ tracer v 0 r t 2 := by
  obtain ⟨z,cz,opp,zero,ne⟩ := invisible_with_endpoints miss
  refine ⟨z,cz,opp,zero (Or.inr (by simp)),zero (Or.inr (by simp)),?_,?_⟩
  · intro r hr t
    have e : z r = 0 := zero (Or.inl hr)
    rw [e]
  · obtain ⟨r,hr,nz⟩ := Set.not_subset.mp (show ¬ Icc (-π/2) (3*π/2) ⊆ {x | z x = 0}
      from fun h => ne fun _ hx => h hx)
    refine ⟨r,hr,fun t h => nz ?_⟩
    exact add_right_cancel (show z r + (∫ u in (1/2:ℝ)..t, rise v r u) =
      0 + (∫ u in (1/2:ℝ)..t, rise v r u) from h)

/-- The movie from the push onward. The starting height comes from
the original diagonal followed since time zero. -/
def movie (b : ℝ → ℝ) (v : ℝ → State) (r t : ℝ) : Point :=
  tracer v (Erase.displacement b (1/2) * cos r) r t

theorem movie_at_push (b : ℝ → ℝ) (v : ℝ → State) (r : ℝ) :
    movie b v r (1/2) = Erase.diagonal b r (1/2) := by
  simp [movie, tracer, horizontal, Erase.diagonal]

theorem movie_follows (hv : Transverse b g (1/2) T 4 v)
    (r t : ℝ) (ht : t ∈ Icc (1/2:ℝ) T) (j : Fin 3) :
    HasDerivWithinAt (fun u => movie b v r u j) (velocity (v t).val j (movie b v r t)).re
      (Icc (1/2:ℝ) T) t :=
  tracer_follows hv _ r t ht j

theorem movie_blue (v : ℝ → State) : movie a v = blue v := by
  funext r t
  have e : Erase.displacement a (1/2) = P (1/2) := by
    rw [Erase.displacement, displacement, P_zero, sub_zero]
  rw [movie, e]
  rfl

theorem movie_height (b : ℝ → ℝ) (v : ℝ → State) (r t : ℝ) :
    movie b v r t 2 = Erase.displacement b (1/2) * cos r + ∫ u in (1/2:ℝ)..t, rise v r u :=
  rfl

theorem movie_mirror (hv : Transverse b g (1/2) T 4 v)
    (r t : ℝ) (ht : t ∈ Icc (1/2:ℝ) T) :
    movie b v (π-r) t 2 = -movie b v r t 2 := by
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm]
  exact (tracer_pair hv (Erase.displacement b (1/2)*cos r)
    (Erase.displacement b (1/2)*cos (π-r)) r t ht).trans (by rw [cos_pi_sub]; ring)

theorem movie_cont (hv : Transverse b g (1/2) T 4 v)
    {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) T) : Continuous (fun r => movie b v r t 2) :=
  (continuous_const.mul continuous_cos).add (rise_integral_cont hv ht)

/-- A frame of heights on any covering set determines the whole frame,
even in a comparison of two different drives. -/
theorem Covers.frame (cover : Covers S)
    (hv : Transverse b g (1/2) T 4 v) (hw : Transverse c k (1/2) T 4 w)
    {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) T)
    (seen : ∀ r ∈ S, movie b v r t 2 = movie c w r t 2) :
    ∀ r ∈ Icc (-π/2) (3*π/2), movie b v r t = movie c w r t := by
  have z := cover.determine (movie_cont hv ht) (movie_cont hw ht)
    (fun r => movie_mirror hv r t ht) (fun r => movie_mirror hw r t ht)
    (fun _ hr => seen _ hr)
  intro r hr
  ext j
  fin_cases j
  · rfl
  · rfl
  · exact z hr

/-- Observe speeds at the selected labels over the entire attained interval. -/
def SameSpeeds (S : Set ℝ) (T : ℝ) (v w : ℝ → State) : Prop :=
  ∀ r ∈ S, EqOn (rise v r) (rise w r) (Icc (1/2) T)

theorem Covers.speeds (cover : Covers S)
    (hv : Transverse b g (1/2) T 4 v) (hw : Transverse c k (1/2) T 4 w)
    (seen : SameSpeeds S T v w) :
    SameSpeeds (Icc (-π/2) (3*π/2)) T v w := by
  intro r hr t ht
  exact cover.determine (rise_label_cont v t) (rise_label_cont w t)
    (fun x => rise_mirror hv x t ht) (fun x => rise_mirror hw x t ht)
    (fun x hx => seen x hx ht) hr

/-- The entire uncertainty is a single time-independent cosine. -/
theorem Covers.height_gap (cover : Covers S)
    (hv : Transverse b g (1/2) T 4 v) (hw : Transverse c k (1/2) T 4 w)
    (seen : SameSpeeds S T v w)
    {r t : ℝ} (hr : r ∈ Icc (-π/2) (3*π/2)) (ht : t ∈ Icc (1/2:ℝ) T) :
    movie b v r t 2 - movie c w r t 2 =
      (Erase.displacement b (1/2) - Erase.displacement c (1/2)) * cos r := by
  have e : (∫ u in (1/2:ℝ)..t, rise v r u) = ∫ u in (1/2:ℝ)..t, rise w r u := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun u hu => cover.speeds hv hw seen r hr ⟨hu.1,hu.2.trans ht.2⟩
  rw [movie_height, movie_height, e, sub_mul, add_sub_add_right_eq_sub]

/-- Any prescribed coefficient of this discrepancy occurs with exactly
the same post-push velocity field, initial velocity and subsequent force. -/
theorem shift_movie (db : ∀ t, HasDerivAt b (b' t) t) (cb : Continuous b')
    (hv : Transverse b (b'+b) (1/2) T 4 v) (L : ℝ) :
    ∃ c c' : ℝ → ℝ, (∀ t, HasDerivAt c (c' t) t) ∧ Continuous c' ∧
      c 0 = b 0 ∧ c' 0 = b' 0 ∧
      (∀ t, 1/2 ≤ t → c t = b t ∧ (c'+c) t = (b'+b) t) ∧
      Transverse c (c'+c) (1/2) T 4 v ∧
      ∀ r, ∀ t ∈ Icc (1/2:ℝ) T, movie c v r t 2 - movie b v r t 2 = L * cos r := by
  obtain ⟨c,c',dc,cc,init,slope,future,mass,hw⟩ := shift_prefix db cb hv L
  refine ⟨c,c',dc,cc,init,slope,fun t ht => ⟨(future t ht).1,(future t ht).2.2⟩,hw,?_⟩
  intro r t _
  rw [movie_height, movie_height, Erase.displacement, mass, Erase.displacement]
  ring

/-- An exact criterion for a height measurement to complete a speed
record. The label of the measurement need not belong to the observed set. -/
theorem Covers.one_height_iff (cover : Covers S)
    (db : ∀ t, HasDerivAt b (b' t) t) (cb : Continuous b')
    (hv : Transverse b (b'+b) (1/2) T 4 v)
    {q τ : ℝ} (hq : q ∈ Icc (-π/2) (3*π/2)) (hτ : τ ∈ Icc (1/2:ℝ) T) :
    (∀ (c c' : ℝ → ℝ) (w : ℝ → State), (∀ t, HasDerivAt c (c' t) t) → Continuous c' →
      Transverse c (c'+c) (1/2) T 4 w → SameSpeeds S T v w →
      movie b v q τ 2 = movie c w q τ 2 →
      ∀ r ∈ Icc (-π/2) (3*π/2), ∀ t ∈ Icc (1/2:ℝ) T, movie b v r t = movie c w r t) ↔
    cos q ≠ 0 := by
  constructor
  · intro unique zero
    obtain ⟨c,c',dc,cc,_,_,_,hw,gap⟩ := shift_movie db cb hv 1
    have eq : movie b v q τ 2 = movie c v q τ 2 := by
      have h := gap q τ hτ
      rw [zero,mul_zero] at h
      exact (sub_eq_zero.mp h).symm
    have h := unique c c' v dc cc hw (fun _ _ _ _ => rfl) eq 0
      ⟨by linarith [pi_pos],by linarith [pi_pos]⟩ τ hτ
    have ne := gap 0 τ hτ
    rw [h,sub_self,cos_zero,one_mul] at ne
    exact zero_ne_one ne
  intro good c c' w _ _ hw seen same r hr t ht
  have diff := cover.height_gap hv hw seen hq hτ
  rw [same,sub_self] at diff
  have z := cover.height_gap hv hw seen hr ht
  rw [(mul_eq_zero.mp diff.symm).resolve_right good, zero_mul] at z
  ext j
  fin_cases j
  · rfl
  · rfl
  · exact sub_eq_zero.mp z

/-- Use the speed record extended by reflection and continuity. The
single height z is measured at label q and clock τ on the real lift. -/
def readHeight (U : ℝ → ℝ → ℝ) (q τ z r t : ℝ) : ℝ :=
  (z - ∫ u in (1/2:ℝ)..τ, U q u) / cos q * cos r + ∫ u in (1/2:ℝ)..t, U r u

/-- With exact speeds the height error is independent of both clocks. -/
theorem readHeight_error (b : ℝ → ℝ) (v : ℝ → State) {q : ℝ} (good : cos q ≠ 0)
    (τ δ r t : ℝ) :
    readHeight (rise v) q τ (movie b v q τ 2 + δ) r t - movie b v r t 2 =
      δ / cos q * cos r := by
  rw [readHeight,movie_height,movie_height]
  field_simp
  ring

/-- The uniform bound is attained at label zero in every frame. -/
theorem readHeight_max (b : ℝ → ℝ) (v : ℝ → State) {q : ℝ} (good : cos q ≠ 0)
    (τ δ t : ℝ) :
    IsGreatest ((fun r => |readHeight (rise v) q τ (movie b v q τ 2 + δ) r t -
      movie b v r t 2|) '' Icc (-π/2) (3*π/2)) (|δ| / |cos q|) := by
  constructor
  · refine ⟨0,⟨by linarith [pi_pos],by linarith [pi_pos]⟩,?_⟩
    simp only [readHeight_error b v good,cos_zero,mul_one,abs_div]
  rintro _ ⟨r,_,rfl⟩
  simp only [readHeight_error b v good,abs_mul,abs_div]
  exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one r)

end
end APulso.Thread
