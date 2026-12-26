import APulso.LiveFeedback

/-! A common kick with a component on the measured shear changes
the two extinction dates. We compare terminal fields and discounts separately. -/

namespace APulso.Feedback
open Toromi.SuccessorProcedure Nine
noncomputable section

def tilt (δ ε : ℝ) := addKick (Wave.cosine xMode δ) (kick ε)

variable {s T H δ : ℝ}

private theorem shifted (hs : 0 ≤ s) (sh : s ≤ H) (st : s < T)
    (hd : 0 < (T-s)^2 + δ) (ε : ℝ) :
    ∃ U : ℝ, Live (replay (branch U) ε s) s H ∧ Live (replay (-branch U) ε s) s H ∧
      branch U s = branch T s + δ ∧
      (branch U H = 0 ↔ δ ≤ (H-s)^2 - (T-s)^2) := by
  let U := s + Real.sqrt ((T-s)^2 + δ)
  have su : s < U := lt_add_of_pos_right _ (Real.sqrt_pos.mpr hd)
  obtain ⟨hu,hv,_⟩ := collision U (max U H) (hs.trans_lt su) (le_max_left _ _)
  refine ⟨U,live_replay (Arc.restrict hu hs (le_max_right _ _)) ε,
    live_replay (Arc.restrict hv hs (le_max_right _ _)) ε,?_,?_⟩
  · rw [branch,branch,max_eq_right (sub_nonneg.mpr su.le),max_eq_right (sub_nonneg.mpr st.le)]
    unfold U
    rw [add_sub_cancel_left,Real.sq_sqrt hd.le]
  · rw [branch,sq_eq_zero_iff,max_eq_left_iff,sub_nonpos]
    unfold U
    rw [← le_sub_iff_add_le',Real.sqrt_le_iff,and_iff_right (sub_nonneg.mpr sh)]
    constructor <;> intro h <;> linarith

private theorem start {a b : ℝ → ℝ} (hab : a s = b s + δ) (ε : ℝ) :
    replay a ε s s = addKick (ux b s) (tilt δ ε) := by
  rw [replay_start]
  apply Subtype.ext
  change (ux a s).val + (kick ε).val =
    (ux b s).val + ((Wave.cosine xMode δ).val + (kick ε).val)
  rw [ux,ux,hab,Wave.cosine_scaled _ (b s + δ),Wave.cosine_scaled _ (b s),
    Wave.cosine_scaled _ δ,add_smul,add_assoc]

/-- For any horizontal amplitude, a small nonzero tilt separates the two
branches at T. A later horizon has an exact interval of silent tilts. -/
theorem live_tilt (hs : 0 ≤ s) (st : s < T) (sh : s ≤ H) (hd : |δ| < (T-s)^2) (ε : ℝ) :
    ∃ u v : ℝ → State, Live u s H ∧ Live v s H ∧
      u s = addKick (ux (branch T) s) (tilt δ ε) ∧
      v s = addKick (ux (-branch T) s) (tilt δ ε) ∧
      (u H = v H ↔ |δ| ≤ (H-s)^2 - (T-s)^2) := by
  obtain ⟨lo,hi⟩ := abs_lt.mp hd
  obtain ⟨U,hu,_,us,uh⟩ := shifted (δ := δ) hs sh st (by linarith) ε
  obtain ⟨V,_,hv,vs,vh⟩ := shifted (δ := -δ) hs sh st (by linarith) ε
  refine ⟨_,_,hu,hv,start us ε,start (by rw [Pi.neg_apply,Pi.neg_apply,vs]; ring) ε,?_⟩
  rw [abs_le',← uh,← vh]
  constructor
  · intro eq
    have h := congrArg amplitude eq
    rw [amplitude_replay,amplitude_replay,Pi.neg_apply] at h
    have pu : 0 ≤ branch U H := sq_nonneg _
    have pv : 0 ≤ branch V H := sq_nonneg _
    constructor <;> linarith
  · rintro ⟨p,q⟩
    rw [replay_only_carrier _ _ _ _ p,replay_only_carrier _ _ _ _ (by rw [Pi.neg_apply,q,neg_zero])]

/-- The same criterion applies to any supplied regular replays. -/
theorem Live.tilt_iff {u v : ℝ → State} {ε : ℝ} (hu : Live u s H) (hv : Live v s H)
    (hs : 0 ≤ s) (st : s < T) (sh : s ≤ H) (hd : |δ| < (T-s)^2)
    (us : u s = addKick (ux (branch T) s) (tilt δ ε))
    (vs : v s = addKick (ux (-branch T) s) (tilt δ ε)) :
    u H = v H ↔ |δ| ≤ (H-s)^2 - (T-s)^2 := by
  obtain ⟨_,_,hp,hq,ps,qs,eq⟩ := live_tilt hs st sh hd ε
  rw [hu.unique hp (us.trans ps.symm) (Set.right_mem_Icc.mpr sh),
    hv.unique hq (vs.trans qs.symm) (Set.right_mem_Icc.mpr sh)]
  exact eq

open Toromi Toromi.Lifetime Toromi.Sobolev Toromi.PeriodicStability Toromi.GlobalControl Set

/-- The two modes have disjoint Fourier supports. -/
theorem wiener_replay (a : ℝ → ℝ) (ε s x : ℝ) :
    wiener (replay a ε s x).val = |a x| + |speed ε s x| := by
  have sum (v : State) : Summable (fun k => ‖v.val k‖) :=
    (summable_masses v.property.1.1
      (lower_order v.property.1.1 (by decide : 3 ≤ 5) v.property.2)).2.1
  have add : wiener (replay a ε s x).val =
      wiener (ux a x).val + wiener (carrier ε s x).val := by
    rw [wiener,wiener,wiener,← (sum _).tsum_add (sum _)]
    apply tsum_congr
    intro k
    change ‖(ux a x).val k + (carrier ε s x).val k‖ = _
    by_cases hx : k ∈ ({xMode.k, -xMode.k} : Finset Lattice)
    · have off : (carrier ε s x).val k = 0 := by
        apply Wave.rows_off
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl <;> decide
      simp [off]
    have off : (ux a x).val k = 0 := Wave.rows_off _ _ hx
    simp [off]
  rw [add,ux,carrier,kick,Wave.cosine_wiener,Wave.cosine_wiener,xNorm,hNorm]
  ring

/-- Strict order at the kick persists as a strict discount gap even
after both branches have become zero. -/
theorem branch_weight_lt {U V : ℝ} (sh : s < H) (order : branch U s < branch V s) (ε : ℝ) :
    arcWeight (replay (branch V) ε s) s H < arcWeight (replay (branch U) ε s) s H := by
  have mono (x : ℝ) : Monotone (fun t => branch t x) := by
    intro i j h
    exact pow_le_pow_left₀ (le_max_left _ _)
      (max_le_max le_rfl (show i - x ≤ j - x by linarith)) 2
  have uv := lt_of_not_ge (fun h => order.not_ge (mono s h))
  have value (t x : ℝ) : wiener (replay (branch t) ε s x).val =
      branch t x + |speed ε s x| := by
    rw [wiener_replay,abs_of_nonneg (show 0 ≤ branch t x from sq_nonneg _)]
  let f (t x : ℝ) := (branch t x + |speed ε s x|)^2
  have cf (t : ℝ) : ContinuousOn (f t) (Icc s H) := by unfold f branch speed; fun_prop
  simp only [arcWeight,value,Real.exp_lt_exp,neg_lt_neg_iff]
  change (∫ x in s..H, f U x) < ∫ x in s..H, f V x
  rw [← sub_pos,← intervalIntegral.integral_sub ((cf V).intervalIntegrable_of_Icc sh.le)
    ((cf U).intervalIntegrable_of_Icc sh.le)]
  have pos (t x : ℝ) : 0 ≤ branch t x + |speed ε s x| := add_nonneg (sq_nonneg _) (abs_nonneg _)
  apply intervalIntegral.integral_pos sh ((cf V).sub (cf U))
  · exact fun x _ => sub_nonneg.mpr ((sq_le_sq₀ (pos U x) (pos V x)).mpr
      (add_le_add_left (mono x uv.le) _))
  exact ⟨s,left_mem_Icc.mpr sh.le,sub_pos.mpr
    ((sq_lt_sq₀ (pos U s) (pos V s)).mpr (add_lt_add_left order _))⟩

private theorem weight_eq {u v : ℝ → State} (hu : Live u s H) (hv : Live v s H)
    (sh : s ≤ H) (start : u s = v s) : arcWeight u s H = arcWeight v s H := by
  unfold arcWeight
  congr 2
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le sh]
  exact fun _ hx => congrArg (fun y : State => wiener y.val ^ 2) (hu.unique hv start hx)

/-- The discount distinguishes the two branches under every nonzero
small tilt, however long the controller continues before the reading. -/
theorem Live.tilt_weight_iff {u v : ℝ → State} {ε : ℝ} (hu : Live u s H) (hv : Live v s H)
    (hs : 0 ≤ s) (st : s < T) (sh : s < H) (hd : |δ| < (T-s)^2)
    (us : u s = addKick (ux (branch T) s) (tilt δ ε))
    (vs : v s = addKick (ux (-branch T) s) (tilt δ ε)) :
    arcWeight u s H = arcWeight v s H ↔ δ = 0 := by
  obtain ⟨lo,hi⟩ := abs_lt.mp hd
  obtain ⟨U,hp,hn,ps,_⟩ := shifted (δ := δ) hs sh.le st (by linarith) ε
  rw [weight_eq hu hp sh.le (us.trans (start ps ε).symm)]
  constructor
  · obtain ⟨V,_,hq,qs,_⟩ := shifted (δ := -δ) hs sh.le st (by linarith) ε
    have eq : (-branch V) s = (-branch T) s + δ := by rw [Pi.neg_apply,Pi.neg_apply,qs]; ring
    rw [weight_eq hv hq sh.le (vs.trans (start eq ε).symm),← replay_weight]
    intro e
    rcases lt_trichotomy δ 0 with neg|zero|pos
    · exact ((branch_weight_lt (U := U) (V := V) sh (by linarith) ε).ne e.symm).elim
    · exact zero
    exact ((branch_weight_lt (U := V) (V := U) sh (by linarith) ε).ne e).elim
  · intro zero
    have eq : (-branch U) s = (-branch T) s + δ := by simp [ps,zero]
    exact (replay_weight _ _ _ _).trans (weight_eq hv hn sh.le (vs.trans (start eq ε).symm)).symm

end
end APulso.Feedback
