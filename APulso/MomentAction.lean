import APulso.InteriorMoment
import APulso.Drift

/-! Increasing the number of zero derivatives does not require a
concentration of action. Both action profiles can approach one fixed
profile uniformly, including during the continuously forced past. -/

namespace APulso.Slice
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set Filter
noncomputable section

variable {x y : State} {u g : ℝ → State} {m : ℕ} {T H r h t ε : ℝ}

private theorem coast_cost (fx : 1/2 ≤ observable x) (fy : 1/2 ≤ observable y)
    (ht : 0 ≤ t) :
    |flowAction x t - flowAction y t| ≤ 6 * minusOne (x.val - y.val) := by
  have tx := (exactWeight x).global_of_pos (lt_of_lt_of_le (by norm_num) fx) t ht
  have ty := (exactWeight y).global_of_pos (lt_of_lt_of_le (by norm_num) fy) t ht
  have a : 1/2 ≤ Real.exp (-flowAction x t) := fx.trans (G_le_prefix _ tx)
  have b : 1/2 ≤ Real.exp (-flowAction y t) := fy.trans (G_le_prefix _ ty)
  have lo := (Arc.of_coast tx).weight_lower (Arc.of_coast ty) ht
  have hi := (Arc.of_coast ty).weight_lower (Arc.of_coast tx) ht
  rw [PeriodicIVP.flow.initial,PeriodicIVP.flow.initial,minusOne_sub_rev] at lo
  rw [PeriodicIVP.flow.initial,PeriodicIVP.flow.initial] at hi
  change Real.exp (-flowAction x t) - _ ≤ Real.exp (-flowAction y t) at lo
  change Real.exp (-flowAction y t) - _ ≤ Real.exp (-flowAction x t) at hi
  have diff : |Real.exp (-flowAction x t) - Real.exp (-flowAction y t)| ≤
      3 * minusOne (x.val - y.val) :=
    abs_sub_le_iff.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  have log := History.log_gap (by norm_num) a b
  rw [Real.log_exp,Real.log_exp,neg_sub_neg,abs_sub_comm] at log
  linarith only [diff,log]

theorem FixedWave.action_gap (p : FixedWave m r h x y)
    (near : minusOne (x.val - (reference r r).val) < ε) (ht : 0 ≤ t) :
    |flowAction x t - flowAction (reference r r) t| ≤ 6*ε := by
  have floor : 1/2 ≤ observable x := le_trans
    (by linarith only [p.size,p.scale.2]) (terminal_floor _)
  exact (coast_cost floor (reference_floor p.scale.1 p.scale.2) ht).trans
    (by gcongr)

private theorem density {f : ℝ → Coeffs} (hu : Arc u f 0 T) :
    ContinuousOn (fun s => wiener (u s).val) (Icc 0 T) :=
  (path_masses hu.regular (fun s _ => (u s).property.1.1) (fun _ _ _ => rfl)).2.1

private theorem action_cont {f : ℝ → Coeffs} (hu : Arc u f 0 T) (hT : 0 ≤ T) :
    ContinuousOn (arcAction u) (Icc 0 T) := by
  have cw := (pathWeight_regular hT (density hu)).1
  apply (cw.log (fun t _ => (pathWeight_pos _ t).ne')).neg.congr
  intro t _
  simp [arcAction,pathWeight]

/-- The coasting clock stops at zero when we look into the past. -/
def baseline (r H t : ℝ) : ℝ := flowAction (reference r r) (max (t-H) 0)

theorem Moment.action_gap (q : Moment m r H x u g) (pos : 0 < H)
    (spent : arcAction u H ≤ ε)
    (near : ∀ τ, 0 ≤ τ → |flowAction x τ - flowAction (reference r r) τ| ≤ 6*ε)
    (ht : 0 ≤ t) : |arcAction u t - baseline r H t| ≤ 7 * ε := by
  have nn (s) (hs : 0 ≤ s) : 0 ≤ arcAction u s :=
    intervalIntegral.integral_nonneg hs (fun _ _ => sq_nonneg _)
  rcases le_total t H with pre|post
  · have upper : arcAction u t ≤ arcAction u H :=
      intervalIntegral.integral_mono_interval le_rfl ht pre
        (Eventually.of_forall (fun _ => sq_nonneg _))
        (((density (q.regular H le_rfl)).pow 2).intervalIntegrable_of_Icc pos.le)
    rw [baseline,max_eq_right (sub_nonpos.mpr pre),
      show flowAction (reference r r) 0 = 0 from (flowPrefix _).action_zero,
      sub_zero,abs_of_nonneg (nn t ht)]
    linarith only [upper,spent,nn t ht]
  have c : ContinuousOn (fun s => wiener (u s).val ^ 2) (Icc 0 t) :=
    (density (q.regular t post)).pow 2
  have split : arcAction u t = arcAction u H + flowAction x (t-H) := by
    rw [arcAction,← intervalIntegral.integral_add_adjacent_intervals
      ((c.mono (Icc_subset_Icc_right post)).intervalIntegrable_of_Icc pos.le)
      ((c.mono (Icc_subset_Icc_left pos.le)).intervalIntegrable_of_Icc post)]
    congr 1
    have shift := intervalIntegral.integral_comp_add_left (fun s => wiener (u s).val^2)
      H (a := 0) (b := t-H)
    rw [add_zero,add_sub_cancel] at shift
    rw [← shift,flowAction]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (sub_nonneg.mpr post)]
    exact fun s hs => congrArg (fun z : State => wiener z.val^2) (q.future s hs.1)
  rw [split,baseline,max_eq_left (sub_nonneg.mpr post),abs_le]
  have gap := abs_le.mp (near (t-H) (sub_nonneg.mpr post))
  constructor <;> linarith only [gap.1,gap.2,nn H pos.le,spent]

/-- One width works for all members on every compact observation
interval. This controls action, with no common force bound. -/
def CommonWindows (u : ℕ → ℝ → State) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∀ η : ℝ, 0 < η → ∃ d : ℝ, 0 < d ∧
    ∀ n : ℕ, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → t-s ≤ d →
      arcAction (u n) t - arcAction (u n) s < η

private theorem windows {u : ℕ → ℝ → State} {A : ℝ → ℝ}
    (arcs : ∀ n, ∀ T, 0 ≤ T → ContinuousOn (arcAction (u n)) (Icc 0 T))
    (close : ∀ n : ℕ, ∀ t, 0 ≤ t → |arcAction (u n) t - A t| ≤ 7 * (1 / ((n:ℝ)+1))) :
    CommonWindows u := by
  intro T hT η he
  have front (N : ℕ) : ∃ d > (0:ℝ), ∀ n ≤ N, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → t-s ≤ d →
      arcAction (u n) t - arcAction (u n) s < η/2 := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      obtain ⟨a,pa,cmp⟩ := Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous (arcs N T hT)) _ (half_pos he)
      have single (s t : ℝ) (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (gap : t-s ≤ a/2) :
          arcAction (u N) t - arcAction (u N) s < η/2 := by
        have lt : dist t s < a := by
          rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr st)]
          exact gap.trans_lt (half_lt_self pa)
        have est := cmp t ⟨hs.trans st,ht⟩ s ⟨hs,st.trans ht⟩ lt
        rw [Real.dist_eq] at est
        exact (le_abs_self _).trans_lt est
      cases N with
      | zero =>
        refine ⟨a/2,half_pos pa,fun n hn => ?_⟩
        rw [Nat.eq_zero_of_le_zero hn]
        exact single
      | succ N =>
        obtain ⟨d,pd,earlier⟩ := ih N (Nat.lt_succ_self _)
        refine ⟨min d (a/2),lt_min pd (half_pos pa),fun n hn s t hs st ht gap => ?_⟩
        rcases hn.eq_or_lt with rfl|lt
        · exact single s t hs st ht (le_min_iff.mp gap).2
        · exact earlier n (by omega) s t hs st ht (le_min_iff.mp gap).1
  obtain ⟨N,late⟩ := eventually_atTop.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (show 0 < η/64 by positivity))
  obtain ⟨d,pd,few⟩ := front N
  refine ⟨d,pd,fun n s t hs st ht gap => ?_⟩
  rcases le_total n N with early|big
  · exact (few n early s t hs st ht gap).trans (half_lt_self he)
  linarith only [few N le_rfl s t hs st ht gap,he,late N le_rfl,late n big,
    (abs_le.mp (close n t (hs.trans st))).2,(abs_le.mp (close n s hs)).1,
    (abs_le.mp (close N t (hs.trans st))).1,(abs_le.mp (close N s hs)).2]

private theorem moment_cont (p : Moment m r H x u g) (T : ℝ) (hT : 0 ≤ T) :
    ContinuousOn (arcAction u) (Icc 0 T) :=
  action_cont ((p.regular (max H T) (le_max_left _ _)).restrict le_rfl (le_max_right _ _)) hT

/-- The fixed wave persists at unbounded observation depth in a
single family with a common modulus of accumulated action. -/
theorem common_windows (pos : 0 < H) (hr : 0 < r) (small : r ≤ 1/64)
    (hh : 0 < h) (short : h ≤ 1/4) :
    ∃ u v : ℕ → ℝ → State, CommonWindows u ∧ CommonWindows v ∧
      ∀ n, ∃ x y g f, FixedWave (n+1) r h x y ∧
        Moment (n+1) r H x (u n) g ∧ Moment (n+1) r H y (v n) f ∧
        ∀ t, 0 ≤ t →
          |arcAction (u n) t - baseline r H t| ≤ 7 * (1 / ((n:ℝ)+1)) ∧
          |arcAction (v n) t - baseline r H t| ≤ 7 * (1 / ((n:ℝ)+1)) := by
  have family (n : ℕ) :
      ∃ u v x y g f, FixedWave (n+1) r h x y ∧
        Moment (n+1) r H x u g ∧ Moment (n+1) r H y v f ∧
        ∀ t, 0 ≤ t →
          |arcAction u t - baseline r H t| ≤ 7 * (1 / ((n:ℝ)+1)) ∧
          |arcAction v t - baseline r H t| ≤ 7 * (1 / ((n:ℝ)+1)) := by
    have tol : 0 < 1 / ((n:ℝ)+1) := by positivity
    obtain ⟨x,y,p,near,_⟩ := fixed_wave hr small hh short (n+1) tol
    obtain ⟨u,g,a,ca⟩ := p.left.interior_near (Nat.succ_pos _) p.polynomials.1 hr p.size pos tol
    obtain ⟨v,f,b,cb⟩ := p.right.interior_near (Nat.succ_pos _) p.polynomials.2 hr
      (p.equal.symm.trans_le p.size) pos tol
    refine ⟨u,v,x,y,g,f,p,a,b,fun t ht => ⟨a.action_gap pos ca (fun _ => p.action_gap near) ht,
      b.action_gap pos cb (fun s hs => ?_) ht⟩⟩
    rw [← (p.reflected s hs).1]
    exact p.action_gap near hs
  choose u v x y g f spec using family
  refine ⟨u,v,windows (A := baseline r H) (fun n => moment_cont (spec n).2.1)
    (fun n t ht => ((spec n).2.2.2 t ht).1),
    windows (A := baseline r H) (fun n => moment_cont (spec n).2.2.1)
    (fun n t ht => ((spec n).2.2.2 t ht).2),
    fun n => ⟨x n,y n,g n,f n,spec n⟩⟩

end
end APulso.Slice
