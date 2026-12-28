import APulso.ContactWindow
import APulso.DecisionExamples
import APulso.HelpDates

/-! Choose the time of the sole crossing. The stock, central film
and work margins need not be adjusted to the requested time. -/

namespace APulso.Interference.Cosine.Profile
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open APulso.Brocot Set Filter Topology
noncomputable section

theorem choice_return :
    ∃ δ > (0:ℝ), ∀ x : ℝ, |x| ≤ 15/2 → ∀ s t, 0 < s → s < t → t < δ →
      contact ((choice x).coast s) s (-1) ≤ 0 →
      contact ((choice x).coast t) t (-1) < contact ((choice x).coast s) s (-1) := by
  obtain ⟨δ,pos,dec⟩ := no_return
  refine ⟨δ,pos,?_⟩
  intro x hx s t hs st lt
  have cap : Stock (initial (choice x).state) (20 * weight 2) := by
    have e : initial (choice x).state = (choice x).c := by
      funext j
      rw [← trace_start]
      exact (choice x).start j
    rw [e]
    exact choice_stock x hx
  exact dec _ (t+1) (choice x).gap (choice_recipient x) ((choice x).live (by linarith))
    (choice_balanced x).2 (choice_work x).1.le ((choice_gap x).symm ▸ (by norm_num : (0:ℝ) ≤ 12))
    cap s t hs st (by linarith) lt

/-- Every sufficiently early date is the unique crossing of some
member of the same family. The active donor stays active throughout. -/
theorem choose_date :
    ∃ T > (0:ℝ), ∀ t ∈ Ioo 0 T, ∃ x ∈ Ioo (6:ℝ) 7,
      let p := choice x
      Stock p.c (20 * weight 2) ∧ p.Margins T ∧
      (∀ s ∈ Ioc 0 T, 0 < gain (p.coast s) (V 0)) ∧
      (∀ s ∈ Ioo 0 t, 0 < contact (p.coast s) s (-1)) ∧
      contact (p.coast t) t (-1) = 0 ∧
      (∀ s ∈ Ioo t T, contact (p.coast s) s (-1) < 0) := by
  obtain ⟨δ,pos,dec⟩ := choice_return
  have ref : (core 1).Agrees 1 := fun _ _ => rfl
  obtain ⟨U,hU,early,one,margins,growth⟩ := initial_window ref pos
  have small : ∀ᶠ x in 𝓝 (7:ℝ), (choice x).Margins U := by
    have c : Continuous (fun x : ℝ => (x:ℂ)-7) := by fun_prop
    have lim : Tendsto (fun x : ℝ => (x:ℂ)-7) (𝓝 7) (𝓝 0) := by
      simpa using c.continuousAt (x := 7) |>.tendsto
    exact lim.eventually ((core 1).keep_margins 2 one margins)
  obtain ⟨a,_,⟨ha,ha'⟩,good⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (small.and (lt_mem_nhds (by norm_num : (6:ℝ) < 7)))
  obtain ⟨l,al,l7⟩ := exists_between ha
  have l6 := (good (show l ∈ Ioo a _ from ⟨al,l7.trans ha'⟩)).2
  have start : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < contact ((choice l).coast t) t (-1) ∧
      contact ((choice 7).coast t) t (-1) < 0 := by
    simpa only [if_pos l7,if_neg (lt_irrefl (7:ℝ))] using ((choice_sign l).and (choice_sign 7))
  obtain ⟨b,hb,sign⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp start
  refine ⟨min U b,lt_min hU hb,?_⟩
  intro t ht
  let f := fun x => contact ((choice x).coast t) t (-1)
  have cont : Continuous f :=
    ((core 1).edit_contact 2 ht.1.le).1.comp (show Continuous (fun x : ℝ => (x:ℂ)-7) by fun_prop)
  obtain ⟨pl,nr⟩ := sign (show t ∈ Ioo 0 b from ⟨ht.1,ht.2.trans_le (min_le_right ..)⟩)
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc' l7.le cont.continuousOn
    (show 0 ∈ Icc (f 7) (f l) from ⟨nr.le,pl.le⟩)
  have lower : 6 < x := l6.trans_le hx.1
  have upper : x < 7 := hx.2.lt_of_ne (by rintro rfl; exact nr.ne eq)
  have paid : |x| ≤ 15/2 := abs_le.mpr (by constructor <;> linarith)
  have limit := (min_le_left U b).trans_lt early
  have m := (good (show x ∈ Ioo a _ from ⟨al.trans_le hx.1,upper.trans ha'⟩)).1
  refine ⟨x,⟨lower,upper⟩,choice_stock _ paid,fun s hs => m s ⟨hs.1,hs.2.trans (min_le_left ..)⟩,
    ?_,?_,eq,?_⟩
  · intro s hs
    exact (growth s ⟨hs.1,hs.2.trans (min_le_left ..)⟩).trans_eq
      ((core 1).edit_gain 2 ((x:ℂ)-7) s hs.1.le).symm
  · intro s hs
    by_contra! low
    exact (dec x paid s t hs.1 hs.2 (ht.2.trans limit) low).not_ge (low.trans_eq eq.symm)
  intro s hs
  exact (dec x paid t s ht.1 hs.1 (hs.2.trans limit) eq.le).trans_eq eq

end
end APulso.Interference.Cosine.Profile
