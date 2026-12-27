import APulso.FrameGlobal

/-! Taking the infimum over the entire half-line detects a common
discount floor. A missing endpoint contributes zero to this infimum. -/

namespace APulso.Frame
open Toromi Toromi.Sobolev Toromi.TorusSeries Toromi.GlobalControl
open Toromi.Lifetime Toromi.SuccessorProcedure Set Filter MeasureTheory
noncomputable section

def floorValue (f : ℝ → State) (a : State) : ℝ :=
  ⨅ t : Ici (0:ℝ), forcedValue f 0 t (fun _ => 1) a

theorem floor_le (f : ℝ → State) (a : State) (t : ℝ) (ht : 0 ≤ t) :
    floorValue f a ≤ forcedValue f 0 t (fun _ => 1) a := by
  unfold floorValue
  refine ciInf_le ?_ ( (⟨t,ht⟩ : Ici (0:ℝ)))
  refine ⟨0, ?_⟩
  rintro _ ⟨s,rfl⟩
  change 0 ≤ forcedValue f 0 s.val (fun _ => 1) a
  by_cases live : ∃ u : ℝ → State, u 0 = a ∧ Arc u (fun x => (f x).val) 0 s.val
  · obtain ⟨u,init,hu⟩ := live
    rw [hu.value s.property init,mul_one]
    exact (arcWeight_pos _ _ _).le
  rw [forcedValue_of_failure _ live]

variable (e : Point) (hne : ∀ k : Lattice, k ≠ 0 → rate e k ≠ 0)
  {g : ℝ → State} (cg : ContinuousOn (fun x => hilbert5 (g x)) (Ici 0))
  (fin : IntegrableOn (fun r => minusOne (g r).val) (Ici 0))

include hne cg fin

theorem uniform_floor (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ a : State, |floorValue (moving e L g) a - observable a| < ε := by
  filter_upwards [uniform_test e hne cg fin (ε/2) (half_pos he)] with L ok
  intro a
  have gap (t) (ht : 0 ≤ t) := abs_lt.mp (ok a t ht _ stable_one)
  have lo : observable a - ε/2 ≤ floorValue (moving e L g) a := by
    apply le_ciInf
    intro t
    have h := (gap t t.property).1
    rw [← coastValue_observable a t.property]
    by_cases live : t.val ∈ (flowPrefix a).attained
    · rw [coastValue_of_live _ live]
      rw [coastValue_of_live _ live,mul_one] at h
      have last : observable (PeriodicIVP.flow.value a t.val) ≤ 1 := G_le_one _
      linarith only [h,mul_le_of_le_one_right (Real.exp_pos (-flowAction a t.val)).le last]
    rw [coastValue_of_dead _ live]
    rw [coastValue_of_dead _ live] at h
    linarith only [h]
  have hi : floorValue (moving e L g) a - ε/2 ≤ observable a := by
    apply lower_bound (flowPrefix a)
    intro t ht
    have h := (gap t ht.1).2
    rw [coastValue_of_live _ ht,mul_one] at h
    change _ ≤ Real.exp (-flowAction a t)
    linarith only [h,floor_le (moving e L g) a t ht.1]
  rw [abs_lt]
  constructor <;> linarith

theorem positive_iff_floor (a : State) :
    0 < observable a ↔ ∃ η : ℝ, 0 < η ∧ ∃ᶠ L : ℝ in atTop,
      ∃ u : ℝ → State, u 0 = a ∧ GlobalArc u (fun t => (moving e L g t).val) ∧
        ∀ t : ℝ, 0 ≤ t → η ≤ arcWeight u 0 t := by
  constructor
  · intro ha
    refine ⟨observable a/2, half_pos ha, Eventually.frequently ?_⟩
    filter_upwards [global_above e hne cg fin _ ha] with L ok
    obtain ⟨u,init,hu,discount⟩ := ok a le_rfl
    refine ⟨u,init,hu,fun t ht => ?_⟩
    exact (show observable a/2 ≤ observable a - observable a/2 by linarith).trans
      ((discount t ht).trans (mul_le_of_le_one_right (arcWeight_pos _ _ _).le
        (G_le_one (flowPrefix (u t)))))
  rintro ⟨η,hη,good⟩
  obtain ⟨L,⟨u,init,hu,low⟩,close⟩ := (good.and_eventually
    (uniform_floor e hne cg fin η hη)).exists
  have bound : η ≤ floorValue (moving e L g) a := by
    apply le_ciInf
    intro t
    rw [(hu t t.property).value t.property init,mul_one]
    exact low t t.property
  linarith only [bound,(abs_lt.mp (close a)).2]

end
end APulso.Frame
