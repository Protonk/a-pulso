import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue

/-! Changing dates in two rows while preserving the signed sum.
Only the two endpoint totals and continuity of individual rows are needed. -/

namespace APulso.BalancedDates
open Set
variable {ι : Type*}

private theorem rise {a b : ι → ℝ} {s : ℝ}
    (ha : HasSum a s) (hb : HasSum b s) (ne : a ≠ b) :
    ∃ p, a p < b p := by
  by_contra! bad
  have lt : b < a := lt_of_le_of_ne bad ne.symm
  obtain ⟨p,hp⟩ := (Pi.lt_def.mp lt).2
  have absurd := Summable.tsum_lt_tsum bad hp hb.summable ha.summable
  rw [ha.tsum_eq, hb.tsum_eq] at absurd
  exact lt_irrefl _ absurd

/-- If two lists differ but have the same sum, any sufficiently small
increase in a particular row can be matched by an equal decrease in
another, using only values these rows attain between the two dates. -/
theorem compensate {f : ℝ → ι → ℝ} {t y D : ℝ} (ty : t ≤ y)
    (hc : ∀ p, ContinuousOn (fun x => f x p) (Icc t y))
    (first : HasSum (f t) D) (last : HasSum (f y) D) (ne : f t ≠ f y) :
    ∃ p q : ι, p ≠ q ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ η ∈ Ioc 0 ε,
      ∃ date : ι → ℝ, date p ∈ Ioc t y ∧ date q ∈ Ioc t y ∧
        (∀ j, j ≠ p → j ≠ q → date j = t) ∧
        f (date p) p = f t p + η ∧ f (date q) q = f t q - η ∧
        HasSum (fun j => f (date j) j) D := by
  classical
  obtain ⟨p,hp⟩ := rise first last ne
  obtain ⟨q,hq⟩ := rise last first ne.symm
  have pq : p ≠ q := by rintro rfl; exact hp.not_ge hq.le
  refine ⟨p,q,pq,_,lt_min (sub_pos.mpr hp) (sub_pos.mpr hq),?_⟩
  intro η hη
  obtain ⟨small,smaller⟩ := le_min_iff.mp hη.2
  obtain ⟨a,ha,ea⟩ := intermediate_value_Icc ty (hc p)
    (show f t p + η ∈ Icc (f t p) (f y p) from
      ⟨le_add_of_nonneg_right hη.1.le, by linarith⟩)
  obtain ⟨b,hb,eb⟩ := intermediate_value_Icc' ty (hc q)
    (show f t q - η ∈ Icc (f y q) (f t q) from
      ⟨by linarith, sub_le_self _ hη.1.le⟩)
  have ta : t < a := ha.1.lt_of_ne (by rintro rfl; exact (lt_add_of_pos_right _ hη.1).ne ea)
  have tb : t < b := hb.1.lt_of_ne (by rintro rfl; exact (sub_lt_self _ hη.1).ne eb.symm)
  let date (j : ι) := if j = p then a else if j = q then b else t
  have ep : date p = a := if_pos rfl
  have eq : date q = b := by simp [date,pq.symm]
  refine ⟨date,by rw [ep]; exact ⟨ta,ha.2⟩,by rw [eq]; exact ⟨tb,hb.2⟩,?_,
    by rw [ep]; exact ea,by rw [eq]; exact eb,?_⟩
  · intro j jp jq
    simp [date,jp,jq]
  have updated := (first.update p (f t p + η)).update q (f t q - η)
  rw [Function.update_of_ne pq.symm, show f t q - η - f t q + (f t p + η - f t p + D) = D
    from by ring] at updated
  apply updated.congr_fun
  intro j
  by_cases jp : j = p
  · subst j
    simpa [ep, pq] using ea
  by_cases jq : j = q
  · subst j
    simpa [eq] using eb
  simp [date,jp,jq]

end APulso.BalancedDates
