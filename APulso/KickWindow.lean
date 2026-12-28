import APulso.CommonKick
import APulso.ProductHistory

/-! When readings separate single tables, a fixed common increment
makes the same test work for differences. No access to the increment
of the product table is required. -/

namespace APulso.Interference.Cosine.Profile.Products
open Set Filter
noncomputable section
variable {m N : ℕ} {p q x y : Profile} {T : ℝ}

def CompareOn (p q x y : Profile) (T : ℝ) : Prop :=
  ∀ t ∈ Ico 0 T, contact (p.coast t) t (-1) - contact (q.coast t) t (-1) =
    contact (x.coast t) t (-1) - contact (y.coast t) t (-1)

theorem CompareOn.records (same : CompareOn p q x y T) (pos : 0 < T) (N : ℕ) :
    record N p - record N q = record N x - record N y := by
  have all (n : ℕ) : ∀ t ∈ Ico 0 (min T 1),
      Contact.order p.z n t - Contact.order q.z n t =
      Contact.order x.z n t - Contact.order y.z n t := by
    induction n with
    | zero =>
      intro t ht
      simp only [z,Contact.zero]
      exact same t ⟨ht.1,(lt_min_iff.mp ht.2).1⟩
    | succ n ih =>
      intro t ht
      have h : t ∈ Ico (0:ℝ) 1 := ⟨ht.1,(lt_min_iff.mp ht.2).2⟩
      have right : (Contact.order p.z n - Contact.order q.z n)
          =ᶠ[nhdsWithin t (Ici t)] (Contact.order x.z n - Contact.order y.z n) := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)] with a ha hb
        exact ih a ⟨ht.1.trans ha,hb⟩
      exact (uniqueDiffWithinAt_Ici t).eq_deriv _
        ((Contact.order_rate p.chain n t h).sub (Contact.order_rate q.chain n t h))
        (((Contact.order_rate x.chain n t h).sub (Contact.order_rate y.chain n t h)).congr_of_eventuallyEq
          right (ih t ht))
  funext n
  exact all n 0 ⟨le_rfl,lt_min pos zero_lt_one⟩

theorem cross_of_readings (test : Separates m N) (u v w : LaunchData m)
    (eq : readings N (u+w) - readings N (v+w) = readings N u - readings N v) :
    cross w (u-v) = 0 := by
  have diff : gram (u+w) - gram (v+w) - (gram u - gram v) = cross w (u-v) := by
    funext i j
    simp [gram,cross,ThreeRows.bracket,Complex.mul_re]
    ring
  have zero : measure m N (cross w (u-v)) = 0 := by
    unfold readings at eq
    rw [← diff,map_sub,map_sub,map_sub,eq,sub_self]
  have killed : readings N (u-v+w) = readings N (u-v-w) := by
    unfold readings
    rw [← sub_eq_zero,← map_sub,reflected,map_smul,zero,smul_zero]
  obtain ⟨a,ha,ca,ra⟩ := actual N (u-v+w)
  obtain ⟨b,hb,cb,rb⟩ := actual N (u-v-w)
  have equal := recover test ha.le hb.le (ra.trans (killed.trans rb.symm))
  rw [← gram_coords,← gram_coords,ca,cb] at equal
  have e := reflected w (u-v)
  rw [equal,sub_self,eq_comm,smul_eq_zero] at e
  exact e.resolve_left (by norm_num)

/-- For one common velocity kick an arbitrarily short interval tests
the whole table difference, provided the single-launch test passes. -/
theorem compareOn_iff (test : Separates m N) (pos : 0 < T)
    (hp : p.width ≤ m) (hq : q.width ≤ m) (hx : x.width ≤ m) (hy : y.width ≤ m)
    (w : LaunchData m) (px : coords p m = coords x m + w) (qy : coords q m = coords y m + w) :
    CompareOn p q x y T ↔ table m p - table m q = table m x - table m y := by
  constructor
  · intro same
    rw [← gram_coords,← gram_coords,← gram_coords,← gram_coords,px,qy,commonKick_iff]
    apply cross_of_readings test
    rw [← px,← qy]
    simp only [readings,gram_coords,measure_table p hp,measure_table q hq,
      measure_table x hx,measure_table y hy]
    exact same.records pos N
  · intro eq t ht
    exact contact_difference hp hq hx hy eq ht.1

end
end APulso.Interference.Cosine.Profile.Products
