import APulso.CentreProfile
import APulso.ContactSeries

/-! Specialise the contact derivatives to coasts of finite profiles. -/

namespace APulso.Interference.Cosine.Profile
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure APulso.Slice APulso.Brocot
open Set Filter Topology
noncomputable section

variable (p : Profile)

abbrev layer := Contact.layer p.z

abbrev terms := Contact.terms p.z

theorem terms_zero (i j : ℕ) (t : ℝ) : p.terms 0 i j t =
    (star (p.layer i (-1) 0 t) * (-Complex.I * p.layer j 0 (-1) t)).re := rfl

theorem terms_succ (n i j : ℕ) (t : ℝ) :
    p.terms (n+1) i j t = p.terms n (i+1) j t + p.terms n i (j+1) t := rfl

abbrev order (n : ℕ) := p.terms n 0 0

theorem terms_rate (n i j : ℕ) (t : ℝ) (ht : t ∈ Ico 0 1) :
    HasDerivWithinAt (p.terms n i j) (p.terms (n+1) i j t) (Ici t) t :=
  Contact.terms_rate p.chain n i j t ht

theorem order_rate (n : ℕ) (t : ℝ) (ht : t ∈ Ico 0 1) :
    HasDerivWithinAt (p.order n) (p.order (n+1) t) (Ici t) t := p.terms_rate n 0 0 t ht

theorem order_cont (n : ℕ) : ContinuousOn (p.order n) (Ico 0 1) :=
  Contact.order_cont p.chain n

theorem order_zero (t : ℝ) : p.order 0 t = contact (p.coast t) t (-1) :=
  Contact.zero _ t

theorem reads_effect {t : ℝ} (ht : 0 ≤ t) :
    p.order 0 t = effect (p.coast t) (V (-1)) (p.coast t).val (V 0) :=
  (p.order_zero t).trans (p.wind ht).left.symm

theorem positive {n : ℕ} (quiet : ∀ l < n, p.order l 0 = 0) (hit : 0 < p.order n 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < contact (p.coast t) t (-1) := by
  filter_upwards [Contact.positive p.chain one_pos (n := n) quiet hit] with t ht
  exact (p.order_zero t) ▸ (show 0 < p.order 0 t from ht)

theorem negative {n : ℕ} (quiet : ∀ l < n, p.order l 0 = 0) (hit : p.order n 0 < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), contact (p.coast t) t (-1) < 0 := by
  filter_upwards [Contact.negative p.chain one_pos (n := n) quiet hit] with t ht
  exact (p.order_zero t) ▸ (show p.order 0 t < 0 from ht)

end
end APulso.Interference.Cosine.Profile
