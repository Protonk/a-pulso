import APulso.AgreementJet
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Successive right derivatives of a row with one upper neighbour.
Each differentiation can reach one new row. All contributions from
shorter paths vanish when the earlier rows vanish. -/

namespace APulso.Agreement
open OddPair Set Filter
open scoped Topology ContDiff
noncomputable section

def jet (n : ℕ) (f : ℝ → ℝ) := rightRate^[n] f

@[simp] theorem jet_zero (f : ℝ → ℝ) : jet 0 f = f := rfl

theorem jet_succ (n : ℕ) (f : ℝ → ℝ) : jet (n+1) f = rightRate (jet n f) :=
  Function.iterate_succ_apply' _ _ _

/-- The centre vanishes. In each other row a term from row one is
allowed in addition to the two neighbours and the diagonal.
The offset is the original index of row zero in this system. -/
structure Triangular (e : ℕ → ℝ → ℝ) (d : ℝ → ℝ) (c : ℕ → ℝ → ℝ) (s H : ℝ)
    (offset : ℕ := 0) : Prop where
  smooth_d : ContDiff ℝ ∞ d
  smooth_c : ∀ j, ContDiff ℝ ∞ (c j)
  center : e 0 = 0
  law : ∀ j, ∀ t ∈ Ico s H, HasDerivWithinAt (e (j+1))
    (-rate (j+1+offset) * e (j+1) t + d t * (e (j+2) t - e j t) + c (j+1) t * e 1 t)
    (Ici t) t

namespace Triangular

variable {e c : ℕ → ℝ → ℝ} {d f g : ℝ → ℝ} {s H t : ℝ} {m n offset : ℕ}

/-- Finite linear expressions in rows zero through m, with smooth coefficients. -/
private inductive Low (e : ℕ → ℝ → ℝ) (m : ℕ) : (ℝ → ℝ) → Prop
  | zero : Low e m 0
  | row {i : ℕ} (hi : i ≤ m) : Low e m (e i)
  | add {f g : ℝ → ℝ} (hf : Low e m f) (hg : Low e m g) : Low e m (fun t => f t + g t)
  | mul {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : Low e m g) : Low e m (fun t => f t * g t)

private theorem Low.mono (hf : Low e m f) (hm : m ≤ n) : Low e n f := by
  induction hf with
  | zero => exact .zero
  | row hi => exact .row (hi.trans hm)
  | add _ _ u v => exact .add u v
  | mul a _ v => exact .mul a v

private theorem Low.vanish (hf : Low e m f) (h : Triangular e d c s H offset)
    (zero : ∀ i, 1 ≤ i → i ≤ m → e i t = 0) : f t = 0 := by
  induction hf with
  | zero => rfl
  | @row i hi =>
    cases i with
    | zero => rw [h.center]; rfl
    | succ i => exact zero _ (by omega) hi
  | add _ _ u v => simp [u,v]
  | mul _ _ v => simp [v]

/-- Everything except the incoming term from the next higher row. -/
private def lower (e c : ℕ → ℝ → ℝ) (d : ℝ → ℝ) (offset j : ℕ) (t : ℝ) :=
  -rate (j+1+offset) * e (j+1) t + (-d t) * e j t + c (j+1) t * e 1 t

private theorem lower_low (h : Triangular e d c s H offset) (j : ℕ) :
    Low e (j+1) (lower e c d offset j) :=
  .add (.add (.mul contDiff_const (.row le_rfl)) (.mul h.smooth_d.neg (.row (by omega))))
    (.mul (h.smooth_c _) (.row (by omega)))

private theorem split_law (h : Triangular e d c s H offset) (j : ℕ) (ht : t ∈ Ico s H) :
    HasDerivWithinAt (e (j+1)) (d t * e (j+2) t + lower e c d offset j t) (Ici t) t := by
  apply (h.law j t ht).congr_deriv
  unfold lower
  ring

private theorem Low.next (hf : Low e m f) (h : Triangular e d c s H offset) :
    ∃ g, Low e (m+1) g ∧ ∀ t ∈ Ico s H, HasDerivWithinAt f (g t) (Ici t) t := by
  induction hf with
  | zero => exact ⟨0,.zero,fun t _ => hasDerivWithinAt_const t _ 0⟩
  | @row i hi =>
    cases i with
    | zero =>
      rw [h.center]
      exact ⟨0,.zero,fun t _ => hasDerivWithinAt_const t _ 0⟩
    | succ j =>
      exact ⟨_,.add (.mul h.smooth_d (.row (show j+2 ≤ m+1 by omega)))
        ((h.lower_low j).mono (by omega)),fun t ht => h.split_law j ht⟩
  | add _ _ u v =>
    obtain ⟨a,ha,da⟩ := u
    obtain ⟨b,hb,db⟩ := v
    exact ⟨_,.add ha hb,fun t ht => (da t ht).add (db t ht)⟩
  | @mul a b ca hb v =>
    obtain ⟨g,hg,dg⟩ := v
    have dc : ContDiff ℝ ∞ (deriv a) := ContDiff.deriv' (by simpa using ca)
    exact ⟨_,.add (.mul dc (hb.mono (by omega))) (.mul ca hg),
      fun t ht => ((ca.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt).mul (dg t ht)⟩

private theorem local_eq (hf : EqOn f g (Ico s H)) (ht : t ∈ Ico s H) :
    f =ᶠ[𝓝[≥] t] g := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)]
    with x hx hxH using hf ⟨ht.1.trans hx,hxH⟩

/-- At each order there is only one term at the new outer index. -/
private theorem advance (h : Triangular e d c s H offset) {j : ℕ}
    (hf : Low e (j+n) f)
    (eq : EqOn (jet n (e (j+1))) (fun t => d t^n * e (j+n+1) t + f t) (Ico s H)) :
    ∃ g, Low e (j+n+1) g ∧ ∀ t ∈ Ico s H,
      HasDerivWithinAt (jet n (e (j+1))) (d t^(n+1) * e (j+n+2) t + g t) (Ici t) t := by
  obtain ⟨b,hb,db⟩ := hf.next h
  have cp : ContDiff ℝ ∞ (fun t => d t^n) := h.smooth_d.pow _
  have dc : ContDiff ℝ ∞ (deriv (fun t => d t^n)) := ContDiff.deriv' (by simpa using cp)
  refine ⟨_,.add (.add (.mul dc (.row le_rfl)) (.mul cp (h.lower_low (j+n)))) hb,?_⟩
  intro t ht
  have dp := (cp.differentiable (by simp) t).hasDerivAt
  have law := ((dp.hasDerivWithinAt.mul (h.split_law (j+n) ht)).add (db t ht))
  apply (law.congr_of_eventuallyEq_of_mem (local_eq eq ht) self_mem_Ici).congr_deriv
  rw [pow_succ]
  ring

private theorem expansion (h : Triangular e d c s H offset) (n j : ℕ) :
    ∃ f, Low e (j+n) f ∧
      EqOn (jet n (e (j+1))) (fun t => d t^n * e (j+n+1) t + f t) (Ico s H) := by
  induction n with
  | zero => exact ⟨0,.zero,fun t _ => by simp⟩
  | succ n ih =>
    obtain ⟨f,hf,eq⟩ := ih
    obtain ⟨g,hg,dg⟩ := h.advance hf eq
    refine ⟨g,hg,fun t ht => ?_⟩
    rw [jet_succ]
    exact (dg t ht).derivWithin (uniqueDiffWithinAt_Ici _)

private theorem empty_jet (h : Triangular e d c s H offset) (k : ℕ) : jet k (e 0) = 0 := by
  induction k with
  | zero => exact h.center
  | succ k ih =>
    rw [jet_succ,ih]
    funext x
    exact (hasDerivWithinAt_const x (Ici x) (0:ℝ)).derivWithin (uniqueDiffWithinAt_Ici _)

theorem jet_rate (h : Triangular e d c s H offset) (n j : ℕ) (t : ℝ) (ht : t ∈ Ico s H) :
    HasDerivWithinAt (jet n (e j)) (jet (n+1) (e j) t) (Ici t) t := by
  cases j with
  | zero =>
    rw [h.empty_jet,h.empty_jet]
    exact hasDerivWithinAt_const t _ 0
  | succ j =>
    obtain ⟨f,hf,eq⟩ := h.expansion n j
    obtain ⟨g,hg,dg⟩ := h.advance hf eq
    rw [jet_succ,rightRate,(dg t ht).derivWithin (uniqueDiffWithinAt_Ici _)]
    exact dg t ht

private theorem Low.cont (hf : Low e m f) (ce : ∀ j, ContinuousOn (e j) (Ico s H)) :
    ContinuousOn f (Ico s H) := by
  induction hf with
  | zero => exact continuousOn_const
  | row hi => exact ce _
  | add _ _ u v => exact u.add v
  | mul a _ v => exact a.continuous.continuousOn.mul v

theorem jet_cont (h : Triangular e d c s H offset) (ce : ∀ j, ContinuousOn (e j) (Ico s H))
    (n j : ℕ) : ContinuousOn (jet n (e j)) (Ico s H) := by
  cases j with
  | zero => rw [h.empty_jet]; exact continuousOn_const
  | succ j =>
    obtain ⟨f,hf,eq⟩ := h.expansion n j
    exact (((h.smooth_d.continuous.continuousOn.pow n).mul (ce _)).add (hf.cont ce)).congr eq

theorem leading (h : Triangular e d c s H offset) {n : ℕ} (ht : t ∈ Ico s H)
    (zero : ∀ i, 1 ≤ i → i ≤ n → e i t = 0) :
    jet n (e 1) t = d t^n * e (n+1) t := by
  obtain ⟨f,hf,eq⟩ := h.expansion n 0
  simp only [zero_add] at hf eq
  simpa only [hf.vanish h zero,add_zero] using eq ht

end Triangular
end
end APulso.Agreement
