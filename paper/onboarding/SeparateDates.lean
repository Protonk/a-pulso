import APulso.SpatialCoast
import APulso.CutOverlapRate
import APulso.CutSelection

/-! Choose a date at each row in §§1.28.9 and 1.42.5.
Both applications use the same operation on a summable envelope.
The remaining examples test the common middle date in (146). -/

open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime APulso APulso.CutFlow APulso.TerminalRows Set Filter
open scoped Topology

variable {s T t r : ℝ}

example {a : State} (live : t ∈ (flowPrefix a).attained) (hT : T ∈ Ioc 0 t)
    {A : Lattice → ℝ} (ha : Summable A)
    (bound : ∀ y ∈ Icc 0 t, ∀ k, ‖(PeriodicIVP.flow.value a y).val k‖ ≤ A k)
    (small : Real.sqrt (2 * Real.exp 1 * T) * (Real.exp (1/4) * ∑' k, A k) ≤ 1/8)
    (date : Lattice → Icc 0 T) :
    let b := fun k => Real.exp (Real.sqrt (date k).val * length k) *
      ‖(PeriodicIVP.flow.value a (t - T + (date k).val)).val k‖
    Summable b ∧ (∑' k, b k) ≤ 2 * Real.exp (1/4) * ∑' k, A k :=
  (TimeContinuation.weighted_restart live hT ha bound small).select date

variable {u g : ℝ → State}

example (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Icc r T)
    (date : Lattice → Icc t T) :
    let error := fun p =>
      |gain u (date p).val T p - rowOverlap u r (date p).val T p|
    Summable error ∧ (∑' p, error p) ≤ (∑' p, lossSpeed u g s r T p) * (T-t) :=
  (workOverlap_uniform h hr ht).select date

-- Move just one row from t to y. Its new reading tends to zero.
-- If the old one was nonzero, the total changes for every sufficiently late y.
example (h : Run u g s T) (ht : t ∈ Ico s T) (p : Lattice) (hp : outWork u t T p ≠ 0) :
    ∀ᶠ y in 𝓝[<] T, t < y ∧
      (∑' q, Function.update (outWork u t T) p (outWork u y T p) q) ≠ TerminalMass.gap u g s T := by
  have total : HasSum (outWork u t T) (TerminalMass.gap u g s T) := rows h ht
  filter_upwards [Ioo_mem_nhdsLT ht.2, (row_late h p).eventually_ne hp.symm] with y hy ne
  refine ⟨hy.1, ?_⟩
  rw [(total.update p (outWork u y T p)).tsum_eq, ne_eq, add_eq_right, sub_eq_zero]
  exact ne

-- A single t < T restores V(t) = D + 2A(t). The endpoint t = T
-- would set the work on the empty interval to zero even if D > 0.
example (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Ico r T) :
    |extra u r t T - (totalAbs u T t + TerminalMass.gap u g s T) / 2| ≤
      (∑' p, lossSpeed u g s r T p) * (T-t) := by
  have closed := Ico_subset_Icc_self ht
  rw [extra_eq_totalAbs_sub_overlap h hr closed, totalAbs_eq h ⟨hr.1.trans ht.1,ht.2⟩]
  convert score_sub_workOverlap_bound h hr closed using 2
  ring

-- With separate middle dates the score has the same limit if the
-- assembled energy closes correctly. No common state is supplied.
example (h : Run u g s T) (hr : r ∈ Ico s T) (date : ℝ → Lattice → ℝ)
    (late : ∀ᶠ t in 𝓝[<] T, ∀ p, date t p ∈ Ico t T)
    (finite : ∀ᶠ t in 𝓝[<] T, Summable (fun p => ‖(u (date t p)).val p‖^2))
    (energy : Tendsto (fun t => ∑' p, ‖(u (date t p)).val p‖^2) (𝓝[<] T)
      (𝓝 (TerminalMass.closing u g s T))) :
    Tendsto (fun t => ∑' p, selectedExtra u r T (date t) p) (𝓝[<] T)
      (𝓝 (TerminalMass.gap u g s T)) :=
  (selectedExtra_iff_energy h hr late finite).mpr energy
