import APulso.SheetReturn
import APulso.ThinPlane
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement

/-! A single finite translation retains the entire line parallel to k.
It removes any fixed input off the line for all sufficiently large N.
Three successive reductions modulo N give an explicit cutoff. -/

namespace APulso.CyclicSheets
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime ThinPlane SheetReturn Filter
open scoped Topology
noncomputable section

def w (k : Lattice) (N : ℕ) : Lattice := cross k (1, N, (N : ℤ)^2)

def dot (p q : Lattice) := p.1*q.1 + p.2.1*q.2.1 + p.2.2*q.2.2

/-- The residue of the phase under translation by 2π w / N³. -/
def phase (k : Lattice) (N : ℕ) : Lattice →+ ZMod (N^3) where
  toFun q := ↑(dot (w k N) q)
  map_zero' := by simp [dot]
  map_add' q r := by simp only [dot, Prod.fst_add, Prod.snd_add]; push_cast; ring

def H (k : Lattice) (N : ℕ) : AddSubgroup Lattice := (phase k N).ker

theorem mem_H (k q : Lattice) (N : ℕ) :
    q ∈ H k N ↔ (N : ℤ)^3 ∣ dot (w k N) q := by
  rw [H, AddMonoidHom.mem_ker]
  change ((dot (w k N) q : ℤ) : ZMod (N^3)) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_pow]

theorem order_dvd (k : Lattice) (N : ℕ) : addOrderOf (phase k N) ∣ N^3 := by
  apply addOrderOf_dvd_of_nsmul_eq_zero
  ext q
  rw [AddMonoidHom.nsmul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rfl

theorem index_dvd (k : Lattice) {N : ℕ} (hN : 0 < N) : (H k N).index ∣ N^3 := by
  let _ : NeZero (N^3) := ⟨pow_ne_zero _ hN.ne'⟩
  rw [H, AddSubgroup.index_ker]
  simpa only [Nat.card_eq_fintype_card, ZMod.card] using
    (phase k N).range.card_addSubgroup_dvd_card

/-- All integral points on the real line of a nonzero k, including
any primitive direction when k is a multiple. -/
def parallel (k : Lattice) : AddSubgroup Lattice :=
  AddMonoidHom.ker (G := Lattice) (M := Lattice)
    { toFun := cross k
      map_zero' := by simp [cross]
      map_add' := by intro q r; ext <;> simp [cross] <;> ring }

theorem mem_parallel (k q : Lattice) : q ∈ parallel k ↔ cross k q = 0 := Iff.rfl

theorem phase_formula (k q : Lattice) (N : ℕ) :
    dot (w k N) q = -((cross k q).1 +
      (N : ℤ)*((cross k q).2.1 + (N : ℤ)*(cross k q).2.2)) := by
  simp only [w, dot, cross]
  ring

theorem parallel_le (k : Lattice) (N : ℕ) : parallel k ≤ H k N := by
  intro q hq
  rw [mem_parallel] at hq
  simp [mem_H, phase_formula, hq]

theorem k_mem (k : Lattice) (N : ℕ) : k ∈ H k N := by
  apply parallel_le
  simp [mem_parallel, cross, mul_comm]

private theorem small_dvd {n a : ℤ} (size : |a| < n) (h : n ∣ a) : a = 0 := by
  by_contra ne
  exact size.not_ge (Int.le_of_dvd (abs_pos.mpr ne) ((dvd_abs ..).mpr h))

private theorem reduce {n a b c : ℤ} (size : |a| < n) (h : n*c ∣ a + n*b) :
    a = 0 ∧ c ∣ b := by
  have hd := (dvd_mul_right n c).trans h
  have ha := small_dvd size ((dvd_add_left (dvd_mul_right n b)).mp hd)
  rw [ha, zero_add, mul_dvd_mul_iff_left (lt_of_le_of_lt (abs_nonneg _) size).ne'] at h
  exact ⟨ha,h⟩

/-- Every coefficient of the quadratic phase is smaller than N in
absolute value. Divisibility by N³ forces all three coefficients to
vanish, even when the signs differ. -/
theorem exact_below {k q : Lattice} {N : ℕ} (size : radius (cross k q) < N) :
    q ∈ H k N ↔ q ∈ parallel k := by
  refine ⟨fun h => ?_, fun h => parallel_le k N h⟩
  rw [mem_H, phase_formula, dvd_neg, show (N : ℤ)^3 = N*((N : ℤ)*N) by ring] at h
  simp only [radius, max_lt_iff] at size
  have digit {a : ℤ} (ha : a.natAbs < N) : |a| < (N : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast ha
  obtain ⟨a,h⟩ := reduce (digit size.1) h
  obtain ⟨b,h⟩ := reduce (digit size.2.1) h
  exact Prod.ext a (Prod.ext b (small_dvd (digit size.2.2) h))

theorem eventually_off {k q : Lattice} (h : cross k q ≠ 0) :
    ∀ᶠ N : ℕ in atTop, q ∉ H k N := by
  filter_upwards [eventually_gt_atTop (radius (cross k q))] with N hN
  rwa [exact_below hN, mem_parallel]

/-- A kept row away from the limiting line must have large frequency. -/
theorem off_size {k q : Lattice} {N : ℕ} (hq : q ∈ H k N) (off : q ∉ parallel k) :
    (N : ℝ) ≤ length k * length q := by
  have low : N ≤ radius (cross k q) := le_of_not_gt fun h => off ((exact_below h).mp hq)
  have size (p : Lattice) : ‖freq p‖ = length p := by
    simp [length, EuclideanSpace.norm_eq, vector, freq, Fin.sum_univ_three, Complex.norm_intCast]
  refine ((Nat.cast_le.mpr low).trans (radius_le _)).trans ?_
  rw [← size]
  exact cross_bound k q

/-- The extra rows in a single cyclic projection cost at most
|k| / N times the original Wiener sum in the negative norm. -/
theorem minusOne_bound (k : Lattice) (u : State) {N : ℕ} (hN : 0 < N) :
    minusOne ((kept (H k N) u).val - (kept (parallel k) u).val) ≤
      length k * wiener u.val / N := by
  have pn : 0 < (N : ℝ) := by exact_mod_cast hN
  have lk : 0 ≤ length k := norm_nonneg _
  have sm := (summable_masses u.property.1.1
    (lower_order u.property.1.1 (by decide : 3 ≤ 5) u.property.2)).2.1
  let d := (kept (H k N) u).val - (kept (parallel k) u).val
  have cap (q : Lattice) : negativeRow d q ≤ length k / N * ‖u.val q‖ := by
    by_cases off : q ∈ parallel k
    · simp only [negativeRow, d, Pi.sub_apply, kept_row, if_pos off,
        if_pos (parallel_le k N off), sub_self, norm_zero, mul_zero]
      positivity
    by_cases hq : q ∈ H k N
    · have nz : q ≠ 0 := fun e => off (e.symm ▸ (parallel k).zero_mem)
      have iq : (length q)⁻¹ ≤ length k / N := by
        apply (le_div_iff₀' pn).mpr
        rw [← div_eq_mul_inv]
        exact (div_le_iff₀ (zero_lt_one.trans_le (frequency_gap nz))).mpr (off_size hq off)
      simp only [negativeRow, d, Pi.sub_apply, kept_row, if_neg off, if_pos hq, sub_zero]
      exact mul_le_mul_of_nonneg_right iq (norm_nonneg _)
    · simp only [negativeRow, d, Pi.sub_apply, kept_row, if_neg off, if_neg hq,
        sub_self, norm_zero, mul_zero]
      positivity
  have major := sm.mul_left (length k / N)
  have series := Summable.of_nonneg_of_le (negativeRow_nonneg d) cap major
  refine (series.tsum_le_tsum cap major).trans_eq ?_
  rw [tsum_mul_left, wiener]
  ring

theorem minusOne_tendsto (k : Lattice) (u : State) :
    Tendsto (fun N : ℕ => minusOne ((kept (H k N) u).val - (kept (parallel k) u).val))
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (length k * wiener u.val))
    (Eventually.of_forall fun _ => minusOne_nonneg _)
    ((eventually_gt_atTop 0).mono fun _ hN => minusOne_bound k u hN)

end
end APulso.CyclicSheets
