import APulso.SupplyConvolution
import Mathlib.Data.Nat.Log

/-! A rank cap at each output, and the cost of keeping both inputs
outside a cube whose side depends on the remaining rank. -/

namespace APulso.RelayRank
open Toromi.Sobolev
noncomputable section

def cap (r : ℝ) : ℕ := Nat.log 8 ⌊r⌋₊ + 1

variable {r v w : ℝ} {n : ℕ} {p : Lattice}

theorem lower (hr : 1 ≤ r) (hn : n + 1 ≤ cap r) : (8 : ℝ) ^ n ≤ r := by
  have hp : 1 ≤ ⌊r⌋₊ := Nat.le_floor (by simpa using hr)
  have h : 8 ^ n ≤ ⌊r⌋₊ :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 8) (Nat.ne_of_gt hp)).mp (Nat.succ_le_succ_iff.mp hn)
  exact (show (8 : ℝ) ^ n ≤ (⌊r⌋₊ : ℝ) by exact_mod_cast h).trans
    (Nat.floor_le (zero_le_one.trans hr))

theorem upper (r : ℝ) : r < (8 : ℝ) ^ cap r := by
  have h : ⌊r⌋₊ < 8 ^ cap r := Nat.lt_pow_succ_log_self (by decide) _
  exact_mod_cast (Nat.floor_lt' (by positivity : (8 : ℕ) ^ cap r ≠ 0)).mp h

/-- At the cap, the geometric factor covers three powers of length
after squaring. -/
theorem shift (hv : 0 ≤ v) (h : (32 : ℝ) ^ cap r * v ≤ w) : r ^ 3 * v ^ 2 ≤ w ^ 2 := by
  have small : r ^ 3 ≤ (8 ^ cap r : ℝ) ^ 3 :=
    (show Odd 3 by decide).strictMono_pow.monotone (upper r).le
  have big : (8 ^ cap r : ℝ) ^ 3 ≤ (32 ^ cap r : ℝ) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← pow_mul (32 : ℝ), Nat.mul_comm (cap r), pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  refine (mul_le_mul_of_nonneg_right (small.trans big) (sq_nonneg v)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h 2

def partialSum (z : ℕ → Lattice → ℝ) (m : ℕ) (k : Lattice) : ℝ :=
  ∑ j ∈ Finset.Icc 1 m, (32 : ℝ)^j * z j k

def stopped (z : ℕ → Lattice → ℝ) (k : Lattice) : ℝ :=
  z (cap (length k)) k

/-- The weak norm of one partial sum pays both shifted norms on a
finite set. The index m depends only on that set, never on the date
or the values of z. -/
theorem diagonal (S : Finset Lattice) :
    ∃ m : ℕ, ∀ z : ℕ → Lattice → ℝ, (∀ j k, 0 ≤ z j k) →
      (∑ k ∈ S, length k ^ 3 * stopped z k ^ 2) ≤
        (∑ k ∈ S, partialSum z m k ^ 2) ∧
      (∑ k ∈ S, length k * stopped z k ^ 2) ≤
        ∑ k ∈ S, partialSum z m k ^ 2 / length k ^ 2 := by
  let m := S.sup (fun k => cap (length k))
  refine ⟨m, fun z hz => ?_⟩
  have each (k) (hk : k ∈ S) :
      length k ^ 3 * stopped z k ^ 2 ≤ partialSum z m k ^ 2 := by
    have mem : cap (length k) ∈ Finset.Icc 1 m :=
      Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Finset.le_sup (f := fun p => cap (length p)) hk⟩
    exact shift (hz _ _) (Finset.single_le_sum (f := fun j => (32:ℝ)^j * z j k)
      (fun j _ => mul_nonneg (by positivity) (hz j k)) mem)
  refine ⟨Finset.sum_le_sum each, Finset.sum_le_sum fun k hk => ?_⟩
  by_cases h : length k = 0
  · simp [h]
  apply (le_div_iff₀ (sq_pos_of_ne_zero h)).mpr
  exact (show length k * stopped z k ^ 2 * length k ^ 2 =
    length k ^ 3 * stopped z k ^ 2 by ring).trans_le (each k hk)

/-- This counts signed keys, including the origin. -/
theorem cube_size (hr : 1 ≤ r) (hn : n + 1 ≤ cap r) :
    ((cube (2 ^ n)).card : ℝ) ≤ 27 * r := by
  rw [card_cube]
  push_cast
  have one : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  calc
    _ ≤ (3 * (2 : ℝ) ^ n) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = 27 * (8 : ℝ) ^ n := by rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    _ ≤ 27 * r := mul_le_mul_of_nonneg_left (lower hr hn) (by norm_num)

theorem outside (hp : p ∉ cube (2 ^ n)) :
    (max 1 (length p))⁻¹ ≤ (1 / 2 : ℝ) ^ n := by
  have h : 2 ^ n < radius p := lt_of_not_ge (fun le => hp ((mem_cube p _).mpr le))
  have l : (2 : ℝ) ^ n < (radius p : ℝ) := by exact_mod_cast h
  rw [div_pow, one_pow, ← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (l.le.trans ((radius_le p).trans (le_max_right _ _)))

end
end APulso.RelayRank
