import Toromi.LifetimeLatticeBound

namespace APulso.Brocot
open Toromi Toromi.Sobolev Finset

/-- A radial majorant on one shell, with its surface factor already included. -/
theorem shell_bound (m : ℕ) (f : Lattice → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hf : ∀ k, radius k = m+1 → f k ≤ c) :
    (∑ k ∈ cube (m+1), f k) ≤ (∑ k ∈ cube m, f k) + 26*((m:ℝ)+1)^2*c := by
  have sub : cube m ⊆ cube (m+1) := by
    intro k hk
    rw [mem_cube] at *
    omega
  have size : ((cube (m+1) \ cube m).card : ℝ) ≤ 26*((m:ℝ)+1)^2 := by
    rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub), card_cube, card_cube]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have h : (∑ k ∈ cube (m+1) \ cube m, f k) ≤ ∑ _k ∈ cube (m+1) \ cube m, c := by
    apply sum_le_sum
    intro k hk
    obtain ⟨hi, ho⟩ := mem_sdiff.mp hk
    rw [mem_cube] at hi ho
    exact hf k (by omega)
  rw [sum_const, nsmul_eq_mul] at h
  rw [← sum_sdiff sub, add_comm]
  exact add_le_add le_rfl (h.trans (mul_le_mul_of_nonneg_right size hc))

private theorem lower (k : Lattice) (m : ℕ) (h : radius k = m+1) :
    (m : ℝ)+1 ≤ length k := by simpa [h] using radius_le k

theorem low_sum (n : ℕ) : (∑ k ∈ cube n, (length k)⁻¹ ^ 2) ≤ 26*(n:ℝ) := by
  induction n with
  | zero => simp [cube, length, vector]
  | succ n ih =>
    have h := shell_bound n (fun k => (length k)⁻¹ ^ 2) (1 / ((n:ℝ)+1)^2)
      (by positivity) (by
        intro k hk
        rw [inv_pow, ← one_div]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ (by positivity) (lower k n hk) 2))
    rw [show 26*((n:ℝ)+1)^2*(1/((n:ℝ)+1)^2) = 26 by field_simp] at h
    push_cast
    linarith

theorem high_sum (n : ℕ) (hn : 0 < n) (S : Finset Lattice)
    (out : ∀ k ∈ S, k ∉ cube n) :
    (∑ k ∈ S, 1 / length k ^ 4) ≤ 26 / (n:ℝ) := by
  let f := fun k : Lattice => if k ∈ S then 1 / length k ^ 4 else (0 : ℝ)
  have tail (m : ℕ) (hm : n ≤ m) :
      (∑ k ∈ cube m, f k) ≤ 26/(n:ℝ) - 26/(m:ℝ) := by
    induction m, hm using Nat.le_induction with
    | base =>
      rw [sub_self]
      exact sum_nonpos fun k hk => by simp [f, show k ∉ S from fun h => out k h hk]
    | succ m hm ih =>
      have hp : 0 < (m : ℝ) := by exact_mod_cast hn.trans_le hm
      have h := shell_bound m f (1 / ((m:ℝ)+1)^4) (by positivity) (by
        intro k hk
        unfold f
        split
        · exact one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_left₀ (by positivity) (lower k m hk) 4)
        · positivity)
      have step : 26*((m:ℝ)+1)^2*(1/((m:ℝ)+1)^4) ≤ 26/(m:ℝ)-26/((m:ℝ)+1) := by
        field_simp
        nlinarith
      push_cast
      linarith
  let m := n + S.sup radius
  have sub : S ⊆ cube m := fun k hk =>
    (mem_cube k _).2 ((le_sup hk (f := radius)).trans (Nat.le_add_left _ _))
  have h := tail m (Nat.le_add_right _ _)
  rw [show (∑ k ∈ cube m, f k) = ∑ k ∈ S, 1 / length k ^ 4 by
    simp [f, inter_eq_right.mpr sub]] at h
  exact h.trans (sub_le_self _ (by positivity))

end APulso.Brocot
