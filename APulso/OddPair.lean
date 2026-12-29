import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A vertical correction with a source only at row zero. After rotating
the coefficients by powers of -i, a pair of zeros straddling row n
determines all higher rows outside a single countable set of dates. -/

namespace APulso.OddPair
open Set Filter Real
open scoped Topology
noncomputable section

private def exceptional (f : ℝ → ℝ) : Set ℝ :=
  {t | f t = 0 ∧ 𝓝[{x | f x = 0} ∩ Ioi t] t = ⊥}

private theorem small (f : ℝ → ℝ) : (exceptional f).Countable :=
  countable_setOfPred_isolated_right_within (s := {x | f x = 0})

private theorem flat {f : ℝ → ℝ} {r t : ℝ} (h : t ∉ exceptional f)
    (zero : f t = 0) (rate : HasDerivAt f r t) : r = 0 := by
  by_contra ne
  apply h
  refine ⟨zero, empty_mem_iff_bot.mp ?_⟩
  have sub : {x | f x = 0} ∩ Ioi t ⊆ ({t}ᶜ : Set ℝ) :=
    fun _ hx => ne_of_gt hx.2
  have e := (rate.eventually_ne (c := 0) ne).filter_mono (nhdsWithin_mono t sub)
  filter_upwards [e, self_mem_nhdsWithin] with x he hx
  exact (he hx.1).elim

/-- Expressions in exp(t) with nonnegative coefficients. -/
private inductive PosExp : (ℝ → ℝ) → Prop
  | const (c : ℝ) (hc : 0 ≤ c) : PosExp (fun _ => c)
  | exp : PosExp Real.exp
  | add {f g} : PosExp f → PosExp g → PosExp (f + g)
  | mul {f g} : PosExp f → PosExp g → PosExp (f * g)

private theorem PosExp.nonneg {f} (h : PosExp f) (t : ℝ) : 0 ≤ f t := by
  induction h with
  | const _ hc => exact hc
  | exp => exact (exp_pos _).le
  | add _ _ ih ik => exact add_nonneg ih ik
  | mul _ _ ih ik => exact mul_nonneg ih ik

private theorem PosExp.diff {f} (h : PosExp f) :
    PosExp (deriv f) ∧ ∀ t, HasDerivAt f (deriv f t) t := by
  suffices ∃ g, PosExp g ∧ ∀ t, HasDerivAt f (g t) t by
    obtain ⟨g,hg,dg⟩ := this
    rw [show deriv f = g from funext fun t => (dg t).deriv]
    exact ⟨hg,dg⟩
  induction h with
  | const c _ => exact ⟨_,.const 0 le_rfl, fun t => hasDerivAt_const t c⟩
  | exp => exact ⟨_,.exp,Real.hasDerivAt_exp⟩
  | add _ _ ih ik =>
    obtain ⟨_,p,dp⟩ := ih
    obtain ⟨_,q,dq⟩ := ik
    exact ⟨_,.add p q,fun t => (dp t).add (dq t)⟩
  | mul hf hg ih ik =>
    obtain ⟨_,p,dp⟩ := ih
    obtain ⟨_,q,dq⟩ := ik
    exact ⟨_,.add (.mul p hg) (.mul hf q),fun t => (dp t).mul (dq t)⟩

def rate (j : ℕ) : ℝ := 1 + (j : ℝ)^2

def step (t : ℝ) : ℝ := exp (-t) / 4

/-- If the rows on both sides of n vanish, the row at n+1+k
must equal P n k times the row at n outside the exceptional set. -/
private def P (n : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => fun _ => 1
  | k+2 => P n k + ((fun _ => (4:ℝ)) * exp) *
      (deriv (P n (k+1)) + (fun _ => rate (n+k+2) - rate n) * P n (k+1))

private theorem larger (n k : ℕ) : 0 ≤ rate (n+k+2) - rate n := by
  unfold rate
  apply sub_nonneg.mpr
  gcongr
  omega

private theorem positive (n k : ℕ) : PosExp (P n k) := by
  induction k using Nat.twoStepInduction with
  | zero => exact .const 0 le_rfl
  | one => exact .const 1 zero_le_one
  | more k h g =>
    rw [P]
    exact .add h (.mul (.mul (.const 4 (by norm_num)) .exp)
      (.add g.diff.1 (.mul (.const _ (larger n k)) g)))

private theorem lower (n j : ℕ) (t : ℝ) : 1 ≤ P n (2*j+1) t := by
  induction j with
  | zero => simp [P]
  | succ j ih =>
    rw [show 2*(j+1)+1 = 2*j+1+2 by omega, P]
    exact ih.trans (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (exp_pos t).le)
      (add_nonneg ((positive n _).diff.1.nonneg t)
        (mul_nonneg (larger n _) ((positive n _).nonneg t)))))

variable {z : ℕ → ℝ → ℝ} {t : ℝ}

/-- Row equations and decay at one date. The central row may have
any source. The other rows only exchange with their two neighbors. -/
structure Chain (z : ℕ → ℝ → ℝ) (t : ℝ) : Prop where
  decay : Tendsto (fun j => z j t) atTop (𝓝 0)
  law : ∀ j : ℕ, HasDerivAt (z (j+1))
    (-rate (j+1) * z (j+1) t + step t * (z (j+2) t - z j t)) t

private def excluded (z : ℕ → ℝ → ℝ) : Set ℝ :=
  (⋃ j, exceptional (z j)) ∪ (⋃ n, ⋃ k, exceptional (z (n+k+1) - P n k * z n))

private theorem countable (z : ℕ → ℝ → ℝ) : (excluded z).Countable :=
  (countable_iUnion fun j => small (z j)).union
    (countable_iUnion fun _ => countable_iUnion fun _ => small _)

private theorem neighbors (chain : Chain z t) (good : t ∉ excluded z)
    (j : ℕ) (zero : z (j+1) t = 0) : z (j+2) t = z j t := by
  have ok : t ∉ exceptional (z (j+1)) :=
    fun h => good (Or.inl (mem_iUnion.mpr ⟨_, h⟩))
  have e := flat ok zero (chain.law j)
  rw [zero, mul_zero, zero_add] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left
    (show 0 < step t by unfold step; positivity).ne')

private theorem outwards (chain : Chain z t) (good : t ∉ excluded z)
    {n : ℕ} (middle : HasDerivAt (z n) (-rate n * z n t) t)
    (hole : z (n+1) t = 0) (k : ℕ) :
    z (n+k+1) t = P n k t * z n t := by
  induction k using Nat.twoStepInduction with
  | zero => simp [P, hole]
  | one => simpa [P] using neighbors chain good n hole
  | more k h g =>
    have ok : t ∉ exceptional (z (n+(k+1)+1) - P n (k+1) * z n) :=
      fun he => good (Or.inr (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨k+1,he⟩⟩))
    have e := flat ok (sub_eq_zero.mpr g)
      ((chain.law (n+(k+1))).sub (((positive n (k+1)).diff.2 t).mul middle))
    rw [g, show n+(k+1) = n+k+1 by omega, h, step, exp_neg] at e
    rw [P]
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [show n+(k+2)+1 = n+k+1+2 by omega]
    field_simp at e
    linarith only [e]

private theorem middle_zero (chain : Chain z t) (good : t ∉ excluded z)
    (j : ℕ) (left : z j t = 0) (right : z (j+2) t = 0) : z (j+1) t = 0 := by
  have middle := chain.law j
  rw [left, right, sub_zero, mul_zero, add_zero] at middle
  have motion : Tendsto (fun k : ℕ => j+1+(2*k+1)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun k : ℕ => k) (fun k => by omega) tendsto_id
  have lim := tendsto_zero_iff_norm_tendsto_zero.mp (chain.decay.comp motion)
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto lim
  filter_upwards with k
  simp only [Function.comp_apply, Real.norm_eq_abs]
  rw [outwards chain good middle right, abs_mul, abs_of_pos (zero_lt_one.trans_le (lower _ _ _))]
  exact le_mul_of_one_le_left (abs_nonneg _) (lower _ _ _)

private theorem adjacent (chain : Chain z t) (good : t ∉ excluded z)
    (j : ℕ) (left : z j t = 0) (right : z (j+1) t = 0) : ∀ i, z i t = 0 := by
  have base : z 0 t = 0 ∧ z 1 t = 0 := by
    induction j with
    | zero => exact ⟨left,right⟩
    | succ j ih => exact ih ((neighbors chain good j left).symm.trans right) left
  intro i
  induction i using Nat.twoStepInduction with
  | zero => exact base.1
  | one => exact base.2
  | more i h g => exact (neighbors chain good i g).trans h

/-- A single countable set suffices for every pair, regardless of the
input at row zero. Only dates with a decaying chain are tested. -/
theorem pair (z : ℕ → ℝ → ℝ) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ t ∉ E, Chain z t →
      ∀ j : ℕ, z j t = 0 → z (j+2) t = 0 → ∀ i, z i t = 0 := by
  refine ⟨excluded z, countable z, fun _ good chain j left right => ?_⟩
  exact adjacent chain good j left (middle_zero chain good j left right)

/-- Outside the same exceptions the source must also vanish.
Here the input is the real coefficient at the central key. -/
theorem pair_source (z : ℕ → ℝ → ℝ) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ t ∉ E, Chain z t →
      ∀ h : ℝ, HasDerivAt (z 0) (-z 0 t + 2 * step t * z 1 t + h) t →
      ∀ j : ℕ, z j t = 0 → z (j+2) t = 0 → (∀ i, z i t = 0) ∧ h = 0 := by
  refine ⟨excluded z, countable z, fun t good chain h law j left right => ?_⟩
  have vanish := adjacent chain good j left (middle_zero chain good j left right)
  have ok : t ∉ exceptional (z 0) := fun e => good (Or.inl (mem_iUnion.mpr ⟨0,e⟩))
  exact ⟨vanish, by simpa [vanish] using flat ok (vanish 0) law⟩

end
end APulso.OddPair
