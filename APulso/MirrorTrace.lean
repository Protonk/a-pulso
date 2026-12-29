import APulso.MirrorAddress
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Function.Iterate
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp

/-! For a rotation of rational trace A/B in lowest terms, a return to the
lattice after j steps forces B^j to divide the squared radius. Following
each point to its last step in a finite shell bounds the number of
points in terms of the number whose reflection is missing. -/

namespace APulso.MirrorTrace
open MirrorAddress Function Finset

variable {A B D : ℤ}

/-- Numerator after clearing the denominator B^j in the trace recurrence. -/
def traceNum (A B : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => A
  | j+2 => A * traceNum A B (j+1) - B^2 * traceNum A B j

theorem reduced (h : IsCoprime A B) (j : ℕ) :
    IsCoprime (traceNum A B (j+1)) B := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [traceNum, pow_two, mul_assoc B]
    exact IsCoprime.sub_mul_left_left_iff.mpr (h.mul_left ih)

def powerTrace (A B : ℤ) (j : ℕ) : ℚ := traceNum A B j / (B : ℚ)^j

/-- Multiplying the trace by D clears the denominator exactly when B^j
divides D. This includes the initial trace at j = 0. -/
theorem trace_integral_iff (h : IsCoprime A B) (hb : B ≠ 0) (j : ℕ) :
    (∃ n : ℤ, powerTrace A B j * D = n) ↔ B^j ∣ D := by
  have cop : IsCoprime (traceNum A B j) (B^j) := by
    cases j with
    | zero => rw [pow_zero]; exact isCoprime_one_right
    | succ j => exact (reduced h j).pow_right
  have nb : (B : ℚ)^j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hb)
  simp only [powerTrace, div_mul_eq_mul_div, div_eq_iff nb]
  constructor
  · rintro ⟨n, hn⟩
    apply cop.symm.dvd_of_dvd_mul_left
    refine ⟨n, ?_⟩
    rw [mul_comm (B^j)]
    exact_mod_cast hn
  · rintro ⟨n, rfl⟩
    refine ⟨traceNum A B j * n, ?_⟩
    push_cast
    ring

theorem recurrence (A : ℤ) (hb : B ≠ 0) (j : ℕ) :
    powerTrace A B (j+2) =
      A / (B : ℚ) * powerTrace A B (j+1) - powerTrace A B j := by
  have nb : (B : ℚ) ≠ 0 := by exact_mod_cast hb
  simp only [powerTrace, traceNum, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    pow_add, pow_one]
  field_simp

/-- Send each point to its last point before leaving, together with the
number of steps taken. Injectivity allows recovery of the starting point. -/
theorem card_le_exits {ι : Type*} [DecidableEq ι] {f : ι → ι}
    (hf : Injective f) (S : Finset ι) (v : ℕ)
    (escape : ∀ x ∈ S, f^[v+1] x ∉ S) :
    S.card ≤ (S.filter fun x => f x ∉ S).card * (v+1) := by
  have exit (x : ι) (hx : x ∈ S) (n : ℕ) (out : f^[n+1] x ∉ S) :
      ∃ j ≤ n, f^[j] x ∈ S ∧ f (f^[j] x) ∉ S := by
    induction n with
    | zero => exact ⟨0, le_rfl, hx, out⟩
    | succ n ih =>
      by_cases last : f^[n+1] x ∈ S
      · exact ⟨n+1, le_rfl, last, by rwa [← iterate_succ_apply' f]⟩
      obtain ⟨j, hj, h⟩ := ih last
      exact ⟨j, Nat.le_succ_of_le hj, h⟩
  choose! j hj stay leave using fun x hx => exit x hx v (escape x hx)
  rw [← card_range (v+1), ← card_product]
  apply card_le_card_of_injOn (fun x => (f^[j x] x, j x))
  · intro x hx
    exact mem_product.mpr ⟨mem_filter.mpr ⟨stay x hx, leave x hx⟩,
      mem_range.mpr (Nat.lt_succ_of_le (hj x hx))⟩
  · intro x _ y _ eq
    obtain ⟨endpt, steps⟩ := Prod.mk.inj eq
    rw [steps] at endpt
    exact hf.iterate _ endpt

abbrev Point := ℚ × ℚ

/-- Reflection in the horizontal axis, preserving both coordinate parities. -/
def across (p : Point) : Point := (p.1, -p.2)

def step (k p : Point) : Point := mirror k (across p)

def stepTrace (k : Point) : ℚ := 2 * (k.1^2 - k.2^2) / MirrorAddress.sq k

variable {k : Point}

private theorem across_injective : Injective across := by
  have inv : Involutive across := by intro p; simp [across]
  exact inv.injective

theorem step_injective (hk : MirrorAddress.sq k ≠ 0) : Injective (step k) := by
  have inv : Involutive (mirror k) := by
    intro p
    rw [mirror, dot_mirror hk]
    simp [mirror]
  exact inv.injective.comp across_injective

private theorem step_twice (hk : MirrorAddress.sq k ≠ 0) (p q : Point) :
    2 * dot p (step k (step k q)) =
      stepTrace k * (2 * dot p (step k q)) - 2 * dot p q := by
  simp only [step, stepTrace, across, mirror, dot]
  field_simp
  unfold MirrorAddress.sq dot
  ring

/-- The rational trace multiplied by the squared radius is twice a dot
product. The latter is integral whenever the two endpoints are. -/
theorem trace_dot (hk : MirrorAddress.sq k ≠ 0) (hb : B ≠ 0)
    (ht : A / (B : ℚ) = stepTrace k) (p : Point) (j : ℕ) :
    powerTrace A B j * MirrorAddress.sq p = 2 * dot p ((step k)^[j] p) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [powerTrace, traceNum, MirrorAddress.sq]
  | one =>
    simp only [powerTrace, traceNum, pow_one, ht, stepTrace, iterate_one,
      step, mirror, across, dot]
    field_simp
    unfold MirrorAddress.sq dot
    ring
  | more j h₀ h₁ =>
    rw [recurrence A hb, sub_mul, mul_assoc, h₁, h₀, ht]
    simp only [iterate_succ_apply']
    exact (step_twice hk _ _).symm

theorem dvd_of_return (hk : MirrorAddress.sq k ≠ 0) (h : IsCoprime A B)
    (hb : B ≠ 0) (ht : A / (B : ℚ) = stepTrace k) (p q : Key) (j : ℕ)
    (ends : (step k)^[j] (embed p) = embed q) : B^j ∣ MirrorAddress.sq p := by
  apply (trace_integral_iff h hb j).mp
  refine ⟨2 * dot p q, ?_⟩
  rw [← sq_embed, trace_dot hk hb ht, ends, dot_embed]
  norm_cast

/-- On a shell closed under horizontal reflection, a fraction of at least
1/(v+1) have their axial reflection outside the shell. Include the
entire admissible parity class to count arithmetic failures. -/
theorem card_le_missing (hk : MirrorAddress.sq k ≠ 0) (h : IsCoprime A B)
    (hb : B ≠ 0) (ht : A / (B : ℚ) = stepTrace k) (S : Finset Point)
    (shell : ∀ x ∈ S, ∃ p : Key, embed p = x ∧ MirrorAddress.sq p = D)
    (closed : ∀ x ∈ S, across x ∈ S) (v : ℕ) (stop : ¬ B^(v+1) ∣ D) :
    S.card ≤ (S.filter fun x => mirror k x ∉ S).card * (v+1) := by
  have escape (x : Point) (hx : x ∈ S) : (step k)^[v+1] x ∉ S := by
    obtain ⟨p, rfl, hp⟩ := shell x hx
    intro back
    obtain ⟨q, hq, _⟩ := shell _ back
    exact stop (hp ▸ dvd_of_return hk h hb ht p q _ hq.symm)
  refine (card_le_exits (step_injective hk) S v escape).trans (Nat.mul_le_mul_right _ ?_)
  refine card_le_card_of_injOn across ?_ across_injective.injOn
  intro x hx
  obtain ⟨mem, out⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨closed x mem, out⟩

end APulso.MirrorTrace
