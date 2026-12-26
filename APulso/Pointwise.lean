import APulso.ActionSamples
import APulso.Limits
import APulso.Physical

/-! One finite message for pointwise limits of retrospective answers.
The horizon is fixed and the extra intervention occurs at its actual
clock. We assume convergence, leaving its dynamical proof separate. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure Filter
open Modes (Ball)
open scoped Topology
noncomputable section
variable {a b : State} {T r m ε : ℝ} {ι : Type*} {l : Filter ι} {endState : ι → State}

/-- The same word recurs frequently enough to test every single fixed
question against its limit. The limiting reader uses the limiting endpoint. -/
theorem StableReader.limit_partial {n : ℕ}
    {read : (Fin n → Bool) → Ball r → ℝ → ℝ → State → ℝ}
    (stable : StableReader read) [l.NeBot]
    {value : ι → Ball r → ℝ → ℝ}
    (works : ∀ᶠ i in l, ∃ msg, ∀ t ∈ Set.Icc 0 T, ∀ d,
      |read msg d t T (endState i) - value i d t| ≤ ε)
    (endpoint : Tendsto (fun i => minusOne ((endState i).val - b.val)) l (𝓝 0)) :
    ∃ msg, ∀ t ∈ Set.Icc 0 T, ∀ d z,
      Tendsto (fun i => value i d t) l (𝓝 z) → |read msg d t T b - z| ≤ ε := by
  obtain ⟨msg, often⟩ := frequently_exists.mp works.frequently
  refine ⟨msg,?_⟩
  intro t ht d z pointwise
  have conv : Tendsto (fun i => read msg d t T (endState i)) l (𝓝 (read msg d t T b)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (g := fun i => 3 * minusOne ((endState i).val - b.val))
      (fun _ => dist_nonneg) (fun i => ?_) ?_
    · rw [Real.dist_eq]
      exact stable msg d t T (endState i) b
    · simpa only [mul_zero] using endpoint.const_mul 3
  exact le_of_tendsto_of_tendsto_of_frequently (conv.sub pointwise).abs
    tendsto_const_nhds (often.mono (fun _ ok => ok t ht d))

theorem StableReader.limit {n : ℕ}
    {read : (Fin n → Bool) → Ball r → ℝ → ℝ → State → ℝ}
    (stable : StableReader read) [l.NeBot]
    {value : ι → Ball r → ℝ → ℝ} {answer : Ball r → ℝ → ℝ}
    (works : ∀ᶠ i in l, ∃ msg, ∀ t ∈ Set.Icc 0 T, ∀ d,
      |read msg d t T (endState i) - value i d t| ≤ ε)
    (endpoint : Tendsto (fun i => minusOne ((endState i).val - b.val)) l (𝓝 0))
    (pointwise : ∀ t ∈ Set.Icc 0 T, ∀ d, Tendsto (fun i => value i d t) l (𝓝 (answer d t))) :
    ∃ msg, ∀ t ∈ Set.Icc 0 T, ∀ d, |read msg d t T b - answer d t| ≤ ε := by
  obtain ⟨msg,ok⟩ := stable.limit_partial works endpoint
  exact ⟨msg, fun t ht d => ok t ht d _ (pointwise t ht d)⟩

/-- Half of the limiting reserve eventually remains on the approximations.
No convergence of prices is needed. -/
theorem History.eventually_reserve (w : ∀ i, History a (endState i)) {A : ℝ}
    (hm : 0 < m) (time : ∀ᶠ i in l, (w i).elapsed = T)
    (endpoint : Tendsto (fun i => minusOne ((endState i).val - b.val)) l (𝓝 0))
    (spent : Tendsto (fun i => (w i).accrued T) l (𝓝 A))
    (reserve : m + 3*r ≤ Real.exp (-A) * observable b) :
    ∀ᶠ i in l, m/2 + 3*r ≤ (w i).reading := by
  have total : Tendsto (fun i => (w i).action) l (𝓝 A) := by
    refine spent.congr' ?_
    filter_upwards [time] with i eq
    exact accrued_end _ eq.le
  have read : Tendsto (fun i => (w i).reading) l (𝓝 (Real.exp (-A) * observable b)) :=
    total.neg.rexp.mul (observable_tendsto endpoint)
  exact (read.eventually (lt_mem_nhds
    (show m/2 + 3*r < Real.exp (-A) * observable b by linarith))).mono (fun _ h => le_of_lt h)

/-- Fix the tolerance, the terminal reserve, the horizon and an action
modulus for the *limits*. Choose a width and a reader before any limiting
path or mesh is specified. Pointwise convergence suffices for both the
original action and the edited answers. -/
theorem limit_reader_partial (r : ℝ) (hT : 0 ≤ T) (hm : 0 < m) (he : 0 < ε)
    {ω : ℝ → ℝ} (zero : ω 0 = 0) (small : ContinuousWithinAt ω (Set.Ici 0) 0) :
    ∃ n : ℕ, ∀ a : State,
      ∃ (read : (Fin n → Bool) → Ball r → ℝ → ℝ → State → ℝ), StableReader read ∧
        ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {endState : ι → State}
          (w : ∀ i, History a (endState i)) (b : State) (A : ℝ → ℝ),
          (∀ᶠ i in l, (w i).elapsed = T) →
          Tendsto (fun i => minusOne ((endState i).val - b.val)) l (𝓝 0) →
          (∀ t ∈ Set.Icc 0 T, Tendsto (fun i => (w i).accrued t) l (𝓝 (A t))) →
          m + 3*r ≤ Real.exp (-A T) * observable b →
          (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ T → A v - A u ≤ ω (v-u)) →
          ∃ msg, ∀ t ∈ Set.Icc 0 T, ∀ d : Ball r, ∀ z,
            Tendsto (fun i => fresh ((w i).editedAt d.val t) a) l (𝓝 z) →
            |read msg d t T b - z| ≤ ε := by
  obtain ⟨δ,hd,short⟩ := below_scale zero small (actionCeiling_pos (half_pos hm) he)
  have hΔ : 0 < δ/3 := by positivity
  obtain ⟨n,scheme⟩ := physical_reader T r (half_pos hm) he hΔ
  refine ⟨n, fun a => ?_⟩
  obtain ⟨read,stable,works⟩ := scheme a
  refine ⟨read,stable,?_⟩
  intro ι l ne endState w b A time endpoint spent reserve modulus
  have room := History.eventually_reserve w hm time endpoint (spent T ⟨hT,le_rfl⟩) reserve
  have win := History.eventually_window w hΔ time spent
    (η := actionCeiling (m/2) ε) (fun u v lo uv hi width =>
      (modulus u v lo uv hi).trans_lt (short _ (sub_nonneg.mpr uv) (by linarith)))
  apply stable.limit_partial (value := fun i d t => fresh ((w i).editedAt d.val t) a) _ endpoint
  filter_upwards [time, room, win] with i eq margin ok
  obtain ⟨msg,valid⟩ := works ⟨_,w i,eq.le,margin,ok⟩
  refine ⟨msg,?_⟩
  intro t ht d
  rw [← eq] at ht ⊢
  exact valid t ht d

/-- When all answers converge, one word serves the full limiting table. -/
theorem limit_reader (r : ℝ) (hT : 0 ≤ T) (hm : 0 < m) (he : 0 < ε)
    {ω : ℝ → ℝ} (zero : ω 0 = 0) (small : ContinuousWithinAt ω (Set.Ici 0) 0) :
    ∃ n : ℕ, ∀ a : State,
      ∃ (read : (Fin n → Bool) → Ball r → ℝ → ℝ → State → ℝ), StableReader read ∧
        ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {endState : ι → State}
          (w : ∀ i, History a (endState i)) (b : State) (A : ℝ → ℝ) (answer : Ball r → ℝ → ℝ),
          (∀ᶠ i in l, (w i).elapsed = T) →
          Tendsto (fun i => minusOne ((endState i).val - b.val)) l (𝓝 0) →
          (∀ t ∈ Set.Icc 0 T, Tendsto (fun i => (w i).accrued t) l (𝓝 (A t))) →
          (∀ t ∈ Set.Icc 0 T, ∀ d : Ball r, Tendsto
            (fun i => fresh ((w i).editedAt d.val t) a) l (𝓝 (answer d t))) →
          m + 3*r ≤ Real.exp (-A T) * observable b →
          (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ T → A v - A u ≤ ω (v-u)) →
          ∃ msg, ∀ t ∈ Set.Icc 0 T, ∀ d, |read msg d t T b - answer d t| ≤ ε := by
  obtain ⟨n,scheme⟩ := limit_reader_partial r hT hm he zero small
  refine ⟨n,fun a => ?_⟩
  obtain ⟨read,stable,use⟩ := scheme a
  refine ⟨read,stable,?_⟩
  intro ι l ne endState w b A answer time endpoint spent pointwise reserve modulus
  obtain ⟨msg,ok⟩ := use w b A time endpoint spent reserve modulus
  exact ⟨msg, fun t ht d => ok t ht d _ (pointwise t ht d)⟩

end
end APulso
