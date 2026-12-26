import APulso.Mesh

/-! A grid of a prescribed step size, with a possibly shorter final cell. -/

namespace APulso.Mesh
open Filter
open scoped Topology

theorem exists_mesh {h T : ℝ} (hh : 0 < h) (hT : 0 ≤ T) : Nonempty (Mesh h T) := by
  obtain ⟨n, bound⟩ := exists_nat_ge (T / h)
  rw [div_le_iff₀ hh] at bound
  induction n generalizing T with
  | zero =>
    have eq : T = 0 := le_antisymm (by simpa using bound) hT
    subst T
    exact ⟨start⟩
  | succ n ih =>
    by_cases early : T ≤ n * h
    · exact ih hT early
    obtain ⟨p⟩ := ih (T := n * h) (by positivity) le_rfl
    push_cast at bound
    exact ⟨p.step (not_le.mp early).le (by linarith)⟩

/-- In particular, histories at a fixed horizon admit vanishing mesh sizes. -/
theorem vanishing {T : ℝ} (hT : 0 ≤ T) :
    ∃ h : ℕ → ℝ, (∀ n, 0 ≤ h n) ∧ Tendsto h atTop (𝓝 0) ∧ Nonempty (∀ n, Mesh (h n) T) :=
  ⟨fun n => 1 / ((n : ℝ) + 1), fun _ => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat, ⟨fun _ => (exists_mesh (by positivity) hT).some⟩⟩

end APulso.Mesh
