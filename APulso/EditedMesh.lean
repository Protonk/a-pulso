import APulso.MeshTrack

/-! Insert a fixed impulse at its actual clock. Even inside a cell
the force increment is evaluated on the original unsplit interval. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set
noncomputable section
variable {v u P : ℝ → State} {f : ℝ → Coeffs} {d : State} {h s t H F M τ : ℝ}

namespace Mesh

/-- The one cell containing the intervention. The same undelivered
impulse P(τ) − P(s) is subtracted on both sides of the jump. -/
theorem straddling (before : Arc v f 0 τ) (after : Arc u f τ H)
    (jump : u τ = addKick (v τ) d) (data : Input f P H F)
    (mv : ∀ x ∈ Icc 0 τ, wiener (v x).val ≤ M)
    (mu : ∀ x ∈ Icc τ H, wiener (u x).val ≤ M)
    (hs : 0 ≤ s) (left : s ≤ τ) (right : τ ≤ t) (ht : t ≤ H) (width : t-s ≤ h) :
    Tracks [.coast (τ-s), .kick d, .coast (t-τ), .kick (stateDifference (P t) (P s))]
      (v s) (u t) (arcWeight v s τ * arcWeight u τ t) (meshError H F M h (t-s)) := by
  have first := before.track_segment data mv hs le_rfl hs left le_rfl (right.trans ht)
    (show τ-s ≤ h by linarith)
  rw [offset_left] at first
  have next := first.append (Tracks.kick _ d)
  rw [offset_jump P s jump, mul_one, add_zero] at next
  have last := after.track_segment data mu hs left le_rfl right ht ht width
  have combined := (next.append last).append (Tracks.kick _ (stateDifference (P t) (P s)))
  have balance : meshError H F M h (τ-s) + meshError H F M h (t-τ) =
      meshError H F M h (t-s) := by unfold meshError; ring
  simpa only [offset_close, mul_one, add_zero, balance, List.nil_append, List.cons_append]
    using combined

/-- With the prescribed path on each side, both endpoint errors are
first order in the largest cell length. No a priori bound on the
number of cells or lower bound on their lengths occurs. -/
theorem track_edited (p : Mesh h t) (before : Arc v f 0 τ) (after : Arc u f τ H)
    (jump : u τ = addKick (v τ) d) (data : Input f P H F)
    (mv : ∀ x ∈ Icc 0 τ, wiener (v x).val ≤ M)
    (mu : ∀ x ∈ Icc τ H, wiener (u x).val ≤ M)
    (lo : 0 ≤ τ) (hi : τ ≤ t) (ht : t ≤ H) :
    Tracks (p.edited P d τ) (v 0) (u t)
      (arcWeight v 0 τ * arcWeight u τ t) (meshError H F M h t) := by
  induction p with
  | start =>
    obtain rfl := le_antisymm hi lo
    simpa only [edited,jump,arcWeight_self,mul_one,meshError,mul_zero]
      using Tracks.kick (v 0) d
  | @step s t p le width ih =>
    rw [edited,← meshError_join H F M h s t]
    split
    next early =>
      have first := ih early (le.trans ht)
      have last := after.track_cell data mu p.nonneg early le ht ht width
      rw [← after.weight_mul le_rfl early le ht,← mul_assoc]
      exact first.append last
    next late =>
      have left := le_of_not_ge late
      have first := p.track_to before data mv left (le.trans ht)
      have last := straddling before after jump data mv mu p.nonneg left hi ht width
      rw [show t-s-(τ-s) = t-τ by ring,← before.weight_mul le_rfl p.nonneg left le_rfl,
        mul_assoc]
      exact first.append last

/-- A common rate for every partition, chosen for this one replay. -/
theorem edited_rate (data : Input f P H F) (ht : τ ∈ Icc 0 H)
    (pre : Arc v f 0 τ) (post : Arc u f τ H) (jump : u τ = addKick (v τ) d) :
    ∃ M : ℝ, ∀ {h : ℝ} (p : Mesh h H), Tracks (p.edited P d τ) (v 0) (u H)
      (arcWeight v 0 τ * arcWeight u τ H) (meshError H F M h H) := by
  obtain ⟨A,_,ha⟩ := pre.mass_bound
  obtain ⟨B,_,hb⟩ := post.mass_bound
  refine ⟨max A B,?_⟩
  intro h p
  exact p.track_edited pre post jump data
    (fun x hx => (ha x hx).trans (le_max_left _ B))
    (fun x hx => (hb x hx).trans (le_max_right A _)) ht.1 ht.2 le_rfl

end Mesh
end
end APulso
