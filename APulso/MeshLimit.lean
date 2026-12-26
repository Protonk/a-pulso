import APulso.EditedMesh
import APulso.MeshBudget
import APulso.PartialCell
import APulso.Limits
import APulso.TrackLimit

/-! Arbitrary partitions with vanishing maximum length converge to a
supplied regular solution. Each fixed intervention has its own reference
path and rate constant. No existence hypothesis for the discrete
replays is needed to obtain the limit of their fresh readings. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set Filter
open scoped Topology
noncomputable section

variable {ι : Type*} {l : Filter ι} {size : ι → ℝ}
variable {g v u P : ℝ → State} {f : ℝ → Coeffs} {d : State} {H F M τ : ℝ}

theorem meshError_tendsto (H F M t : ℝ) (fine : Tendsto size l (𝓝 0)) :
    Tendsto (fun i => meshError H F M (size i) t) l (𝓝 0) := by
  simpa only [meshError,mul_zero,zero_mul] using
    (((fine.const_mul (cellRate H F M)).const_mul 5).mul_const t)

theorem Arc.restrict {s t : ℝ} (hv : Arc v f 0 H) (hs : 0 ≤ s) (ht : t ≤ H) :
    Arc v f s t :=
  ⟨hv.regular.mono (Icc_subset_Icc hs ht),
    fun x hx => hv.equation x ⟨hs.trans hx.1,hx.2.trans_le ht⟩⟩

namespace Mesh

theorem edited_limit (p : ∀ i, Mesh (size i) H) (fine : Tendsto size l (𝓝 0))
    (data : Input f P H F) (ht : τ ∈ Icc 0 H)
    (pre : Arc v f 0 τ) (post : Arc u f τ H) (jump : u τ = addKick (v τ) d) :
    (∀ᶠ i in l, ∃ y, ∃ w : History (v 0) y, w.events = (p i).edited P d τ) ∧
    Tendsto (fun i => fresh ((p i).edited P d τ) (v 0)) l (𝓝 (observable (u H))) := by
  obtain ⟨M,bound⟩ := edited_rate data ht pre post jump
  have track := fun i => bound (p i)
  have pos := mul_pos (arcWeight_pos v 0 τ) (arcWeight_pos u τ H)
  have err := meshError_tendsto H F M H fine
  refine ⟨?_,Tracks.fresh_tendsto pos track err⟩
  filter_upwards [err.eventually_lt_const pos] with i small
  obtain ⟨y,w,eq,_⟩ := (track i).exact_start small
  exact ⟨y,w,eq⟩

/-- The limit for true right-endpoint cell integrals of a continuous
projected force, with a single insertion at the specified time. -/
theorem edited_tendsto (p : ∀ i, Mesh (size i) H) (fine : Tendsto size l (𝓝 0))
    (hH : 0 ≤ H) (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    (ht : τ ∈ Icc 0 H) (pre : Arc v (fun x => (g x).val) 0 τ)
    (post : Arc u (fun x => (g x).val) τ H) (jump : u τ = addKick (v τ) d) :
    Tendsto (fun i => fresh ((p i).edited (Primitive.path g hH) d τ) (v 0)) l
      (𝓝 (observable (u H))) := by
  obtain ⟨_,data⟩ := Primitive.has_input g hH cg
  exact (edited_limit p fine data ht pre post jump).2

/-- The strict integrated budget gives actual histories for every
partition. Their terminal states, actions and switch-off readings
converge to those of the supplied path with its jump. -/
theorem replay_tendsto {m : ℝ} (p : ∀ i, Mesh (size i) H) (fine : Tendsto size l (𝓝 0))
    (hH : 0 ≤ H) (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    (ht : τ ∈ Icc 0 H) (pre : Arc v (fun x => (g x).val) 0 τ)
    (post : Arc u (fun x => (g x).val) τ H) (jump : u τ = addKick (v τ) d)
    (hm : 0 < m) (budget : 3 * ((∫ x in (0:ℝ)..H, minusOne (g x).val) + minusOne d.val)
      ≤ observable (v 0) - m) :
    ∃ (y : ι → State) (w : ∀ i, History (v 0) (y i)),
      (∀ i, (w i).events = (p i).edited (Primitive.path g hH) d τ ∧ m ≤ (w i).reading) ∧
      Tendsto (fun i => minusOne ((y i).val - (u H).val)) l (𝓝 0) ∧
      Tendsto (fun i => (w i).action) l (𝓝
        ((∫ t in 0..τ, wiener (v t).val ^ 2) + ∫ t in τ..H, wiener (u t).val ^ 2)) ∧
      Tendsto (fun i => observable (y i)) l (𝓝 (observable (u H))) := by
  choose y w ok using fun i => (p i).replay_budget g hH cg (v 0) d hm ht budget
  obtain ⟨F,data⟩ := Primitive.has_input g hH cg
  obtain ⟨M,bound⟩ := edited_rate data ht pre post jump
  have track := fun i => bound (p i)
  have pos := mul_pos (arcWeight_pos v 0 τ) (arcWeight_pos u τ H)
  have err := meshError_tendsto H F M H fine
  obtain ⟨endpoint,action⟩ := Tracks.realized_tendsto pos track err w (fun i => (ok i).1)
  refine ⟨y,w,ok,endpoint,?_,observable_tendsto endpoint⟩
  simpa only [arcWeight, ← Real.exp_add, ← neg_add,Real.log_exp,neg_neg] using action

end Mesh
end
end APulso
