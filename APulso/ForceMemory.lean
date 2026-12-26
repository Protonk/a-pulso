import APulso.ContinuousMemory
import APulso.ActionModulus
import APulso.ForceBudget

/-! From force data to one message for all questions. Uniform bounds
on the opening field and the forcing rate at order three supply the
shared action modulus. The interventions need no such uniform bounds. -/

namespace APulso
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Set
open Modes (Ball)
noncomputable section

/-- Fix the width before choosing the initial state or the force.
Each permitted question has an actual replay. Its terminal value is
unambiguous by Arc.unique. -/
theorem reader_of_budget {H m r ε K : ℝ} (A : ℝ) (hH : 0 ≤ H)
    (hm : 0 < m) (hr : 0 ≤ r) (he : 0 < ε) (hK : 0 ≤ K) :
    ∃ n : ℕ, ∀ a : State, ‖hilbert3 a‖ ≤ A →
      ∃ read : (Fin n → Bool) → Ball r → ℝ → ℝ → State → ℝ, StableReader read ∧
        ∀ g : ℝ → State, ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H) →
          (∀ x ∈ Icc 0 H, ‖hilbert3 (g x)‖ ≤ K) →
          3 * ((∫ x in (0:ℝ)..H, minusOne (g x).val) + r) ≤ observable a - m →
          ∃ u : ℝ → State, u 0 = a ∧ Arc u (fun x => (g x).val) 0 H ∧
            ∃ msg, ∀ τ ∈ Icc 0 H, ∀ d : Ball r,
              ∃ v : ℝ → State, v τ = addKick (u τ) d.val ∧ Arc v (fun x => (g x).val) τ H ∧
                |read msg d τ H (u H) - observable (v H)| ≤ ε := by
  let ω x := actionRate A K H m * x
  obtain ⟨n,scheme⟩ := continuous_reader r hH hm he (ω := ω) (mul_zero _) (by unfold ω; fun_prop)
  refine ⟨n,fun a ha => ?_⟩
  obtain ⟨read,stable,use⟩ := scheme a
  refine ⟨read,stable,?_⟩
  intro g cg bound budget
  obtain ⟨u,init,hu,reserve,replay⟩ := replays_of_budget g hH cg a hm hr budget
  have floor : m ≤ arcWeight u 0 H :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ 3*r)).trans (reserve.trans
      (mul_le_of_le_one_right (arcWeight_pos _ _ _).le (G_le_one _)))
  obtain ⟨msg,ok⟩ := use g u init cg hu reserve (fun _ _ hs st ht =>
    hu.action_modulus cg bound hK (init.symm ▸ ha) hm floor hs st ht)
  refine ⟨u,init,hu,msg,?_⟩
  intro τ ht d
  obtain ⟨v,jump,hv,_⟩ := replay τ ht d.val d.property
  exact ⟨v,jump,hv,ok τ ht d v hv jump⟩

end
end APulso
