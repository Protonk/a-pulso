import APulso.CentreTrace
import APulso.BalancedRecipient

/-! A finite vertical profile in the fixed cosine wind. Add opposite
coefficients at two transverse indices. Their sum is unchanged at
launch, and the central velocity is unchanged for the entire coast. -/

namespace APulso.Interference.Cosine
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open Toromi.Lifetime APulso.Brocot Set Filter Topology
noncomputable section

structure Profile where
  c : ℤ → ℂ
  width : ℕ
  off : ∀ j, width < j.natAbs → c j = 0

namespace Profile
variable (p : Profile)

def launch : Launch where
  A := {-1,1}
  C := Finset.Icc (-(p.width:ℤ)) p.width
  a m := if m = 1 ∨ m = -1 then 1 else 0
  c := p.c
  a0 := by norm_num
  real m := by
    simp only [neg_eq_iff_eq_neg,neg_neg]
    split_ifs <;> try omega
    all_goals simp
  shear m hm := by simp only [Finset.mem_insert,Finset.mem_singleton] at hm; split <;> tauto
  vertical j hj := by simp only [Finset.mem_Icc] at hj; exact p.off j (by omega)

abbrev state := p.launch.state
abbrev coast := PeriodicIVP.flow.value p.state
abbrev z := trace p.state

theorem global : 0 < observable p.state := p.launch.global

theorem live {t : ℝ} (ht : 0 ≤ t) : t ∈ (flowPrefix p.state).attained :=
  (exactWeight p.state).global_of_pos p.global t ht

theorem gap : InWind p.state 0 := by
  have eq : (stream 0).val = p.launch.base.state.val := by
    funext k
    rw [stream_at]
    change _ = p.launch.base.raw k
    obtain ⟨x,y,z⟩ := k
    simp [Launch.raw,Launch.base,launch,H]
    split_ifs <;> first | rfl | simp_all
  unfold InWind
  rw [eq]
  change Vertical (p.launch.raw - p.launch.base.raw)
  constructor
  · intro k hk; simp [Launch.raw,hk]
  · intro k; simp only [Pi.sub_apply,Launch.raw,Launch.base]; split_ifs <;> simp [Z]
  · intro k; simp only [Pi.sub_apply,Launch.raw,Launch.base]; split_ifs <;> simp [Z]

theorem wind {t : ℝ} (ht : 0 ≤ t) : InWind (p.coast t) t := p.gap.later (p.live ht)

theorem chain : Slice.Chain p.z 1 1 2 1 := p.gap.law (p.live zero_le_one)

theorem start (j : ℤ) : p.z j 0 = p.c j := by
  rw [z,trace_eq,PeriodicIVP.flow.initial,state,Launch.row]
  rfl

def edit (r : ℕ) (w : ℂ) : Profile where
  c j := p.c j + (if j = -(r:ℤ) then w else 0) - (if j = r then w else 0)
  width := max p.width r
  off j h := by
    rw [p.off j (by omega),if_neg (by omega),if_neg (by omega)]
    simp

theorem unchanged {r : ℕ} (w : ℂ) {j : ℤ} (short : j.natAbs < r) :
    (p.edit r w).c j = p.c j := by
  simp [edit,show j ≠ -(r:ℤ) by omega,show j ≠ (r:ℤ) by omega]

theorem edit_film (r : ℕ) (w : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    ((p.edit r w).coast t).val (V 0) = (p.coast t).val (V 0) := by
  apply same_centre (p.edit r w).gap p.gap _ ((p.edit r w).live ht) (p.live ht)
  intro j
  simp only [state,Launch.row]
  change (p.edit r w).c j + (p.edit r w).c (-j) = p.c j + p.c (-j)
  simp only [edit]
  split_ifs <;> first | omega | ring

theorem norm_at {p q : Profile} (eq : ∀ j, ‖p.c j‖ = ‖q.c j‖) (k : Lattice) :
    ‖p.state.val k‖ = ‖q.state.val k‖ := by
  have nz (x : ℂ) : ‖Z x‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Z_norm x)
  change ‖p.launch.raw k‖ = ‖q.launch.raw k‖
  simp only [Launch.raw,launch]
  split_ifs <;> simp [nz,eq]

theorem edit_norm {r : ℕ} (hr : p.width < r) {w v : ℂ} (same : ‖w‖ = ‖v‖)
    (k : Lattice) : ‖(p.edit r w).state.val k‖ = ‖(p.edit r v).state.val k‖ := by
  have eq (j : ℤ) : ‖(p.edit r w).c j‖ = ‖(p.edit r v).c j‖ := by
    by_cases h : p.width < j.natAbs
    · simp only [edit,p.off _ h]
      split_ifs <;> simp [same]
    rw [p.unchanged w (by omega),p.unchanged v (by omega)]
  exact norm_at eq k

/-- The initial work only involves the two neighbouring vertical rows. -/
theorem load (j : ℤ) : p.launch.load j = -Complex.I * (p.c (j-1) + p.c (j+1)) := by
  let S := p.launch.C
  let F := p.launch.term j
  have extend : ∑ i ∈ S, F i = ∑ i ∈ S ∪ {j-1,j+1}, F i := by
    apply Finset.sum_subset Finset.subset_union_left
    intro i _ hi
    simp [F,Launch.term,p.launch.vertical i hi]
  have trim : ∑ i ∈ ({j-1,j+1} : Finset ℤ), F i = ∑ i ∈ S ∪ {j-1,j+1}, F i := by
    apply Finset.sum_subset Finset.subset_union_right
    intro i _ hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    simp [F,Launch.term,launch,show j-i ≠ 1 by omega,show j-i ≠ -1 by omega]
  change ∑ i ∈ S, F i = _
  rw [extend,← trim,Finset.sum_pair (by omega)]
  simp [F,Launch.term,launch,mul_add]

theorem work (j : ℤ) :
    rowWork p.state (V j) = (star (p.c j) * (-Complex.I * (p.c (j-1) + p.c (j+1)))).re := by
  rw [state,Launch.work_V,p.load]
  rfl

end Profile
end
end APulso.Interference.Cosine
