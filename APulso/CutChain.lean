import APulso.CutWindow

/-! A numerical comparison for finite cuts. Each layer sends one
unit to its successor, spread uniformly over all ordered pairs.
The rows here carry labels and lengths only. -/

namespace APulso.CutChain
open Finset
noncomputable section

def N (n : ℕ) : ℕ := 64^n

theorem N_pos (n : ℕ) : 0 < N n := by unfold N; positivity

abbrev Row := Σ n : ℕ, Fin (N n)

def root : Row := ⟨0, ⟨0, N_pos 0⟩⟩

def length (p : Row) : ℝ := 4^p.1

def edge (p q : Row) : ℝ :=
  if p.1 + 1 = q.1 then 1 / ((N p.1 : ℝ) * N q.1)
  else if q.1 + 1 = p.1 then -(1 / ((N q.1 : ℝ) * N p.1))
  else 0

def layer (n : ℕ) : Finset Row :=
  univ.image fun j : Fin (N n) => (⟨n,j⟩ : Row)

theorem mem_layer (p : Row) (n : ℕ) : p ∈ layer n ↔ p.1 = n := by
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    rfl
  · rcases p with ⟨i,j⟩
    change i = n → _
    rintro rfl
    exact mem_image_of_mem _ (mem_univ j)

theorem card_layer (n : ℕ) : (layer n).card = N n := by
  have inj : Function.Injective (fun j : Fin (N n) => (⟨n,j⟩ : Row)) := by
    intro i j h
    exact eq_of_heq (Sigma.mk.inj h).2
  rw [layer, card_image_of_injective _ inj, card_univ, Fintype.card_fin]

theorem reverse (p q : Row) : edge p q = -edge q p := by
  unfold edge
  split_ifs <;> first | omega | simp

/-- Send the source's share uniformly to any single layer. -/
private def share (p : Row) (n : ℕ) (q : Row) : ℝ :=
  if q.1 = n then 1 / ((N p.1 : ℝ) * N q.1) else 0

private theorem share_sum (p : Row) (n : ℕ) :
    HasSum (share p n) (1 / (N p.1 : ℝ)) := by
  have total : (∑ q ∈ layer n, share p n q) = 1 / (N p.1 : ℝ) := by
    have term (q) (hq : q ∈ layer n) : share p n q = 1 / ((N p.1 : ℝ) * N n) := by
      rw [share, (mem_layer q n).mp hq, if_pos rfl]
    rw [sum_congr rfl term, sum_const, card_layer, nsmul_eq_mul, ← div_div]
    exact mul_div_cancel₀ _ (by exact_mod_cast (N_pos n).ne')
  rw [← total]
  exact hasSum_sum_of_ne_finset_zero (fun q hq =>
    if_neg (fun eq => hq ((mem_layer q n).mpr eq)))

theorem root_iff (p : Row) : p = root ↔ p.1 = 0 := by
  rcases p with ⟨n,j⟩
  constructor
  · exact fun e => (Sigma.mk.inj e).1
  change n = 0 → _
  rintro rfl
  have one : j = ⟨0, N_pos 0⟩ := by
    apply Fin.ext
    change j.val = 0
    have a : j.val < 1 := by simpa [N] using j.isLt
    omega
  rw [one]
  rfl

/-- Except at the root, the negative entries towards the preceding
layer exactly cancel the positive entries towards the next. -/
theorem row (p : Row) : HasSum (edge p) (if p = root then 1 else 0) := by
  by_cases hp : p = root
  · subst p
    have s := share_sum root 1
    rw [show N root.1 = 1 by rfl, Nat.cast_one, div_one] at s
    rw [if_pos rfl]
    refine s.congr_fun fun q => ?_
    simp [share, root, edge, eq_comm]
  rw [if_neg hp]
  have pos := Nat.pos_of_ne_zero (mt (root_iff p).mpr hp)
  have s := (share_sum p (p.1 + 1)).sub (share_sum p (p.1 - 1))
  rw [sub_self] at s
  refine s.congr_fun fun q => ?_
  unfold share edge
  by_cases a : p.1 + 1 = q.1
  · rw [if_pos a, if_pos a.symm, if_neg (by omega), sub_zero]
  rw [if_neg a, if_neg (Ne.symm a), zero_sub]
  by_cases b : q.1 + 1 = p.1
  · rw [if_pos b, if_pos (by omega), mul_comm (N p.1 : ℝ)]
  rw [if_neg b, if_neg (by omega), neg_zero]

theorem internal (F : Finset Row) : ∑ q ∈ F, ∑ p ∈ F, edge p q = 0 := by
  have anti : (∑ q ∈ F, ∑ p ∈ F, edge p q) = -(∑ q ∈ F, ∑ p ∈ F, edge p q) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun q _ => reverse _ _
  linarith only [anti]

/-- No completeness of any layer is required of the source cut. -/
theorem cross (F : Finset Row) :
    HasSum (fun q => if q ∈ F then (0:ℝ) else ∑ p ∈ F, edge p q)
      (if root ∈ F then 1 else 0) := by
  let A (q : Row) := ∑ p ∈ F, edge p q
  have total : HasSum A (if root ∈ F then 1 else 0) := by
    simpa only [sum_ite_eq', A] using hasSum_sum (s := F) (fun p _ => row p)
  have inside : HasSum (fun q => if q ∈ F then A q else 0) (∑ q ∈ F, A q) := by
    simpa only [sum_ite_eq] using hasSum_sum (s := F) (fun q _ => hasSum_ite_eq q (A q))
  rw [show ∑ q ∈ F, A q = 0 from internal F] at inside
  have h := total.sub inside
  rw [sub_zero] at h
  exact h.congr_fun fun q => by by_cases hq : q ∈ F <;> simp [hq,A]

/-- A finite list containing every possible external destination.
At layer zero the extra copy of layer zero does no work. -/
def targets (F : Finset Row) : Finset Row :=
  (F.biUnion fun p => layer (p.1 + 1) ∪ layer (p.1 - 1)) \ F

theorem finite_cut (F : Finset Row) :
    (∑ q ∈ targets F, ∑ p ∈ F, edge p q) = if root ∈ F then 1 else 0 := by
  rw [← (cross F).tsum_eq]
  have zero (q : Row) (off : q ∉ targets F) :
      (if q ∈ F then (0:ℝ) else ∑ p ∈ F, edge p q) = 0 := by
    split
    · rfl
    rename_i hq
    refine sum_eq_zero fun p hp => ?_
    have miss : q ∉ layer (p.1 + 1) ∪ layer (p.1 - 1) :=
      fun m => off (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨p,hp,m⟩,hq⟩)
    simp only [mem_union, mem_layer] at miss
    rw [edge, if_neg (by omega), if_neg (by omega)]
  rw [tsum_eq_sum zero]
  exact sum_congr rfl fun q hq => (if_neg (mem_sdiff.mp hq).2).symm

theorem unit {F : Finset Row} (h : root ∈ F) :
    (∑ q ∈ targets F, ∑ p ∈ F, edge p q) = 1 := by
  rw [finite_cut, if_pos h]

/-- A full unit crosses every pair of adjacent layers. -/
theorem transfer (n : ℕ) :
    (∑ q ∈ layer (n+1), ∑ p ∈ layer n, edge p q) = 1 := by
  have each (q) (hq : q ∈ layer (n+1)) :
      (∑ p ∈ layer n, edge p q) = 1 / (N (n+1) : ℝ) := by
    have same (p) (hp : p ∈ layer n) :
        edge p q = 1 / ((N n : ℝ) * N (n+1)) := by
      rw [edge, (mem_layer p n).mp hp, (mem_layer q _).mp hq, if_pos rfl]
    rw [sum_congr rfl same, sum_const, card_layer, nsmul_eq_mul,
      mul_comm (N n : ℝ) (N (n+1) : ℝ), ← div_div]
    exact mul_div_cancel₀ _ (by exact_mod_cast (N_pos n).ne')
  rw [sum_congr rfl each, sum_const, card_layer, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by exact_mod_cast (N_pos (n+1)).ne')

/-- Each iterated sum exists, but exchanging the two indices
changes its sign. -/
theorem orders :
    (∑' p, ∑' q, edge p q) = 1 ∧ (∑' q, ∑' p, edge p q) = -1 := by
  have a : (∑' p, ∑' q, edge p q) = 1 := by
    simp_rw [(row _).tsum_eq]
    simp
  refine ⟨a,?_⟩
  have b (q : Row) : (∑' p, edge p q) = -(∑' p, edge q p) := by
    rw [← tsum_neg]
    exact tsum_congr fun p => reverse _ _
  simp_rw [b]
  rw [tsum_neg, a]

theorem not_summable : ¬Summable (Function.uncurry edge) := by
  intro h
  exact (by norm_num : (1:ℝ) ≠ -1) (orders.1.symm.trans (h.tsum_comm.symm.trans orders.2))

end
end APulso.CutChain
