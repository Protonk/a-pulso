import APulso.PhaseWords
import APulso.StillWake

/-! The first difference between the central row powers occurs at
any prescribed order. Both inputs generate global Toromi coasts. -/

namespace APulso.Phase
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.Lifetime
open APulso.Slice Set Filter Topology
noncomputable section

def row (m : ℕ) (s : ℂ) := rows 1 1 (PeriodicIVP.flow.value (datum m s))

private theorem law (m : ℕ) (s : ℂ) : Chain (row m s) 1 1 2 1 := by
  have live := (exactWeight _).global_of_pos (global m s) 1 zero_le_one
  simpa only [row,Nat.cast_one] using chain 1 (N := 1) one_pos (Arc.of_coast live)
    (b := 2) (by rw [PeriodicIVP.flow.initial]; exact gap _ _)

private theorem initial (m : ℕ) (s : ℂ) (j : ℤ) :
    row m s j 0 = (if j = 0 then 1/2 else 0) +
      (if j = m then s * Complex.I^m / 2 else 0) := by
  simp only [row,rows,PeriodicIVP.flow.initial,datum,addKick,Pi.add_apply,PiLp.add_apply,
    wind_flat,zero_add,oblique_row one_pos one_pos]

private def difference (m : ℕ) (j : ℤ) (t : ℝ) := row m 1 j t - row m (-1) j t
private def total (m : ℕ) (j : ℤ) (t : ℝ) := row m 1 j t + row m (-1) j t

private theorem difference_chain (m : ℕ) : Chain (difference m) 1 1 2 1 := by
  refine ⟨fun j => ((law m 1).cont j).sub ((law m (-1)).cont j),?_⟩
  intro j t ht
  apply (((law m 1).law j t ht).sub ((law m (-1)).law j t ht)).congr_deriv
  simp only [difference,smul_sub,mul_sub,mul_add]
  ring

private theorem total_chain (m : ℕ) : Chain (total m) 1 1 2 1 := by
  refine ⟨fun j => ((law m 1).cont j).add ((law m (-1)).cont j),?_⟩
  intro j t ht
  apply (((law m 1).law j t ht).add ((law m (-1)).law j t ht)).congr_deriv
  simp only [total,smul_add,mul_add]
  ring

variable {m : ℕ}

private theorem first (hm : 0 < m) :
    (∀ k < m, jet k (difference m 0) 0 = 0) ∧ jet m (difference m 0) 0 = 1 := by
  have quiet (j : ℤ) (hj : j.natAbs < m) : pair (difference m) j 0 = 0 := by
    simp [pair,difference,initial,show j ≠ (m:ℤ) by omega,show -j ≠ (m:ℤ) by omega]
  have speed : factor 1 1 2 0 = -Complex.I := by norm_num [factor]; ring
  refine ⟨((difference_chain m).quiet_iff one_pos (by simp [speed]) m).mpr quiet,?_⟩
  have amp : pair (difference m) m 0 = Complex.I^m := by
    simp [pair,difference,initial,hm.ne',show -(m:ℤ) ≠ (m:ℤ) by omega]
    ring
  rw [(difference_chain m).jet_formula one_pos hm quiet,amp,speed,← mul_pow]
  simp

/-- The real part is the power difference. Its two factors have a
common origin, one silent to order m−1, one already nonzero. -/
def cross (m : ℕ) (t : ℝ) := difference m 0 t * Complex.conjCLE (total m 0 t)

theorem power_gap (m : ℕ) (t : ℝ) :
    (cross m t).re = ‖row m 1 0 t‖^2 - ‖row m (-1) 0 t‖^2 := by
  simp [cross,difference,total,Complex.sq_norm,Complex.normSq_apply]
  ring

/-- Leibniz's rule with the two starting derivative orders exposed. -/
private def term (m : ℕ) : ℕ → ℕ → ℕ → ℝ → ℂ
  | 0, i, j => fun t => jet i (difference m 0) t * Complex.conjCLE (jet j (total m 0) t)
  | n+1, i, j => fun t => term m n (i+1) j t + term m n i (j+1) t

private theorem term_rate (m n i j : ℕ) (t : ℝ) (ht : t ∈ Ico 0 1) :
    HasDerivWithinAt (term m n i j) (term m (n+1) i j t) (Ici t) t := by
  induction n generalizing i j with
  | zero =>
    exact ((difference_chain m).jet_rate i 0 t ht).mul
      (Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt t ((total_chain m).jet_rate j 0 t ht))
  | succ n ih => exact (ih (i+1) j).add (ih i (j+1))

private theorem terms (m n : ℕ) :
    EqOn (jet n (cross m)) (term m n 0 0) (Ico 0 1) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro t ht
    have eq : jet n (cross m) =ᶠ[𝓝[≥] t] term m n 0 0 := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)]
        with x hx hh using ih ⟨ht.1.trans hx,hh⟩
    exact ((term_rate m n 0 0 t ht).congr_of_eventuallyEq_of_mem eq self_mem_Ici).derivWithin
      (uniqueDiffWithinAt_Ici _)

private theorem terms_zero (hm : 0 < m) (n i j : ℕ) (short : n+i < m) :
    term m n i j 0 = 0 := by
  induction n generalizing i j with
  | zero => simp [term,(first hm).1 i (by omega)]
  | succ n ih => simp only [term,ih (i+1) j (by omega),ih i (j+1) (by omega),add_zero]

theorem first_gap (hm : 0 < m) :
    (∀ k < m, jet k (cross m) 0 = 0) ∧ jet m (cross m) 0 = 1 := by
  have edge (n i : ℕ) (eq : n+i = m) : term m n i 0 0 = 1 := by
    induction n generalizing i with
    | zero =>
      simp only [show i = m by omega,term,(first hm).2]
      norm_num [jet,total,initial,map_ofNat,show (0:ℤ) ≠ m by omega]
    | succ n ih => simp only [term,terms_zero hm n i 1 (by omega),add_zero,ih (i+1) (by omega)]
  have eq (k) := terms m k (show (0:ℝ) ∈ Ico 0 1 from ⟨le_rfl,one_pos⟩)
  exact ⟨fun k h => (eq k).trans (terms_zero hm _ _ _ h),(eq m).trans (edge m 0 rfl)⟩

/-- No finite order of closed products at launch determines even the
power of the central vertical mode at all sufficiently small delays. -/
theorem separate (hm : 0 < m) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ‖row m (-1) 0 t‖^2 < ‖row m 1 0 t‖^2 := by
  have rate (n : ℕ) (t : ℝ) (ht : t ∈ Ico 0 1) :
      HasDerivWithinAt (jet n (cross m)) (jet (n+1) (cross m) t) (Ici t) t := by
    rw [terms m (n+1) ht]
    apply (term_rate m n 0 0 t ht).congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)]
      with x hx h using terms m n ⟨ht.1.trans hx,h⟩
  have cont (n : ℕ) : ContinuousOn (jet n (cross m)) (Ico 0 1) := by
    have c (k i j : ℕ) : ContinuousOn (term m k i j) (Ico 0 1) := by
      induction k generalizing i j with
      | zero =>
        exact ((difference_chain m).jet_cont i 0).mul
          (Complex.conjCLE.continuous.comp_continuousOn ((total_chain m).jet_cont j 0))
      | succ k ih => exact (ih (i+1) j).add (ih i (j+1))
    exact (c n 0 0).congr (terms m n)
  obtain ⟨quiet,hit⟩ := first_gap hm
  filter_upwards [jet_positive one_pos cont rate quiet (by rw [hit]; exact one_ne_zero)] with t h
  have b := h 0 (Nat.zero_le _)
  rwa [hit,div_one,jet,power_gap,sub_pos] at b

/-- Even a reader chosen after the observation time is known fails.
It may use every product through the specified order. -/
theorem no_reader (n : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ¬ ∃ read : Record n → ℝ, ∀ v : State, 0 < observable v →
      read (record n v) = ‖rows 1 1 (PeriodicIVP.flow.value v) 0 t‖^2 := by
  filter_upwards [separate (Nat.succ_pos n)] with t different
  rintro ⟨read,correct⟩
  have eq : record n (datum (n+1) 1) = record n (datum (n+1) (-1)) :=
    funext fun w => agree (Nat.succ_pos n) w.val w.property.1
      (w.property.2.trans (by omega))
  have p := correct _ (global (n+1) 1)
  rw [eq,correct _ (global (n+1) (-1))] at p
  exact different.ne p

end
end APulso.Phase
