import APulso.SliceCoast
import APulso.HalfLife

/-! A single kick from rest prepares a vertical product wave alongside
the horizontal shear. Its price and the ensuing action admit bounds
independent of the number of intervening rows. -/

namespace APulso.Slice
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability
open scoped InnerProductSpace
noncomputable section

variable {K N m : ℕ} {b c : ℝ}

def oblique (hk : 0 < K) (N : ℕ) (j : ℤ) : Wave.Mode where
  k := key K N j
  nz := by simp [key,hk.ne']
  v := WithLp.toLp 2 ![(0 : ℂ), 0, 1]
  real := by ext i; fin_cases i <;> simp [conjVec]
  div := by simp [key,freq,PiLp.inner_apply,Fin.sum_univ_three]

/-- The two oblique cosines sum to c cos(Kx) cos(mNy) in the vertical
component. The horizontal component is b cos(Ny). -/
def start (hk : 0 < K) (hn : 0 < N) (m : ℕ) (b c : ℝ) : State :=
  addKick (wind hn b) (addKick (Wave.cosine (oblique hk N m) (c/2))
    (Wave.cosine (oblique hk N (-m)) (c/2)))

theorem oblique_vertical (hk : 0 < K) (N : ℕ) (j : ℤ) (a : ℂ) :
    Vertical (Wave.harmonic (oblique hk N j) a).val := by
  constructor
  · intro k hk'
    apply Wave.rows_off
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> intro eq <;> subst k <;> exact hk' rfl
  · intro k
    simp only [Wave.harmonic,Wave.rows]
    split_ifs <;> simp [oblique]
  · intro k
    simp only [Wave.harmonic,Wave.rows]
    split_ifs <;> simp [oblique]

theorem start_gap (hk : 0 < K) (hn : 0 < N) (m : ℕ) (b c : ℝ) :
    Vertical ((start hk hn m b c).val - (wind hn b).val) := by
  rw [start,addKick,add_sub_cancel_left]
  exact (oblique_vertical _ _ _ _).add (oblique_vertical _ _ _ _)

theorem oblique_row (hk : 0 < K) (hn : 0 < N) (j i : ℤ) (a : ℂ) :
    (Wave.harmonic (oblique hk N i) a).val (key K N j) 2 =
      if j = i then a else 0 := by
  have eq : key K N j = (oblique hk N i).k ↔ j = i := by
    simp [key,oblique,hn.ne']
  have ne : key K N j ≠ -(oblique hk N i).k := by
    intro h
    have h' : (K:ℤ) = -K := congrArg Prod.fst h
    omega
  simp [Wave.harmonic,Wave.rows,eq,ne]
  split_ifs <;> simp [oblique]

theorem oblique_other (hk : 0 < K) (N : ℕ) (i : ℤ) (a : ℂ)
    (K' : ℕ) (other : K' ≠ K) (j : ℤ) :
    (Wave.harmonic (oblique hk N i) a).val (key K' 1 j) 2 = 0 := by
  have off : key K' 1 j ∉ ({(oblique hk N i).k,-(oblique hk N i).k} : Finset Lattice) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro h
      have e : (K':ℤ) = K := congrArg Prod.fst h
      omega
    · intro h
      have e : (K':ℤ) = -K := congrArg Prod.fst h
      omega
  simp [Wave.harmonic,Wave.rows_off _ _ off]

theorem start_other (hk : 0 < K) (hn : 0 < N) (m : ℕ) (b c : ℝ)
    (K' : ℕ) (other : K' ≠ K) (j : ℤ) :
    (start hk hn m b c).val (key K' 1 j) 2 = 0 := by
  simp only [start,addKick,Pi.add_apply,PiLp.add_apply,wind_flat,Wave.cosine,
    oblique_other hk N _ _ K' other,add_zero]

theorem start_row (hk : 0 < K) (hn : 0 < N) (hm : 0 < m) {u : ℝ → State}
    (init : u 0 = start hk hn m b c) (j : ℤ) :
    rows K N u j 0 = if j.natAbs = m then (c:ℂ)/4 else 0 := by
  simp only [rows,init,start,addKick,Pi.add_apply,PiLp.add_apply,wind_flat,zero_add,
    Wave.cosine,oblique_row hk hn,Complex.ofReal_div,Complex.ofReal_ofNat]
  split_ifs <;> first | omega | ring

theorem start_pair (hk : 0 < K) (hn : 0 < N) (hm : 0 < m) {u : ℝ → State}
    (init : u 0 = start hk hn m b c) (j : ℤ) :
    pair (rows K N u) j 0 = if j.natAbs = m then (c:ℂ)/2 else 0 := by
  rw [pair,start_row hk hn hm init,start_row hk hn hm init,Int.natAbs_neg]
  split_ifs <;> ring

private theorem oblique_size (hk : 0 < K) (N : ℕ) (j : ℤ) (a : ℝ) :
    minusOne (Wave.cosine (oblique hk N j) a).val ≤ |a| / K := by
  have norm : ‖(oblique hk N j).v‖ = 1 := Nine.xNorm
  have len : (K:ℝ) ≤ length (oblique hk N j).k := by
    simpa [oblique,key,vector,length] using PiLp.norm_apply_le (vector (key K N j)) 0
  rw [Wave.cosine_size,norm,mul_one,mul_comm,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by exact_mod_cast hk) len

/-- Uniform in m. The oblique rows have length at least K. -/
theorem start_size (hk : 0 < K) (hn : 0 < N) (m : ℕ) (b c : ℝ) :
    minusOne (start hk hn m b c).val ≤ |b|/N + |c|/K := by
  have windSize : minusOne (wind hn b).val = |b|/N := by
    rw [wind, Wave.cosine_size,horizontal_norm,horizontal_length,mul_one,mul_comm,div_eq_mul_inv]
  have row (j : ℤ) := (NegativeBound.state _).mono (oblique_size hk N j (c/2))
  refine ((NegativeBound.state (wind hn b)).add ((row m).add (row (-m)))).total.trans_eq ?_
  rw [windSize,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  ring

/-- An attained history of zero duration with exactly one intervention. -/
theorem start_history (hk : 0 < K) (hn : 0 < N) (m : ℕ) (b c : ℝ) :
    ∃ w : History Modes.still (start hk hn m b c),
      w.elapsed = 0 ∧ w.action = 0 ∧ w.cost ≤ 3 * (|b|/N + |c|/K) := by
  let a := start hk hn m b c
  suffices ∃ w : History Modes.still (addKick Modes.still a),
      w.elapsed = 0 ∧ w.action = 0 ∧ w.cost ≤ 3 * (|b|/N + |c|/K) by
    rw [Modes.add_still] at this
    exact this
  refine ⟨History.start.kick a,rfl,rfl,?_⟩
  apply History.cost_le_kickMass _ |>.trans
  rw [History.kickMass,History.kickMass,zero_add]
  exact mul_le_mul_of_nonneg_left (start_size hk hn m b c) (by norm_num)

private theorem start_floor (hk : 0 < K) (hn : 0 < N) (m : ℕ) (b c : ℝ) :
    1 - 3 * (|b|/N + |c|/K) ≤ observable (start hk hn m b c) := by
  refine le_trans ?_ (terminal_floor _)
  gcongr
  exact start_size hk hn m b c

theorem start_live (hk : 0 < K) (hn : 0 < N) (m : ℕ)
    (small : 3 * (|b|/N + |c|/K) < 1) : 0 < observable (start hk hn m b c) :=
  (sub_pos.mpr small).trans_le (start_floor hk hn m b c)

theorem start_action (hk : 0 < K) (hn : 0 < N) (m : ℕ)
    (small : 3 * (|b|/N + |c|/K) < 1) {t : ℝ} (ht : 0 ≤ t) :
    flowAction (start hk hn m b c) t ≤ -Real.log (1 - 3 * (|b|/N + |c|/K)) := by
  obtain ⟨w,_,zero,le⟩ := start_history hk hn m b c
  have cost : w.cost < observable Modes.still := by rw [Modes.still_G]; exact le.trans_lt small
  have bound := (w.switchOff cost).2 t ht
  rw [zero,zero_add,Modes.still_G] at bound
  exact bound.trans (neg_le_neg (Real.log_le_log (sub_pos.mpr small) (sub_le_sub_left le _)))

end
end APulso.Slice
