import APulso.AgreementInterior
import APulso.StillStart
import APulso.StripSilence
import APulso.SumState
import APulso.VerticalReplay
import APulso.Warning

/-! Polynomial preparations of the rotated rows. The planar shear gives
the unforced motion on every finite interval. Reflection and rotation
of its Fourier coefficients give bounded real solutions. -/

namespace APulso.Agreement
open Toromi Toromi.Lifetime Toromi.Sobolev Toromi.GlobalControl
open Toromi.SuccessorProcedure hiding step
open Toromi.PeriodicStability APulso.Slice Set Complex
open OddPair (rate step)
noncomputable section

variable {α H : ℝ} {u : ℝ → State} {z : ℤ → ℝ → ℂ}

def shear (α t : ℝ) := α * Real.exp (-t)

private theorem from_vertical (α : ℝ) (v : State) (hv : Vertical v.val) (hH : 0 ≤ H) :
    ∃ u : ℝ → State, u 0 = addKick (wind one_pos (2*α)) v ∧
      Arc u (fun _ => 0) 0 H ∧ Chain (rows 1 1 u) 1 1 (2*α) H := by
  let b := wind (N := 1) one_pos (2*α)
  let x := addKick b v
  have plane : Planar b.val := ⟨wind_plane _ _,wind_flat _ _⟩
  have good : 0 < observable b := by
    change 0 < observable (Nine.kick (2*α))
    rw [Nine.kick_G]
    exact Real.exp_pos _
  have gap : Vertical (x.val - b.val) := by
    simpa only [x,addKick,add_sub_cancel_left] using hv
  have pos := observable_pos_of_planar plane good gap
  have hu := Arc.of_coast ((exactWeight x).global_of_pos pos H hH)
  have init := PeriodicIVP.flow.initial x
  refine ⟨PeriodicIVP.flow.value x,init,hu,?_⟩
  have gap' : Vertical ((PeriodicIVP.flow.value x 0).val - b.val) := by rwa [init]
  simpa only [Nat.cast_one] using Slice.chain 1 (N := 1) one_pos hu (b := 2*α) gap'

private def realRows (z : ℤ → ℝ → ℂ) (j : ℕ) (t : ℝ) := (I^j * pair z j t).re / 2

private theorem factor_eq (α t : ℝ) :
    factor 1 1 (2*α) t = -I * (shear α t : ℂ) := by
  simp [factor,shear]
  ring

private theorem real_law (h : Chain z 1 1 (2*α) H) :
    Rows (realRows z) (shear α) 0 0 H := by
  constructor
  · intro t ht
    have v := reCLM.hasFDerivAt.comp_hasDerivWithinAt t (h.paired.law 0 t ht)
    simp only [Function.comp_def,reCLM_apply] at v
    unfold realRows
    simp only [Nat.cast_zero,pow_zero,one_mul,Nat.cast_one,pow_one]
    apply (v.div_const 2).congr_deriv
    have hr : pair z (-1) t = pair z 1 t := by simp [pair,add_comm]
    simp [factor_eq,hr]
    ring
  · intro j t ht
    have w := (h.paired.law (↑j+1) t ht).const_mul (I^(j+1))
    have v := reCLM.hasFDerivAt.comp_hasDerivWithinAt t w
    have mul : ∀ l m r : ℂ, I^(j+1) *
        (-(rate (j+1) : ℂ) * m + factor 1 1 (2*α) t * (l+r)) =
        -(rate (j+1) : ℂ) * (I^(j+1)*m) +
          (shear α t : ℂ) * (I^j*l - I^(j+2)*r) := by
      intro l m r
      rw [factor_eq, pow_add _ j 2, I_sq, pow_succ]
      linear_combination -(I^j * (shear α t : ℂ) * (l+r)) * I_sq
    simp only [Function.comp_def, reCLM_apply, Int.cast_add, Int.cast_natCast, Int.cast_one,
      one_pow, mul_one, add_sub_cancel_right, Complex.real_smul, ofReal_neg] at v
    unfold realRows
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, show (2:ℤ) = 1+1 by norm_num,
      ← add_assoc]
    apply (v.div_const 2).congr_deriv
    rw [show (1:ℝ)+((j:ℝ)+1)^2 = rate (j+1) by simp [rate], mul]
    simp
    ring

private theorem rows_bound (hu : Arc u (fun _ => 0) 0 H) :
    ∃ M : ℝ, ∀ j, ∀ t ∈ Icc 0 H, ‖rows 1 1 u j t‖ ≤ M := by
  obtain ⟨M,_,cap⟩ := hu.mass_bound
  refine ⟨M,fun j t ht => ?_⟩
  have sm := (summable_masses (u t).property.1.1
    (lower_order (u t).property.1.1 (by decide : 3 ≤ 5) (u t).property.2)).2.1
  exact (PiLp.norm_apply_le ((u t).val (key 1 1 j)) 2).trans
    ((sm.le_tsum _ (fun _ _ => norm_nonneg _)).trans (cap t ht))

/-- The two oblique harmonics coincide at the centre. Give each
half the coefficient there. -/
private def column (i : ℕ) (v : ℝ) : State :=
  let w : ℂ := if i = 0 then (v:ℂ)/2 else (-I)^i * v
  addKick (Wave.harmonic (oblique one_pos 1 i) w)
    (Wave.harmonic (oblique one_pos 1 (-i)) w)

private theorem column_vertical (i : ℕ) (v : ℝ) : Vertical (column i v).val :=
  (oblique_vertical _ _ _ _).add (oblique_vertical _ _ _ _)

private theorem column_row (i : ℕ) (v : ℝ) (j : ℤ) :
    (column i v).val (key 1 1 j) 2 = if j.natAbs = i then (-I)^i * v else 0 := by
  simp only [column,addKick,Pi.add_apply,PiLp.add_apply,oblique_row one_pos one_pos]
  by_cases zero : i = 0
  · subst i
    simp
    split <;> ring
  simp only [if_neg zero]
  split_ifs <;> first | omega | ring

/-- Supply every basis row at every finite horizon with arbitrary
initial shear. The bound on shear is needed later for interpolation. -/
theorem basisRows (J : ℕ) (α : ℝ) (hH : 0 ≤ H) : BasisRows J (shear α) 0 H := by
  intro i
  obtain ⟨u,hi,hu,h⟩ := from_vertical α (column i 1) (column_vertical _ _) hH
  refine ⟨realRows (rows 1 1 u),real_law h,?_,?_,?_⟩
  · intro j
    exact (continuous_re.comp_continuousOn
      (continuousOn_const.mul (h.paired.cont _))).div_const 2
  · obtain ⟨M,cap⟩ := rows_bound hu
    refine ⟨M,fun j t ht => ?_⟩
    rw [realRows,abs_div, abs_of_pos (by norm_num : (0:ℝ)<2), div_le_iff₀ (by norm_num)]
    apply (abs_re_le_norm _).trans
    rw [norm_mul,norm_pow,norm_I,one_pow,one_mul,pair,mul_two]
    exact (norm_add_le _ _).trans (add_le_add (cap _ _ ht) (cap _ _ ht))
  · intro j
    simp only [realRows,pair,rows,hi,addKick,Pi.add_apply,PiLp.add_apply,wind_flat,zero_add,
      column_row,Int.natAbs_neg,Int.natAbs_natCast]
    by_cases hit : j = i
    · subst j
      rw [if_pos rfl, mul_add, ofReal_one,mul_one,← mul_pow]
      simp
    simp [hit]

private theorem step_eq_shear : step = shear (1/4) := by
  funext x
  unfold step shear
  ring

theorem step_basis (J : ℕ) (hH : 0 ≤ H) : BasisRows J step 0 H := by
  rw [step_eq_shear]
  exact basisRows J _ hH

variable {a : ℕ → ℝ → ℝ}

/-- Undo the rotation on the signed transverse line. -/
def signedRows (a : ℕ → ℝ → ℝ) (j : ℤ) (t : ℝ) : ℂ :=
  (-I)^j.natAbs * a j.natAbs t

private theorem signed_law (ha : Rows a (shear α) 0 0 H)
    (c : ∀ j, ContinuousOn (a j) (Icc 0 H)) : Chain (signedRows a) 1 1 (2*α) H := by
  refine ⟨fun j => continuousOn_const.mul (continuous_ofReal.comp_continuousOn (c _)),?_⟩
  intro j t ht
  by_cases hj : j = 0
  · subst j
    have h := ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t (ha.head t ht)
    unfold signedRows
    simp only [Int.natAbs_zero,pow_zero,one_mul]
    apply h.congr_deriv
    simp [factor_eq]
    linear_combination -2 * (shear α t : ℂ) * (a 1 t : ℂ) * I_sq
  obtain ⟨k, hk⟩ : ∃ k : ℕ, j.natAbs = k+1 := ⟨j.natAbs-1,by omega⟩
  have left : signedRows a (j-1) t + signedRows a (j+1) t =
      (-I)^k * a k t + (-I)^(k+2) * a (k+2) t := by
    unfold signedRows
    rcases lt_or_gt_of_ne hj with h|h
    · rw [show (j-1).natAbs = k+2 by omega, show (j+1).natAbs = k by omega, add_comm]
    · rw [show (j-1).natAbs = k by omega, show (j+1).natAbs = k+2 by omega]
  have sq : (j:ℝ)^2 = ((k:ℝ)+1)^2 := by
    rcases lt_or_gt_of_ne hj with h|h
    · rw [show j = -((k:ℤ)+1) by omega]
      simp
      ring
    · rw [show j = (k:ℤ)+1 by omega]
      simp
  have h := ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t (ha.tail k t ht)
  rw [left]
  unfold signedRows
  simp only [hk]
  apply (h.const_mul ((-I)^(k+1))).congr_deriv
  rw [factor_eq,mul_one,sq,pow_add _ k 2, neg_sq, I_sq,pow_succ]
  simp [rate,Complex.real_smul]
  ring

/-- One horizontal cosine and a finite sum of vertical harmonics. -/
def polynomialStart (α : ℝ) (J : ℕ) (v : ℕ → ℝ) : State :=
  addKick (wind one_pos (2*α)) (sumState (fun i => column i (v i)) (Finset.range (J+1)))

/-- Every continuous bounded solution with finite initial data is the full signed
line of a single unforced motion over the stated shear. -/
theorem Rows.realize {J : ℕ} (ha : Rows a (shear α) 0 0 H) (hH : 0 ≤ H)
    (c : ∀ j, ContinuousOn (a j) (Icc 0 H))
    (bd : ∃ M : ℝ, ∀ j, ∀ t ∈ Icc 0 H, |a j t| ≤ M)
    (high : ∀ j, J < j → a j 0 = 0) :
    ∃ u : ℝ → State, u 0 = polynomialStart α J (fun j => a j 0) ∧
      Arc u (fun _ => 0) 0 H ∧
      (∀ t ∈ Icc 0 H, Vertical ((u t).val - (wind one_pos (2 * shear α t)).val)) ∧
      (∀ j, ∀ t ∈ Icc 0 H, rows 1 1 u j t = signedRows a j t) := by
  let v := sumState (fun i => column i (a i 0)) (Finset.range (J+1))
  have hv : Vertical v.val := sumState_vertical _ _ (fun i => column_vertical _ _)
  obtain ⟨u,hi,hu,h⟩ := from_vertical α v hv hH
  have gap : Vertical ((u 0).val - (wind one_pos (2*α)).val) := by
    rw [hi,addKick,add_sub_cancel_left]
    exact hv
  have init (j : ℤ) : rows 1 1 u j 0 = signedRows a j 0 := by
    simp only [rows,hi,addKick,Pi.add_apply,PiLp.add_apply,wind_flat,zero_add,v,
      sumState_apply,column_row,Finset.sum_ite_eq,Finset.mem_range,signedRows]
    split
    · rfl
    · simp [high _ (by omega : J < j.natAbs)]
  have hz := signed_law ha c
  have strip : Strip (fun j t => rows 1 1 u j t - signedRows a j t)
      (fun _ : Unit => 1) 1 α H := by
    refine ⟨fun j => (h.cont j).sub (hz.cont j),?_,?_⟩
    · obtain ⟨M,cap⟩ := rows_bound hu
      obtain ⟨N,b⟩ := bd
      refine ⟨M+N,fun j t ht => (norm_sub_le _ _).trans (add_le_add (cap j t ht) ?_)⟩
      simpa [signedRows] using b j.natAbs t ht
    intro j t ht
    apply ((h.law j t ht).sub (hz.law j t ht)).congr_deriv
    simp [factor_eq,shear,Complex.real_smul]
    ring
  refine ⟨u,hi,hu,?_,fun j t ht =>
    sub_eq_zero.mp (strip.silent (fun i => sub_eq_zero.mpr (init i)) j t ht)⟩
  intro t ht
  have vert := Slice.vertical one_pos hu gap t ht
  simpa [breeze,shear,mul_assoc] using vert

/-- On a single unforced arc the first N odd rates can vanish together
at any prescribed date before H. Their next rates, the first rate at the
edge and the exact price all belong to the same solution. -/
theorem coast_plateau (N : ℕ) (A : ℝ) {t : ℝ} (ht : t ∈ Ico 0 H) :
    ∃ (u : ℝ → State) (a : ℕ → ℝ → ℝ),
      u 0 = polynomialStart (1/4) (2*N+2) (fun j => a j 0) ∧
      Arc u (fun _ => 0) 0 H ∧
      (∀ x ∈ Icc 0 H, Vertical ((u x).val - (wind one_pos (2 * step x)).val)) ∧
      (∀ j, ∀ x ∈ Icc 0 H, rows 1 1 u j x = signedRows a j x) ∧
      Rows a step 0 0 H ∧ (∀ j, 2*N+2 < j → a j 0 = 0) ∧
      (∀ k ≤ N, a (2*k+1) t = 0) ∧ (∀ k ≤ N+1, evenValue a t k = plateau N A k) ∧
      (∀ k < N, oddRate a t k = 0 ∧ oddSecond a t k = 4 * ↑(2*k+1 : ℕ) * step t * A) ∧
      oddRate a t N = step t * A ∧
      step t * commonSize (evenValue a t) N = price N * firstSize (oddRate a t) N := by
  have hH := ht.1.trans ht.2.le
  have ds : HasDerivWithinAt step (-step t) (Ici t) t := by
    apply ((((hasDerivAt_id' t).neg.exp).div_const 4).hasDerivWithinAt).congr_deriv
    simp [step,neg_div]
  have hd : ∀ x ∈ Ico 0 t, |step x| ≤ 1/4 := by
    intro x hx
    unfold step
    rw [abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1)) (by norm_num)
  let target (i : Fin (2*N+2+1)) := if i.val % 2 = 0 then plateau N A (i.val/2) else 0
  obtain ⟨a,h,c,bd,high,lo⟩ := prescribe_low (by omega : 1 ≤ 2*N+2)
    (Ico_subset_Icc_self ht) hd (step_basis _ hH) target
  have odd (k) (hk : k ≤ N) : a (2*k+1) t = 0 := by
    simpa [target] using lo ⟨2*k+1,by omega⟩
  have tie (k) (hk : k ≤ N+1) : evenValue a t k = plateau N A k := by
    simpa [target,evenValue] using lo ⟨2*k,by omega⟩
  have hs : Rows a (shear (1/4)) 0 0 H := step_eq_shear ▸ h
  obtain ⟨u,hi,hu,vert,line⟩ := hs.realize hH c bd high
  rw [← step_eq_shear] at vert
  exact ⟨u,a,hi,hu,vert,line,h,high,odd,tie,h.plateau_rates ht ds
    (by unfold step; positivity) odd tie⟩

end
end APulso.Agreement
