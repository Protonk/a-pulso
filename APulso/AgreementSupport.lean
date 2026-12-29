import APulso.AgreementForced
import Toromi.H5Translation

/-! Compare a motion with its half-turn translate on the entire lattice.
Reversing a single common sign leaves the initial difference fixed.
Under one persistent prescription the two supports then have different
cardinalities at every positive date. -/

namespace APulso.Agreement
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.H5Translation
open Toromi.SuccessorProcedure hiding step
open Slice Set Complex
open OddPair (step)
noncomputable section

def halfDifference (u : State) : Coeffs := u.val - translateCoeffs 1 Real.pi u.val

private theorem phase (k : Lattice) : character 1 Real.pi k = (-1 : ℂ)^k.2.1 := by
  simp only [character,coordinate,vector]
  rw [← exp_pi_mul_I, ← exp_int_mul]
  congr 1
  simp
  ring

theorem halfDifference_apply (u : State) (k : Lattice) :
    halfDifference u k = if Odd k.2.1 then (2 : ℂ) • u.val k else 0 := by
  rw [halfDifference, Pi.sub_apply, translateCoeffs, phase]
  rcases Int.even_or_odd k.2.1 with e|o
  · rw [e.neg_one_zpow, if_neg (Int.not_odd_iff_even.mpr e),one_smul,sub_self]
  · rw [o.neg_one_zpow, if_pos o, neg_one_smul, sub_neg_eq_add, two_smul]

private theorem active (u : State) (k : Lattice) :
    k ∈ Function.support (halfDifference u) ↔ Odd k.2.1 ∧ u.val k ≠ 0 := by
  rw [Function.mem_support, halfDifference_apply]
  split <;> simp_all

private theorem column_off {i : ℕ} {k : Lattice} (ne : k.2.1.natAbs ≠ i) (x : ℝ) :
    (column i x).val k = 0 := by
  have off (a : ℤ) (h : a.natAbs = i) :
      k ∉ ({(oblique one_pos 1 a).k,-(oblique one_pos 1 a).k} : Finset Lattice) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    constructor <;> intro eq <;> subst k <;> simp [oblique,key,h] at ne
  simp only [column,addKick,Pi.add_apply,Wave.harmonic,
    Wave.rows_off _ _ (off i (by simp)),Wave.rows_off _ _ (off (-i) (by simp)),add_zero]

theorem force_invariant (t : ℝ) :
    translateCoeffs 1 Real.pi (sharedForce t).val = (sharedForce t).val := by
  funext k
  rw [translateCoeffs,phase]
  rcases Int.even_or_odd k.2.1 with e|o
  · rw [e.neg_one_zpow,one_smul]
  rw [Int.odd_iff] at o
  simp [sharedForce,rescale,addKick,column_off (k := k) (by omega : k.2.1.natAbs ≠ 0),
    column_off (k := k) (by omega : k.2.1.natAbs ≠ 2)]

theorem same_difference (m n : ℝ) :
    halfDifference (signedStart m) = halfDifference (signedStart n) := by
  funext k
  rw [halfDifference_apply,halfDifference_apply]
  split
  · rename_i o
    rw [Int.odd_iff] at o
    simp [signedStart,polynomialStart,addKick,sumState_val,Finset.sum_range_succ,
      column_off (k := k) (by omega : k.2.1.natAbs ≠ 0)]
  · rfl

/-- The entire initial magnitude profile survives the sign change. -/
theorem same_magnitudes (k : Lattice) :
    ‖(signedStart 1).val k‖ = ‖(signedStart (-1)).val k‖ := by
  by_cases h : k.2.1.natAbs = 0
  · have w (b : ℝ) : (wind one_pos b).val k = 0 := by
      apply Wave.rows_off
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor <;> intro eq <;> subst k <;> simp [horizontal] at h
    have neg : (signedStart (-1)).val k = -(signedStart 1).val k := by
      simp [signedStart,polynomialStart,addKick,sumState_val,Finset.sum_range_succ,
        column_off (k := k) (by omega : k.2.1.natAbs ≠ 1),w]
      simp [column,addKick,Wave.harmonic,Wave.rows,neg_div]
      split_ifs <;> simp
    rw [neg,norm_neg]
  simp [signedStart,polynomialStart,addKick,sumState_val,Finset.sum_range_succ,column_off h]

variable {H t : ℝ} {u : ℝ → State}

private theorem other_lines (hu : Arc u (fun s => (sharedForce s).val) 0 H)
    (hi : u 0 = signedStart 1) (K : ℕ) (hk : K ≠ 1) :
    ∀ j, ∀ t ∈ Icc 0 H, rows K 1 u j t = 0 := by
  let v := breeze (N := 1) one_pos (2 * (1/4))
  have vu : overShear (u 0) (1/4) := by
    rw [hi,signedStart,polynomialStart,overShear,addKick,add_sub_cancel_left]
    exact sumState_vertical _ _ (fun _ => column_vertical _ _)
  have vv : overShear (v 0) (1/4) := by
    rw [overShear,show v 0 = _ from breeze_zero one_pos _,sub_self]
    exact Vertical.zero
  have col (i : ℕ) (x : ℝ) (j : ℤ) : (column i x).val (key K 1 j) 2 = 0 := by
    simp [column,addKick,oblique_other one_pos 1 _ _ K hk]
  have sub := strip_sub (K := K) hu (coast one_pos (2*(1/4)) H) vu vv
    (fun s _ => force_vertical s) (fun _ _ => Vertical.zero)
    (by intro j s _; simp [sharedForce,rescale,addKick,col])
  have zero (j) : (rows K 1 u - rows K 1 v) j 0 = 0 := by
    simp [rows,hi,signedStart,polynomialStart,addKick,sumState_apply,v,breeze,wind_flat,col]
  intro j s hs
  simpa [rows,breeze,wind_flat] using sub.silent zero j s hs

/-- The two horizontal and four vertical keys retained by subtraction. -/
def sixKeys : Finset Lattice :=
  {(0,1,0), (0,-1,0), (1,1,0), (1,-1,0), (-1,1,0), (-1,-1,0)}

theorem six_card : sixKeys.card = 6 := by decide

private theorem six_iff (k : Lattice) :
    k ∈ sixKeys ↔ k.2.2 = 0 ∧ k.1.natAbs ≤ 1 ∧ k.2.1.natAbs = 1 := by
  obtain ⟨p,j,l⟩ := k
  simp [sixKeys]
  omega

private theorem positive_line (ht : 0 ≤ t) (x : State) (sh : overShear x (step t))
    (line : ∀ j, x.val (key 1 1 j) 2 = signedRows finiteRows j t)
    (off : ∀ K : ℕ, K ≠ 1 → ∀ j, x.val (key K 1 j) 2 = 0)
    (K : ℕ) (j : ℤ) (oj : Odd j) :
    x.val (key K 1 j) ≠ 0 ↔ K ≤ 1 ∧ j.natAbs = 1 := by
  have hx := sh.first (key K 1 j)
  have hy := sh.second (key K 1 j)
  simp only [Pi.sub_apply,PiLp.sub_apply,sub_eq_zero] at hx hy
  have eq : x.val (key K 1 j) = 0 ↔
      x.val (key K 1 j) 0 = 0 ∧ x.val (key K 1 j) 1 = 0 ∧ x.val (key K 1 j) 2 = 0 := by
    constructor
    · intro h; simp [h]
    · rintro ⟨a,b,c⟩
      ext i
      fin_cases i <;> assumption
  rw [ne_eq,eq,hx,hy]
  have ns : step t ≠ 0 := by unfold step; positivity
  by_cases base : K = 0
  · rw [off _ (by omega)]
    subst K
    simp [wind,Wave.cosine,Wave.harmonic,Wave.rows,horizontal,key,Int.natAbs_eq_iff]
    split_ifs <;> simp_all
  have out : (wind one_pos (2*step t)).val (key K 1 j) = 0 := by
    apply Wave.rows_off
    simp [horizontal,key,base]
  rw [out]
  by_cases one : K = 1
  · subst K
    rw [line,signedRows]
    have nz : j.natAbs ≠ 0 := by rw [Int.odd_iff] at oj; omega
    by_cases hit : j.natAbs = 1
    · have pos : 0 < finiteRows 1 t := by
        simp only [finiteRows]
        positivity
      simp [hit,pos.ne']
    obtain ⟨k,hk⟩ : ∃ k, j.natAbs = k+2 := ⟨j.natAbs-2,by omega⟩
    simp [hk,finiteRows]
  simp [off K one]
  omega

private theorem reflect (x : State) (k : Lattice) :
    x.val (-k) ≠ 0 ↔ x.val k ≠ 0 := by
  have h (p : Lattice) (hp : x.val p = 0) : x.val (-p) = 0 := by
    rw [x.property.1.2.1, hp]
    ext
    simp [conjVec]
  exact ⟨mt (h k),fun n e => n (by simpa using h (-k) e)⟩

private theorem exactly_six (hu : Arc u (fun s => (sharedForce s).val) 0 H)
    (hi : u 0 = signedStart 1) (ht : t ∈ Icc 0 H) (sh : overShear (u t) (step t))
    (line : ∀ j, rows 1 1 u j t = signedRows finiteRows j t) :
    Function.support (halfDifference (u t)) = ↑sixKeys := by
  have test := positive_line ht.1 (u t) sh line
    (fun K hk j => other_lines hu hi K hk j t ht)
  ext k
  rw [active, Finset.mem_coe, six_iff]
  by_cases plane : k.2.2 = 0
  · obtain ⟨p,j,l⟩ := k
    change l = 0 at plane
    subst l
    simp only [true_and]
    by_cases oj : Odd j
    · rw [and_iff_right oj]
      rcases le_or_gt 0 p with hp|hp
      · have eq : (p,j,0) = key p.natAbs 1 j := by simp [key,abs_of_nonneg hp]
        exact (congrArg (u t).val eq) ▸ test _ _ oj
      · have eq : (p,j,0) = -key p.natAbs 1 (-j) := by simp [key,abs_of_neg hp]
        have on : Odd (-j) := by rw [Int.odd_iff] at *; omega
        have h := test p.natAbs (-j) on
        rw [← reflect, ← eq,Int.natAbs_neg] at h
        exact h
    rw [Int.odd_iff] at oj
    simp [Int.odd_iff,oj]
    omega
  have hz := sh.plane k plane
  simp only [Pi.sub_apply,wind_plane _ _ _ plane,sub_zero] at hz
  simp [hz,plane]

private theorem infinitely_many (x : State)
    (high : ∀ j : ℤ, 2 ≤ j.natAbs → (I^j.natAbs * x.val (key 1 1 j) 2).re < 0) :
    (Function.support (halfDifference x)).Infinite := by
  let k (n : ℕ) := key 1 1 (2*n+3)
  have inj : Function.Injective k := by
    intro a b h
    simp [k,key] at h
    omega
  apply (infinite_range_of_injective inj).mono
  rintro _ ⟨n,rfl⟩
  rw [active]
  refine ⟨by simp [Int.odd_iff,k,key],fun hz => ?_⟩
  have h := high (2*n+3) (by omega)
  unfold k at hz
  simp [hz] at h

/-- A single common sign separates six keys from infinitely many,
at every positive date, with fixed input and fixed initial difference. -/
theorem six_and_infinite (hH : 0 ≤ H) :
    ∃ u v : ℝ → State,
      u 0 = signedStart 1 ∧ v 0 = signedStart (-1) ∧
      Arc u (fun s => (sharedForce s).val) 0 H ∧ Arc v (fun s => (sharedForce s).val) 0 H ∧
      halfDifference (u 0) = halfDifference (v 0) ∧
      (∀ t ∈ Icc 0 H, Function.support (halfDifference (u t)) = ↑sixKeys) ∧
      (∀ t ∈ Ioc 0 H, (Function.support (halfDifference (v t))).Infinite) := by
  obtain ⟨u,v,_,hi,hj,hu,hv,vert,line,_,high⟩ := forced_pair hH
  refine ⟨u,v,hi,hj,hu,hv,by rw [hi,hj,same_difference 1 (-1)],?_,?_⟩
  · exact fun t ht => exactly_six hu hi ht (vert t ht).1 (fun j => (line j t ht).1)
  · exact fun t ht => infinitely_many (v t) (fun j m => (high j m t ht).2)

end
end APulso.Agreement
