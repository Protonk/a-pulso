import APulso.TradeMatch
import APulso.ShearRelay
import APulso.FiniteFieldCont

/-! One pair receives and grows, then gives and shrinks with more
energy than at the first observation. Its two neighbours never
reverse. The run reaches the end and fails the large list bound. -/

namespace APulso.Interference.TradeShear
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open APulso.CutFlow APulso.TerminalRows Finset
open Toromi.Lifetime
open scoped InnerProductSpace
noncomputable section

def wind (m : ℤ) : ℂ := if m = 1 then Complex.I else if m = -1 then -Complex.I else 0
def z (t : ℝ) := 1+2*t-t^2
def c (t : ℝ) (j : ℤ) : ℝ := if j = -1 then 4 else if j = 0 then z t else
  if j = 1 then 1+t^2 else 0
def launch (t : ℝ) : Launch where
  A := {-1,1}
  C := {-1,0,1}
  a := wind
  c j := c t j
  a0 := by norm_num [wind]
  real m := by
    simp only [wind,neg_eq_iff_eq_neg,neg_neg]
    split_ifs <;> try omega
    all_goals simp
  shear m hm := by simp [wind,show m ≠ 1 by simp at hm; tauto, show m ≠ -1 by simp at hm; tauto]
  vertical n hn := by
    simp only [mem_insert,mem_singleton,not_or] at hn
    simp [c,hn.1,hn.2.1,hn.2.2]

abbrev u (t : ℝ) := (launch t).state
def pair (j : ℤ) : Finset Lattice := {V j,-V j}

theorem central (t : ℝ) : LineWork.work (u t) (V 0) = 2*z t*(3-t^2) := by
  rw [work_eq,Launch.work_V]
  norm_num [Launch.load,launch,Launch.term,c,wind,pow_two]
  ring

theorem net (t d : ℝ) : signedCut (u t) (pair 0) d = d*(4*z t*(3-t^2)) := by
  have mirror : LineWork.work (u t) (-V 0) = LineWork.work (u t) (V 0) := by
    rw [work_eq,work_eq,Brocot.rowWork_neg]
  rw [signedCut,pair,sum_pair (by decide),mirror,central]
  ring

theorem table (t : ℝ) (p : Lattice) : edge (u t) p (V 0) =
    if p = V (-1) then 8*z t else if p = V 1 then -(2*(1+t^2)*z t) else 0 := by
  rw [edge_eq]
  by_cases hp : p ∈ (launch t).C.image V
  · simp only [launch,image_insert,image_singleton,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;>
      simp only [Brocot.orderedWork,u,Launch.term_at,Launch.row,Z_inner] <;>
      norm_num [V,launch,Launch.term,c,wind,pow_two] <;> ring
  have off := (launch t).incoming_outside 0 p hp
  simp only [launch,image_insert,image_singleton,mem_insert,mem_singleton,not_or] at hp
  simp [Brocot.orderedWork,u,off,hp.1,hp.2.2]

theorem exterior (t d : ℝ) (p : Lattice) : exteriorWork (u t) (pair 0) d p =
    if p ∈ pair (-1) then d*(8*z t) else if p ∈ pair 1 then -d*(2*(1+t^2)*z t) else 0 := by
  have mirror : edge (u t) p (-V 0) = edge (u t) (-p) (V 0) := by
    rw [edge_eq,edge_eq,← Brocot.orderedWork_neg (u t) (V 0) (-p),neg_neg]
  rw [exteriorWork,pair,sum_pair (by decide),mirror,table,table]
  simp only [pair,mem_insert,mem_singleton,neg_eq_iff_eq_neg]
  by_cases h : p = V (-1)
  · subst p; norm_num [V]
  by_cases e : p = -V (-1)
  · subst p; norm_num [V]
  by_cases f : p = V 1
  · subst p; norm_num [V]
  by_cases g : p = -V 1
  · subst p; norm_num [V]
  simp [h,e,f,g]

theorem zpos {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 2) : 0 < z t := by
  unfold z
  nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]

def paid (p : Lattice) (d : ℝ) (t : ℝ) :=
  lossShare (u t) (pair 0) d p + relayShare (u t) (pair 0) d p

theorem nonneg (p : Lattice) (d t : ℝ) : 0 ≤ paid p d t := by
  rw [paid,share_split]
  exact le_max_right ..

theorem disjoint (p : Lattice) :
    (∀ t ∈ Set.Icc (0:ℝ) 2, paid p 1 t = 0) ∨
    (∀ t ∈ Set.Icc (0:ℝ) 2, paid p (-1) t = 0) := by
  by_cases h : p ∈ pair (-1)
  · right
    intro t ht
    rw [paid,share_split,exterior,if_pos h,max_eq_right]
    linarith [zpos ht]
  left
  intro t ht
  rw [paid,share_split,exterior,if_neg h,max_eq_right]
  have := zpos ht
  split
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  · exact le_rfl

theorem integral_zero {a b : ℝ} (le : a ≤ b) (sub : Set.Icc a b ⊆ Set.Icc (0:ℝ) 2)
    {f : ℝ → ℝ} (off : ∀ t ∈ Set.Icc (0:ℝ) 2, f t = 0) : (∫ t in a..b, f t) = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => 0)]
  · simp
  rw [Set.uIcc_of_le le]
  exact fun t ht => off t (sub ht)

theorem zero_credit {a b c' d A B : ℝ} (ab : a ≤ b) (cd : c' ≤ d)
    (left : Set.Icc a b ⊆ Set.Icc (0:ℝ) 2)
    (right : Set.Icc c' d ⊆ Set.Icc (0:ℝ) 2)
    (an : 0 ≤ A) (bn : 0 ≤ B) (p : Lattice) :
    min ((∫ t in a..b, paid p 1 t)/A) ((∫ t in c'..d, paid p (-1) t)/B) = 0 := by
  rcases disjoint p with h|h
  · rw [integral_zero ab left h,zero_div,min_eq_left]
    exact div_nonneg (intervalIntegral.integral_nonneg cd (fun t _ => nonneg p _ t)) bn
  rw [integral_zero cd right h,zero_div,min_eq_right]
  exact div_nonneg (intervalIntegral.integral_nonneg ab (fun t _ => nonneg p _ t)) an

theorem zero_overlap (I : Trade u 0 2 (pair 0) 1) (J : Trade u 0 2 (pair 0) (-1)) :
    I.overlap J = 0 := by
  have each (p : Lattice) : I.credit J p = 0 := by
    have h := zero_credit I.span.le J.span.le (Set.Icc_subset_Icc I.start I.stop.le)
      (Set.Icc_subset_Icc J.start J.stop.le) I.pos.le J.pos.le p
    simp only [paid,share_split] at h
    exact h
  simp only [Trade.overlap,each,tsum_zero]

def dc (t : ℝ) (j : ℤ) := if j = 0 then 2-2*t else if j = 1 then 2*t else 0

def jet (t : ℝ) : Launch where
  A := {-1,1}
  C := {-1,0,1}
  a := fun _ => 0
  c j := dc t j
  a0 := rfl
  real m := by simp
  shear m hm := rfl
  vertical n hn := by
    simp only [mem_insert,mem_singleton,not_or] at hn
    simp [dc,hn.2.1,hn.2.2]

theorem cargo_deriv (j : ℤ) (t : ℝ) : HasDerivAt (fun s => c s j) (dc t j) t := by
  have h := hasDerivAt_id' t
  by_cases b : j = 0
  · subst j
    simp only [c,dc,if_true,show ¬(0:ℤ) = -1 by decide,if_false,z]
    apply (((h.const_mul 2).const_add 1).sub (h.fun_pow 2)).congr_deriv
    ring
  by_cases a : j = 1
  · subst j
    norm_num [c,dc]
    apply (h.fun_pow 2).congr_deriv
    ring
  simp only [c,dc,b,a,if_false]
  exact hasDerivAt_const _ _

theorem real_Z (a : ℝ) : Z a = a • Z 1 := by
  ext j
  fin_cases j <;> simp [Z,Matrix.cons_val_two,Complex.real_smul]

theorem path_deriv (k : Lattice) (t : ℝ) :
    HasDerivAt (fun s => (u s).val k) ((jet t).state.val k) t := by
  have key (j : ℤ) : HasDerivAt (fun s => Z (c s j)) (Z (dc t j)) t := by
    simp only [real_Z]
    exact (cargo_deriv j t).smul_const _
  change HasDerivAt (fun s => (launch s).raw k) ((jet t).raw k) t
  simp only [Launch.raw,launch,jet,X_zero,Complex.star_def,Complex.conj_ofReal]
  split_ifs <;> first | exact key _ | exact hasDerivAt_const _ _

theorem jet_cont (k : Lattice) : Continuous (fun t => (jet t).state.val k) := by
  change Continuous (fun t => (jet t).raw k)
  simp only [Launch.raw,jet,X_zero,Complex.star_def,Complex.conj_ofReal,real_Z,dc]
  split_ifs <;> fun_prop

theorem zero_force (t : ℝ) : vectorField 1 (u t).val (V 0) = (jet t).state.val (V 0) := by
  rw [Launch.speed_eq,Launch.row]
  congr 1
  norm_num [Launch.speed,Launch.load,launch,jet,Launch.term,c,wind,z,dc]
  ring

theorem actual : ∃ g : ℝ → State, Run u g 0 2 ∧ Arc u (fun t => (g t).val) 0 2 ∧
    ∀ t, (g t).val (V 0) = 0 := by
  let K := ({-1,1} : Finset ℤ).image H ∪ ({-1,0,1} : Finset ℤ).image V ∪
    ({-1,0,1} : Finset ℤ).image (fun j => -V j)
  have off (t k) (hk : k ∉ K) : (u t).val k = 0 := (launch t).support k hk
  have cont (k) : Continuous (fun t => (u t).val k) :=
    continuous_iff_continuousAt.mpr (fun t => (path_deriv k t).continuousAt)
  have cu := Slice.FiniteField.continuous5 u K off cont
  have cj := Slice.FiniteField.continuous5 (fun t => (jet t).state) K
    (fun t k hk => (jet t).support k hk) jet_cont
  obtain ⟨f,eq,cf⟩ := Slice.FiniteField.continuous_family u K off cont
  let g (t : ℝ) := stateDifference (jet t).state (f t)
  have cg : Continuous (fun t => hilbert5 (g t)) := by
    refine (cj.sub cf).congr (fun t => ?_)
    apply lp.ext
    funext k
    exact (smul_sub (length k ^ 5) ((jet t).state.val k) ((f t).val k)).symm
  have arc : Arc u (fun t => (g t).val) 0 2 := by
    refine ⟨Primitive.continuous3 cu.continuousOn,?_⟩
    intro t _ k
    apply (path_deriv k t).hasDerivWithinAt.congr_deriv
    simp [g,stateDifference,eq]
  refine ⟨g,⟨by norm_num,cg.continuousOn,fun t ht => arc.restrict le_rfl ht.2.le⟩,arc,?_⟩
  intro t
  simp [g,stateDifference,eq,zero_force]

section
variable {g : ℝ → State} {x y : ℝ}

theorem middle_energy (t : ℝ) : ‖(u t).val (V 0)‖^2 = z t ^ 2 := by
  rw [Launch.row,Z_norm]
  simp [launch,c,Complex.norm_real,sq_abs]

theorem middle_rate (free : ∀ t, (g t).val (V 0) = 0) (t : ℝ) :
    rowRate u g t (V 0) = 4*z t*(1-t) := by
  rw [rowRate_eq,V_sq,central,middle_energy,free,inner_zero_right]
  unfold z
  norm_num
  ring

theorem gates (run : Run u g 0 2) (free : ∀ t, (g t).val (V 0) = 0)
    (hx : x ∈ Set.Ioo (0:ℝ) 2) :
    0 < gain u 0 x (V 0) ∧ 0 < ‖(u x).val (V 0)‖^2 - ‖(u 0).val (V 0)‖^2 := by
  apply row_gain_of_error run ⟨le_rfl,by norm_num⟩ le_rfl hx.1.le hx.2
  have h : 1 < z x := by
    unfold z
    nlinarith [mul_pos hx.1 (sub_pos.mpr hx.2)]
  rw [middle_energy,middle_energy]
  simp only [rowError,free,inner_zero_right,mul_zero,abs_zero,intervalIntegral.integral_zero]
  norm_num [show z 0 = 1 by norm_num [z]]
  exact h.trans_le (le_abs_self _)

theorem observations (run : Run u g 0 2) (free : ∀ t, (g t).val (V 0) = 0)
    (hx : x ∈ Set.Icc (1/32:ℝ) (1/16)) (hy : y ∈ Set.Icc (7/4:ℝ) (15/8)) :
    0 < signedCut (u x) (pair 0) 1 ∧ 0 < signedCut (u y) (pair 0) (-1) ∧
    ∀ p ∈ pair 0, 0 < receiving u g 0 x p ∧ 0 < matched u g 0 y p ∧
      ‖(u x).val p‖^2 < ‖(u y).val p‖^2 := by
  have ix : x ∈ Set.Ioo (0:ℝ) 2 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have iy : y ∈ Set.Ioo (0:ℝ) 2 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have px := zpos (Set.Ioo_subset_Icc_self ix)
  have py := zpos (Set.Ioo_subset_Icc_self iy)
  have sx : 0 < 3 - x^2 := by nlinarith [hx.1,hx.2]
  have sy : 3 - y^2 < 0 := by nlinarith [hy.1]
  have ni := mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) px) sx
  have no := mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0:ℝ) < 4) py) sy
  have receipt : 0 < receiving u g 0 x (V 0) := by
    obtain ⟨a,b⟩ := gates run free ix
    rw [receiving_pos,central,middle_rate free]
    exact ⟨a,sub_pos.mp b,by positivity,mul_pos (by positivity) (by linarith [hx.2])⟩
  have give : 0 < matched u g 0 y (V 0) := by
    obtain ⟨a,b⟩ := gates run free iy
    rw [matched_pos,central,middle_rate free]
    exact ⟨a,sub_pos.mp b,mul_neg_of_pos_of_neg (by positivity) sy,
      mul_neg_of_pos_of_neg (by positivity) (by linarith [hy.1])⟩
  have hi : z x < z y := by
    unfold z
    nlinarith [mul_pos (show 0 < y-x by linarith [hy.1,hx.2])
      (show 0 < 2-x-y by linarith [hy.2,hx.2])]
  rw [net,net,one_mul,neg_one_mul]
  refine ⟨ni,neg_pos.mpr no,?_⟩
  have more : ‖(u x).val (V 0)‖^2 < ‖(u y).val (V 0)‖^2 := by
    rw [middle_energy,middle_energy]
    exact pow_lt_pow_left₀ hi px.le (by decide)
  intro p hp
  rcases mem_insert.mp hp with h|h
  · rw [h]; exact ⟨receipt,give,more⟩
  rw [mem_singleton.mp h,receiving_neg,matched_neg,Brocot.mirror_norm (u x).property.1,
    Brocot.mirror_norm (u y).property.1]
  exact ⟨receipt,give,more⟩

end

theorem fails_share {d l n t : ℝ} {k : ℕ} (small : l ≤ 1) (big : 4 ≤ k) :
    ¬ ShareBound (u t) (pair 0) d l k n := by
  intro bound
  let W := pair (-1) ∪ pair 1
  have off (p : Lattice) (hp : p ∉ W) : exteriorWork (u t) (pair 0) d p = 0 := by
    have skip := not_or.mp (mt mem_union.mpr hp)
    rw [exterior,if_neg skip.1,if_neg skip.2]
  have netle : signedCut (u t) (pair 0) d ≤ ∑ p ∈ W, |exteriorWork (u t) (pair 0) d p| := by
    rw [← (exterior_sum (u t) (pair 0) d).tsum_eq,tsum_eq_sum off]
    exact sum_le_sum fun p _ => le_abs_self _
  have low := bound.exterior bound.capacity ((show W.card ≤ 4 by decide).trans big)
  have kp := bound.capacity
  rw [div_self (by positivity : (k:ℝ) ≠ 0),Real.sqrt_one,mul_one] at low
  exact (bound.net.trans netle).not_gt (low.trans_le (mul_le_of_le_one_left bound.pos.le small))

end
end APulso.Interference.TradeShear
