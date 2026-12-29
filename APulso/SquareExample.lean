import APulso.SquareRate
import APulso.ShearInput

/-! A passive scalar transported by a decaying shear gives global unforced
coasts. At release the four normalized contributions agree. Even fixing every
participating coefficient permits an arbitrary right derivative of the log
ratio. See `every_rate` and `opposite_norm` for the fixed square and `table`
for the smaller family without the extra Fourier pair. -/

namespace APulso.SquareExample
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Brocot Interference FourierProducts SquareRate RelayPositive SupplyBound
open scoped InnerProductSpace
noncomputable section

def K (n : ℤ) : Lattice := (5,n,0)

def shear (a : ℝ) (m : ℤ) : ℝ :=
  if m = 1 ∨ m = 2 then a else if m = -1 ∨ m = -2 then -a else 0

/-- The alternating sum of source decay rates is `26 + 26 - 25 - 29 = -2`. -/
theorem mark_value : mark (H 1) (H 2) (K 0) (K 1) = -2 := by
  norm_num [mark, CyclicSheets.dot, H, K]

namespace Extended

def vertical (b η : ℝ) (n : ℤ) : ℝ :=
  if -2 ≤ n ∧ n ≤ 1 then b else if n = -3 then η else 0

private def raw (a b η : ℝ) (p : Lattice) : CVec :=
  if p.2.2 ≠ 0 then 0 else
  if p.1 = 0 then X (Complex.I * shear a p.2.1) else
  if p.1 = 5 then Z (vertical b η p.2.1) else
  if p.1 = -5 then Z (vertical b η (-p.2.1)) else 0

private theorem reflection (a : ℝ) (m : ℤ) : shear a (-m) = -shear a m := by
  unfold shear
  split_ifs <;> first | omega | simp

/-- The initial velocity is `(U(y), 0, w(x,y))`, where
`U = -2a(sin y + sin 2y)` and
`w = 2b ∑_{n=-2}¹ cos(5x+ny) + 2η cos(5x-3y)`.
The last summand changes only the keys `±K(-3)`. -/
def launch (a b η : ℝ) : State := by
  refine ⟨raw a b η, ⟨?_,?_,?_⟩,?_⟩
  · norm_num [raw,shear]
  · rintro ⟨x,n,z⟩
    ext i
    simp only [raw,Prod.fst_neg,Prod.snd_neg,neg_eq_iff_eq_neg,neg_neg,reflection]
    split_ifs <;> try omega
    all_goals fin_cases i <;> simp [X,Z,conjVec,Matrix.cons_val_two]
  · rintro ⟨x,n,z⟩
    simp only [raw]
    split_ifs <;> simp_all [X,Z,PiLp.inner_apply,freq,Fin.sum_univ_three,Matrix.cons_val_two]
  · apply summable_of_ne_finset_zero (s := Finset.Icc ((-5,-3,0) : Lattice) (5,3,0))
    rintro ⟨x,n,z⟩ off
    simp only [Finset.mem_Icc, Prod.le_def] at off
    suffices raw a b η (x,n,z) = 0 by simp [profile,this]
    simp only [raw,shear,vertical]
    split_ifs <;> first | omega | simp

/-- The shear solves `U_t = U_yy` and the vertical component solves
`w_t + U w_x = Δw`. Use global existence for vertical additions to a
planar coast. This conclusion concerns the lifetime of the solution. -/
theorem global (a b η : ℝ) : 0 < observable (launch a b η) := by
  have planar : Planar (launch a 0 0).val := by
    change Planar (raw a 0 0)
    exact ⟨fun k hk => by simp [raw,hk], fun k => by
      simp only [raw,vertical]; split_ifs <;> simp [X,Matrix.cons_val_two]⟩
  have gap : Vertical ((launch a b η).val - (launch a 0 0).val) := by
    change Vertical (raw a b η - raw a 0 0)
    constructor
    · intro k hk; simp [raw,hk]
    · intro k; simp only [Pi.sub_apply,raw]; split_ifs <;> simp [Z]
    · intro k; simp only [Pi.sub_apply,raw]; split_ifs <;> simp [Z]
  exact observable_pos_of_planar planar ((observable_pos_iff_global _).mpr planar.global) gap

variable (a b η : ℝ)

theorem horizontal (m : ℤ) : (launch a b η).val (H m) = X (Complex.I * shear a m) := by
  change raw a b η (H m) = _
  simp [raw,H]

theorem row (n : ℤ) : (launch a b η).val (K n) = Z (vertical b η n) := by
  change raw a b η (K n) = _
  simp [raw,K]

/- In this interaction `a` and `b` stand for individual signed coefficients.
Only a shear can transport. Its shift is ±1 or ±2, so at release
`v'_n = -(25+n²)v_n + 5a(v_{n-1} + v_{n-2} - v_{n+1} - v_{n+2})`.
The 5 is the first coordinate of the transported key. -/
private theorem transport (n j : ℤ) :
    interaction (K n) (K j) (X (Complex.I * a)) (Z b) = Z (5*a*b : ℝ) := by
  change (-Complex.I * inner ℂ (freq (K j)) (X (Complex.I * a))) •
    projection (K n) (Z b) = _
  ext i
  fin_cases i <;> simp [projection,K,X,Z,freq,PiLp.inner_apply,Fin.sum_univ_three,
    Matrix.cons_val_two,smul_eq_mul]
  ring_nf
  norm_num [Complex.I_sq, map_ofNat]
  ring

private theorem reverse (n m : ℤ) :
    interaction (K n) (H m) (Z b) (X (Complex.I * a)) = 0 := by
  change (-Complex.I * inner ℂ (freq (H m)) (Z b)) • projection (K n) _ = _
  simp [H,Z,freq,PiLp.inner_apply,Fin.sum_univ_three,Matrix.cons_val_two]

private theorem silent (k q : Lattice) (flat : k.2.2 = 0)
    (off : (k-q).1 ≠ 0 ∨ q.1 = 0 ∨ shear a (k-q).2.1 = 0) :
    incoming (launch a b η) k q = 0 := by
  have h : inner ℂ (freq q) (raw a b η (k-q)) = 0 := by
    by_cases hz : q.2.2 = 0
    · by_cases hw : (k-q).1 = 0
      · rw [raw, if_neg (by simp [flat,hz]), if_pos hw]
        rcases off.resolve_left (not_not.mpr hw) with hx | hx
        · simp [hx,X,freq,PiLp.inner_apply,Fin.sum_univ_three,Matrix.cons_val_two]
        rw [hx]
        simp
      rw [raw, if_neg (by simp [flat,hz]), if_neg hw]
      split_ifs <;> simp [Z,hz,freq,PiLp.inner_apply,Fin.sum_univ_three,Matrix.cons_val_two]
    simp [raw,flat,hz]
  change projection k (advectTerm (raw a b η) (raw a b η) k (k-q)) = _
  simp [advectTerm,h,projection]

private theorem drive_shear (m : ℤ) : drive (launch a b η) 0 (H m) = 0 := by
  rw [drive, Pi.add_apply, Pi.zero_apply, add_zero, ← (incoming_sum _ _).tsum_eq]
  have quiet (q : Lattice) : incoming (launch a b η) (H m) q = 0 := by
    refine silent a b η _ _ rfl ?_
    by_cases hx : q.1 = 0
    · exact .inr (.inl hx)
    exact .inl (by simp [H,hx])
  simp [quiet]

private theorem diff (n j : ℤ) : K n - K j = H (n-j) := by simp [K,H]
private theorem other (n m : ℤ) : K n - H m = K (n-m) := by simp [K,H]

private theorem incoming_at (n j : ℤ) :
    incoming (launch a b η) (K n) (K j) = Z (5 * shear a (n-j) * vertical b η j : ℝ) := by
  rw [incoming_eq, diff, horizontal, row, transport]

private theorem outside (n : ℤ) (q : Lattice)
    (off : q ∉ ({K (n-1), K (n-2), K (n+1), K (n+2)} : Finset Lattice)) :
    incoming (launch a b η) (K n) q = 0 := by
  by_cases hz : q.2.2 = 0
  · refine silent a b η _ _ rfl ?_
    rcases q with ⟨x,y,z⟩
    change z = 0 at hz
    simp [K] at off
    simp only [K, Prod.fst_sub, Prod.snd_sub]
    by_cases h : 5-x = 0
    · right; right
      rw [shear, if_neg (by omega), if_neg (by omega)]
    exact .inl h
  rw [incoming_eq]
  have eq : (launch a b η).val q = 0 := by
    change raw a b η q = _
    simp [raw,hz]
  simp [eq]

/-- The transport part of the vertical derivative at release, excluding viscosity. -/
def supply (n : ℤ) : ℝ :=
  5*a*(vertical b η (n-1) + vertical b η (n-2) - vertical b η (n+1) - vertical b η (n+2))

theorem drive_row (n : ℤ) : drive (launch a b η) 0 (K n) = Z (supply a b η n) := by
  rw [drive, Pi.add_apply, Pi.zero_apply, add_zero, ← (incoming_sum _ _).tsum_eq,
    tsum_eq_sum (outside a b η n)]
  have inj : Function.Injective K := by intro i j eq; simpa [K] using eq
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp only [incoming_at]
    ext i
    fin_cases i <;> norm_num [Z,supply,shear,Matrix.cons_val_two]
    ring
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, inj.eq_iff]; omega

/-- Include viscous decay to read the full right derivative of each
vertical row of the actual coast at release. -/
theorem row_rate (n : ℤ) :
    HasDerivWithinAt (fun t => (PeriodicIVP.flow.value (launch a b η) t).val (K n))
      (Z (supply a b η n - (25 + (n : ℝ)^2) * vertical b η n : ℝ)) (Set.Ici 0) 0 := by
  have arc := Arc.of_coast ((exactWeight _).global_of_pos (global a b η) 1 zero_le_one)
  apply (arc.equation 0 ⟨le_rfl, one_pos⟩ (K n)).congr_deriv
  have decay : length (K n)^2 = 25 + (n : ℝ)^2 := by
    norm_num [length, EuclideanSpace.real_norm_sq_eq, vector, K, Fin.sum_univ_three,
      Matrix.cons_val_two]
  have eq : vectorField 1 (launch a b η).val (K n) + (0 : Coeffs) (K n) =
      drive (launch a b η) 0 (K n) - length (K n)^2 • (launch a b η).val (K n) := by
    simp only [drive, vectorField, PeriodicStability.laplacian, Pi.add_apply, one_smul]
    module
  rw [PeriodicIVP.flow.initial, eq, drive_row, row, decay]
  ext i
  fin_cases i <;> simp [Z, Matrix.cons_val_two, ← Complex.coe_smul, smul_eq_mul]

/-- The reverse order contributes zero. Both the receiving vertical
coefficient and the transported one occur in the surviving term. -/
theorem contribution (m n : ℤ) :
    c (launch a b η) (K n,H m) =
      length (K n) * (5 * shear a m * vertical b η n * vertical b η (n-m)) := by
  simp only [c, incoming_eq, other, diff, sub_sub_cancel, horizontal, row,
    transport, reverse, along, inner_zero_right, Z_inner]
  apply congrArg (length (K n) * ·)
  simp
  ring

private theorem replacement (m n : ℤ) :
    adjustment (launch a b η) 0 (K n) (H m) = length (K n) * (5 * shear a m *
      (supply a b η n * vertical b η (n-m) + vertical b η n * supply a b η (n-m))) := by
  simp only [adjustment, orderedDrive, incoming_eq, correction, other, diff,
    sub_sub_cancel, horizontal, row, drive_shear, drive_row, transport, reverse,
    map_zero, zero_apply, add_zero, along,
    inner_zero_right, Z_inner]
  apply congrArg (length (K n) * ·)
  simp
  ring

variable {a b η : ℝ} {m n : ℤ}

private theorem occupied (hm : m = 1 ∨ m = 2) (hn : n = 0 ∨ n = 1) :
    shear a m = a ∧ vertical b η n = b ∧ vertical b η (n-m) = b :=
  ⟨if_pos hm, if_pos (by omega), if_pos (by omega)⟩

theorem opening (a b η : ℝ) (hm : m = 1 ∨ m = 2) (hn : n = 0 ∨ n = 1) :
    c (launch a b η) (K n,H m) = length (K n) * (5*a*b^2) := by
  obtain ⟨h,r,q⟩ := occupied (a := a) (b := b) (η := η) hm hn
  rw [contribution, h, r, q]
  ring

private theorem positive (ha : 0 < a) (hb : b ≠ 0) (hm : m = 1 ∨ m = 2)
    (hn : n = 0 ∨ n = 1) : 0 < c (launch a b η) (K n,H m) := by
  have hk := zero_lt_one.trans_le (frequency_gap (show K n ≠ 0 by simp [K]))
  rw [opening a b η hm hn]
  positivity

private theorem relative (ha : 0 < a) (hb : b ≠ 0) (hm : m = 1 ∨ m = 2)
    (hn : n = 0 ∨ n = 1) :
    adjustment (launch a b η) 0 (K n) (H m) / c (launch a b η) (K n,H m) =
      supply a b η n / b + supply a b η (n-m) / b := by
  obtain ⟨h,r,q⟩ := occupied (a := a) (b := b) (η := η) hm hn
  have hk := zero_lt_one.trans_le (frequency_gap (show K n ≠ 0 by simp [K]))
  rw [replacement, opening a b η hm hn, h, r, q]
  field_simp

/-- Alternation cancels both receivers. The sources `K(n-m)` leave the
combination `(2s_{-1} - s_0 - s_{-2})/b` of the supplies. In order
`-2,-1,0,1` the supplies are `5a` times `η-2b, η-b, b, 2b`. -/
theorem balance_eq (η : ℝ) (ha : 0 < a) (hb : b ≠ 0) :
    balance (launch a b η) 0 (H 1) (H 2) (K 0) (K 1) = -5*a + 5*a*η/b := by
  rw [balance, relative (η := η) ha hb (.inl rfl) (.inl rfl),
    relative (η := η) ha hb (.inr rfl) (.inr rfl), relative (η := η) ha hb (.inl rfl) (.inr rfl),
    relative (η := η) ha hb (.inr rfl) (.inl rfl)]
  norm_num [supply,vertical]
  field_simp
  ring

/-- In the ratio the pairs `(K 0,H 1)` and `(K 1,H 2)` are in the numerator.
After cancelling the shear and receiver terms, the source factors give
`v_{-1}²/(v_0 v_{-2})`. Viscosity contributes `-mark = +2`.
This is the right derivative of one log ratio at release. -/
theorem rate (η : ℝ) (ha : 0 < a) (hb : b ≠ 0) :
    HasDerivWithinAt (fun t => Real.log (ratio (PeriodicIVP.flow.value (launch a b η) t)
      (H 1) (H 2) (K 0) (K 1))) (2-5*a+5*a*η/b) (Set.Ici 0) 0 := by
  have arc := Arc.of_coast ((exactWeight _).global_of_pos (global a b η) 1 zero_le_one)
  have pos (m n : ℤ) (hm : m = 1 ∨ m = 2) (hn : n = 0 ∨ n = 1) :
      0 < c (PeriodicIVP.flow.value (launch a b η) 0) (K n,H m) := by
    rw [PeriodicIVP.flow.initial]
    exact positive ha hb hm hn
  apply (log_ratio_rate arc ⟨le_rfl, one_pos⟩
    (pos 1 0 (.inl rfl) (.inl rfl)) (pos 2 1 (.inr rfl) (.inr rfl))
    (pos 1 1 (.inl rfl) (.inr rfl)) (pos 2 0 (.inr rfl) (.inl rfl))).congr_deriv
  rw [PeriodicIVP.flow.initial, mark_value, balance_eq η ha hb]
  push_cast
  ring

end Extended

/-- Prescribe a rate by changing one conjugate pair outside the square. -/
def preparation (d : ℝ) : State := Extended.launch (2/5) 1 (d/2)

/-- The only keys allowed to vary between the preparations are `±K(-3)`. -/
theorem same_elsewhere (d d' : ℝ) (j : Lattice) (hp : j ≠ K (-3)) (hn : j ≠ -K (-3)) :
    (preparation d).val j = (preparation d').val j := by
  change Extended.raw (2/5) 1 (d/2) j = Extended.raw (2/5) 1 (d'/2) j
  rcases j with ⟨x,y,z⟩
  simp [K] at hp hn
  simp only [Extended.raw, Extended.vertical]
  split_ifs <;> first | rfl | omega

/-- Opposite initial log rates with identical norms at every Fourier key. -/
theorem opposite_norm (d : ℝ) (j : Lattice) :
    ‖(preparation d).val j‖ = ‖(preparation (-d)).val j‖ := by
  change ‖Extended.raw (2/5) 1 (d/2) j‖ = ‖Extended.raw (2/5) 1 (-d/2) j‖
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), neg_div]
  simp only [Extended.raw, Extended.vertical]
  split_ifs <;> first | rfl | simp [Z_norm]

/-- Both shear inputs, both receivers and all the source rows are fixed.
The raw readings are `10` at `K 0` and `2√26` at `K 1`. The ratio begins
at one. All the readings and their log ratio derivative refer to release. -/
structure Prescribed (v : State) (d : ℝ) : Prop where
  global : 0 < observable v
  shear : ∀ m, (m = 1 ∨ m = 2) → v.val (H m) = X (Complex.I * (2/5))
  vertical : ∀ n, -2 ≤ n → n ≤ 1 → v.val (K n) = Z 1
  extra : v.val (K (-3)) = Z (d/2 : ℝ) ∧ v.val (-K (-3)) = Z (d/2 : ℝ)
  mark_value : mark (H 1) (H 2) (K 0) (K 1) = -2
  opening : ∀ m n, (m = 1 ∨ m = 2) → (n = 0 ∨ n = 1) →
    c v (K n,H m) = length (K n) * 2
  normalized : ∀ m n, (m = 1 ∨ m = 2) → (n = 0 ∨ n = 1) →
    c v (K n,H m) / length (K n) = 2
  ratio_eq : ratio v (H 1) (H 2) (K 0) (K 1) = 1
  balance_eq : balance v 0 (H 1) (H 2) (K 0) (K 1) = -2 + d
  rate : HasDerivWithinAt (fun t => Real.log (ratio (PeriodicIVP.flow.value v t)
    (H 1) (H 2) (K 0) (K 1))) d (Set.Ici 0) 0

/-- With `a = 2/5` and `b = 1`, adding `η = d/2` to the two extra rows
adds `5aη` to both `s_{-1}` and `s_{-2}`. The balance becomes `-2 + d`
and the right log rate at release is exactly `d`. -/
theorem every_rate (d : ℝ) : Prescribed (preparation d) d := by
  have values (m n : ℤ) (hm : m = 1 ∨ m = 2) (hn : n = 0 ∨ n = 1) :
      c (preparation d) (K n,H m) = length (K n) * 2 := by
    rw [preparation, Extended.opening _ _ _ hm hn]
    norm_num
  have pos (n : ℤ) := zero_lt_one.trans_le (frequency_gap (show K n ≠ 0 by simp [K]))
  refine ⟨Extended.global _ _ _, ?_, ?_, ?_, mark_value, values, ?_, ?_, ?_, ?_⟩
  · intro m hm
    simp [preparation, Extended.horizontal, shear, hm]
  · intro n lo hi
    rw [preparation, Extended.row, Extended.vertical, if_pos ⟨lo,hi⟩, Complex.ofReal_one]
  · change Extended.raw (2/5) 1 (d/2) (K (-3)) = _ ∧
      Extended.raw (2/5) 1 (d/2) (-K (-3)) = _
    norm_num [Extended.raw, K, Extended.vertical]
  · intro m n hm hn
    rw [values m n hm hn, mul_div_cancel_left₀ _ (pos n).ne']
  · rw [ratio, values 1 0 (.inl rfl) (.inl rfl), values 2 1 (.inr rfl) (.inr rfl),
      values 1 1 (.inl rfl) (.inr rfl), values 2 0 (.inr rfl) (.inl rfl),
      mul_comm (length (K 0) * 2), div_self]
    exact (mul_pos (mul_pos (pos 1) (by norm_num)) (mul_pos (pos 0) (by norm_num))).ne'
  · rw [preparation, Extended.balance_eq _ (by norm_num) one_ne_zero]
    ring
  · apply (Extended.rate (d/2) (a := 2/5) (b := 1) (by norm_num) one_ne_zero).congr_deriv
    ring

/-! ### The family with no extra pair -/

def vertical (b : ℝ) (n : ℤ) : ℝ := Extended.vertical b 0 n
def launch (a b : ℝ) : State := Extended.launch a b 0
def supply (a b : ℝ) (n : ℤ) : ℝ := Extended.supply a b 0 n

theorem global (a b : ℝ) : 0 < observable (launch a b) := Extended.global a b 0

variable (a b : ℝ)

theorem horizontal (m : ℤ) : (launch a b).val (H m) = X (Complex.I * shear a m) :=
  Extended.horizontal a b 0 m

theorem row (n : ℤ) : (launch a b).val (K n) = Z (vertical b n) :=
  Extended.row a b 0 n

theorem drive_row (n : ℤ) : drive (launch a b) 0 (K n) = Z (supply a b n) :=
  Extended.drive_row a b 0 n

theorem contribution (m n : ℤ) :
    c (launch a b) (K n,H m) =
      length (K n) * (5 * shear a m * vertical b n * vertical b (n-m)) :=
  Extended.contribution a b 0 m n

variable {a b : ℝ} {m n : ℤ}

theorem opening (a b : ℝ) (hm : m = 1 ∨ m = 2) (hn : n = 0 ∨ n = 1) :
    c (launch a b) (K n,H m) = length (K n) * (5*a*b^2) :=
  Extended.opening a b 0 hm hn

/-- In order `-2,-1,0,1` the supplies are `5ab` times `-2,-1,1,2`. -/
theorem balance_eq (ha : 0 < a) (hb : 0 < b) :
    balance (launch a b) 0 (H 1) (H 2) (K 0) (K 1) = -5*a := by
  simpa [launch] using Extended.balance_eq 0 ha hb.ne'

theorem rate (ha : 0 < a) (hb : 0 < b) :
    HasDerivWithinAt (fun t => Real.log (ratio (PeriodicIVP.flow.value (launch a b) t)
      (H 1) (H 2) (K 0) (K 1))) (2-5*a) (Set.Ici 0) 0 := by
  simpa [launch] using Extended.rate 0 ha hb.ne'

/-- With `η = 0`, normalized readings equal to two only allow rates `d < 2`. -/
def Reading (a b d : ℝ) : Prop :=
  0 < observable (launch a b) ∧
    (∀ m n, (m = 1 ∨ m = 2) → (n = 0 ∨ n = 1) →
      c (launch a b) (K n,H m) / length (K n) = 2) ∧
    HasDerivWithinAt (fun t => Real.log (ratio (PeriodicIVP.flow.value (launch a b) t)
      (H 1) (H 2) (K 0) (K 1))) d (Set.Ici 0) 0

private theorem reading {d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (size : 5*a*b^2 = 2) (speed : 2-5*a = d) : Reading a b d := by
  refine ⟨global a b, ?_, (rate ha hb).congr_deriv speed⟩
  intro m n hm hn
  have hk := zero_lt_one.trans_le (frequency_gap (show K n ≠ 0 by simp [K]))
  rw [opening a b hm hn, size, mul_div_cancel_left₀ _ hk.ne']

/-- The original two-parameter family realizes exactly the rates below two. -/
theorem reading_range (d : ℝ) : (∃ a b, Reading a b d) ↔ d < 2 := by
  constructor
  · rintro ⟨a,b,_,values,speed⟩
    have size := values 1 0 (.inl rfl) (.inl rfl)
    have hk := zero_lt_one.trans_le (frequency_gap (show K 0 ≠ 0 by simp [K]))
    rw [opening a b (.inl rfl) (.inl rfl), mul_div_cancel_left₀ _ hk.ne'] at size
    have hb : b ≠ 0 := by rintro rfl; norm_num at size
    have ha : 0 < a := by
      by_contra! h
      exact (show 5*a*b^2 ≤ 0 from mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h) (sq_nonneg _)).not_gt (by linarith)
    have law := Extended.rate 0 ha hb
    have eq := (uniqueDiffWithinAt_Ici 0).eq_deriv _ law speed
    simp only [mul_zero, zero_div, add_zero] at eq
    linarith
  · intro hd
    have h : 0 < 2-d := sub_pos.mpr hd
    refine ⟨(2-d)/5, Real.sqrt (2/(2-d)), reading (by positivity) (by positivity) ?_ ?_⟩
    · rw [Real.sq_sqrt (by positivity)]
      field_simp
    · ring

/-- The three rows `(a,b,5ab²,2-5a)` are `(1/10,2,2,3/2)`, `(2/5,1,2,0)`
and `(8/5,1/2,2,-6)`. In the middle row viscosity cancels transport at
release. A zero derivative there gives no interval of constancy. -/
theorem table : Reading (1/10) 2 (3/2) ∧ Reading (2/5) 1 0 ∧ Reading (8/5) (1/2) (-6) := by
  refine ⟨reading ?_ ?_ ?_ ?_, reading ?_ ?_ ?_ ?_, reading ?_ ?_ ?_ ?_⟩ <;> norm_num

end
end APulso.SquareExample
