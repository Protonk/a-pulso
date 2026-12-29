import APulso.SquareRate
import APulso.ShearInput

/-! Four equal normalized contributions at release can have different
logarithmic ratio derivatives. Compute them on global shear coasts. -/

namespace APulso.SquareExample
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Brocot Interference FourierProducts SquareRate RelayPositive SupplyBound
open scoped InnerProductSpace
noncomputable section

def K (n : ℤ) : Lattice := (5,n,0)

def shear (a : ℝ) (m : ℤ) : ℝ :=
  if m = 1 ∨ m = 2 then a else if m = -1 ∨ m = -2 then -a else 0

def vertical (b : ℝ) (n : ℤ) : ℝ := if -2 ≤ n ∧ n ≤ 1 then b else 0

private def raw (a b : ℝ) (p : Lattice) : CVec :=
  if p.2.2 ≠ 0 then 0 else
  if p.1 = 0 then X (Complex.I * shear a p.2.1) else
  if p.1 = 5 then Z (vertical b p.2.1) else
  if p.1 = -5 then Z (vertical b (-p.2.1)) else 0

private theorem reflection (a : ℝ) (m : ℤ) : shear a (-m) = -shear a m := by
  unfold shear
  split_ifs <;> first | omega | simp

def launch (a b : ℝ) : State := by
  refine ⟨raw a b, ⟨?_,?_,?_⟩,?_⟩
  · norm_num [raw,shear]
  · rintro ⟨x,n,z⟩
    ext i
    simp only [raw,Prod.fst_neg,Prod.snd_neg,neg_eq_iff_eq_neg,neg_neg,reflection]
    split_ifs <;> try omega
    all_goals fin_cases i <;> simp [X,Z,conjVec,Matrix.cons_val_two]
  · rintro ⟨x,n,z⟩
    simp only [raw]
    split_ifs <;> simp_all [X,Z,PiLp.inner_apply,freq,Fin.sum_univ_three,Matrix.cons_val_two]
  · apply summable_of_ne_finset_zero (s := Finset.Icc ((-5,-2,0) : Lattice) (5,2,0))
    rintro ⟨x,n,z⟩ off
    simp only [Finset.mem_Icc, Prod.le_def] at off
    suffices raw a b (x,n,z) = 0 by simp [profile,this]
    simp only [raw,shear,vertical]
    split_ifs <;> first | omega | simp

theorem global (a b : ℝ) : 0 < observable (launch a b) := by
  have planar : Planar (launch a 0).val := by
    change Planar (raw a 0)
    exact ⟨fun k hk => by simp [raw,hk], fun k => by
      simp only [raw,vertical]; split_ifs <;> simp [X,Matrix.cons_val_two]⟩
  have gap : Vertical ((launch a b).val - (launch a 0).val) := by
    change Vertical (raw a b - raw a 0)
    constructor
    · intro k hk; simp [raw,hk]
    · intro k; simp only [Pi.sub_apply,raw]; split_ifs <;> simp [Z]
    · intro k; simp only [Pi.sub_apply,raw]; split_ifs <;> simp [Z]
  exact observable_pos_of_planar planar ((observable_pos_iff_global _).mpr planar.global) gap

variable (a b : ℝ)

theorem horizontal (m : ℤ) : (launch a b).val (H m) = X (Complex.I * shear a m) := by
  change raw a b (H m) = _
  simp [raw,H]

theorem row (n : ℤ) : (launch a b).val (K n) = Z (vertical b n) := by
  change raw a b (K n) = _
  simp [raw,K]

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
    incoming (launch a b) k q = 0 := by
  have h : inner ℂ (freq q) (raw a b (k-q)) = 0 := by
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
  change projection k (advectTerm (raw a b) (raw a b) k (k-q)) = _
  simp [advectTerm,h,projection]

private theorem drive_shear (m : ℤ) : drive (launch a b) 0 (H m) = 0 := by
  rw [drive, Pi.add_apply, Pi.zero_apply, add_zero, ← (incoming_sum _ _).tsum_eq]
  have quiet (q : Lattice) : incoming (launch a b) (H m) q = 0 := by
    refine silent a b _ _ rfl ?_
    by_cases hx : q.1 = 0
    · exact .inr (.inl hx)
    exact .inl (by simp [H,hx])
  simp [quiet]

private theorem diff (n j : ℤ) : K n - K j = H (n-j) := by simp [K,H]
private theorem other (n m : ℤ) : K n - H m = K (n-m) := by simp [K,H]

private theorem incoming_at (n j : ℤ) :
    incoming (launch a b) (K n) (K j) = Z (5 * shear a (n-j) * vertical b j : ℝ) := by
  rw [incoming_eq, diff, horizontal, row, transport]

private theorem outside (n : ℤ) (q : Lattice)
    (off : q ∉ ({K (n-1), K (n-2), K (n+1), K (n+2)} : Finset Lattice)) :
    incoming (launch a b) (K n) q = 0 := by
  by_cases hz : q.2.2 = 0
  · refine silent a b _ _ rfl ?_
    rcases q with ⟨x,y,z⟩
    change z = 0 at hz
    simp [K] at off
    simp only [K, Prod.fst_sub, Prod.snd_sub]
    by_cases h : 5-x = 0
    · right; right
      rw [shear, if_neg (by omega), if_neg (by omega)]
    exact .inl h
  rw [incoming_eq]
  have eq : (launch a b).val q = 0 := by
    change raw a b q = _
    simp [raw,hz]
  simp [eq]

/-- The only transport comes from the four shear rows. -/
def supply (n : ℤ) : ℝ :=
  5*a*(vertical b (n-1) + vertical b (n-2) - vertical b (n+1) - vertical b (n+2))

theorem drive_row (n : ℤ) : drive (launch a b) 0 (K n) = Z (supply a b n) := by
  rw [drive, Pi.add_apply, Pi.zero_apply, add_zero, ← (incoming_sum _ _).tsum_eq,
    tsum_eq_sum (outside a b n)]
  have inj : Function.Injective K := by intro i j eq; simpa [K] using eq
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp only [incoming_at]
    ext i
    fin_cases i <;> norm_num [Z,supply,shear,Matrix.cons_val_two]
    ring
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, inj.eq_iff]; omega

/-- The reverse order contributes zero. Both the receiving vertical
coefficient and the transported one occur in the surviving term. -/
theorem contribution (m n : ℤ) :
    c (launch a b) (K n,H m) =
      length (K n) * (5 * shear a m * vertical b n * vertical b (n-m)) := by
  simp only [c, incoming_eq, other, diff, sub_sub_cancel, horizontal, row,
    transport, reverse, along, inner_zero_right, Z_inner]
  apply congrArg (length (K n) * ·)
  simp
  ring

private theorem replacement (m n : ℤ) :
    adjustment (launch a b) 0 (K n) (H m) = length (K n) * (5 * shear a m *
      (supply a b n * vertical b (n-m) + vertical b n * supply a b (n-m))) := by
  simp only [adjustment, orderedDrive, incoming_eq, correction, other, diff,
    sub_sub_cancel, horizontal, row, drive_shear, drive_row, transport, reverse,
    map_zero, zero_apply, add_zero, along,
    inner_zero_right, Z_inner]
  apply congrArg (length (K n) * ·)
  simp
  ring

variable {a b : ℝ} {m n : ℤ}

private theorem occupied (hm : m = 1 ∨ m = 2) (hn : n = 0 ∨ n = 1) :
    shear a m = a ∧ vertical b n = b ∧ vertical b (n-m) = b :=
  ⟨if_pos hm, if_pos (by omega), if_pos (by omega)⟩

theorem opening (a b : ℝ) (hm : m = 1 ∨ m = 2) (hn : n = 0 ∨ n = 1) :
    c (launch a b) (K n,H m) = length (K n) * (5*a*b^2) := by
  obtain ⟨h,r,q⟩ := occupied (a := a) (b := b) hm hn
  rw [contribution, h, r, q]
  ring

private theorem positive (ha : 0 < a) (hb : 0 < b) (hm : m = 1 ∨ m = 2)
    (hn : n = 0 ∨ n = 1) : 0 < c (launch a b) (K n,H m) := by
  have hk := zero_lt_one.trans_le (frequency_gap (show K n ≠ 0 by simp [K]))
  rw [opening a b hm hn]
  positivity

private theorem relative (ha : 0 < a) (hb : 0 < b) (hm : m = 1 ∨ m = 2)
    (hn : n = 0 ∨ n = 1) :
    adjustment (launch a b) 0 (K n) (H m) / c (launch a b) (K n,H m) =
      supply a b n / b + supply a b (n-m) / b := by
  obtain ⟨h,r,q⟩ := occupied (a := a) (b := b) hm hn
  have hk := zero_lt_one.trans_le (frequency_gap (show K n ≠ 0 by simp [K]))
  rw [replacement, opening a b hm hn, h, r, q]
  field_simp

/-- Only the opposite vertical partners remain after alternating. -/
theorem balance_eq (ha : 0 < a) (hb : 0 < b) :
    balance (launch a b) 0 (H 1) (H 2) (K 0) (K 1) = -5*a := by
  rw [balance, relative ha hb (.inl rfl) (.inl rfl), relative ha hb (.inr rfl) (.inr rfl),
    relative ha hb (.inl rfl) (.inr rfl), relative ha hb (.inr rfl) (.inl rfl)]
  norm_num [supply,vertical]
  field_simp
  ring

theorem mark_value : mark (H 1) (H 2) (K 0) (K 1) = -2 := by
  norm_num [mark, CyclicSheets.dot, H, K]

/-- The same global coast supplies the four right derivatives. -/
theorem rate (ha : 0 < a) (hb : 0 < b) :
    HasDerivWithinAt (fun t => Real.log (ratio (PeriodicIVP.flow.value (launch a b) t)
      (H 1) (H 2) (K 0) (K 1))) (2-5*a) (Set.Ici 0) 0 := by
  have arc := Arc.of_coast ((exactWeight _).global_of_pos (global a b) 1 zero_le_one)
  have pos (m n : ℤ) (hm : m = 1 ∨ m = 2) (hn : n = 0 ∨ n = 1) :
      0 < c (PeriodicIVP.flow.value (launch a b) 0) (K n,H m) := by
    rw [PeriodicIVP.flow.initial]
    exact positive ha hb hm hn
  apply (log_ratio_rate arc ⟨le_rfl, one_pos⟩
    (pos 1 0 (.inl rfl) (.inl rfl)) (pos 2 1 (.inr rfl) (.inr rfl))
    (pos 1 1 (.inl rfl) (.inr rfl)) (pos 2 0 (.inr rfl) (.inl rfl))).congr_deriv
  rw [PeriodicIVP.flow.initial, mark_value, balance_eq ha hb]
  push_cast
  ring

/-- The same four normalized readings and a prescribed initial rate. -/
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

theorem table : Reading (1/10) 2 (3/2) ∧ Reading (2/5) 1 0 ∧ Reading (8/5) (1/2) (-6) := by
  refine ⟨reading ?_ ?_ ?_ ?_, reading ?_ ?_ ?_ ?_, reading ?_ ?_ ?_ ?_⟩ <;> norm_num

end
end APulso.SquareExample
