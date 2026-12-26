import APulso.ClusterJet

/-! Hold the low frequency fixed and let the other frequencies grow.
At order n+1, division by L^(2n) leaves exactly one transfer from the
initial tone. No separation condition on sums of the tones is needed. -/

namespace APulso.Slice.Cluster
open Set Filter
open scoped Topology
noncomputable section

variable {m : ℕ}

/-- The limiting heat rates. The fixed low tone contributes node zero. -/
def node : Option (Fin m) → ℂ
  | none => 0
  | some i => -2 * ((i.val : ℂ)+1)^2

/- Every row visited in a fixed number of transfers is affine in L.
All weights accumulated from the wind are affine in L². -/
private def leading : Option (Fin m) → ℤ
  | none => 0
  | some i => i.val + 1

private def offset : Option (Fin m) → ℤ
  | none => 1
  | some _ => 0

private def row (p q : ℤ) (L : ℕ) : ℤ := p*L + q

private def weight (a d : ℝ) (L : ℕ) : ℝ := a*L^2 + d

private theorem tone_eq (i : Option (Fin m)) (L : ℕ) :
    (tone L i : ℤ) = row (leading i) (offset i) L := by
  cases i <;> simp [tone,leading,offset,row]

private theorem weight_shift (a d : ℝ) (i : Option (Fin m)) (L : ℕ) :
    weight a d L - (tone L i : ℝ)^2 =
      weight (a-(leading i : ℝ)^2) (d-(offset i : ℝ)^2) L := by
  cases i <;> simp [weight,tone,leading,offset] <;> ring

private theorem row_sub (p q : ℤ) (i : Option (Fin m)) (L : ℕ) :
    row p q L - tone L i = row (p-leading i) (q-offset i) L := by
  rw [tone_eq]
  unfold row
  ring

private theorem row_add (p q : ℤ) (i : Option (Fin m)) (L : ℕ) :
    row p q L + tone L i = row (p+leading i) (q+offset i) L := by
  rw [tone_eq]
  unfold row
  ring

private def matchTone (p q : ℤ) (j : Option (Fin m)) : ℂ :=
  if p = leading j ∧ q = offset j then 1 else 0

private theorem match_limit (p q : ℤ) (j : Option (Fin m)) :
    ∀ᶠ L : ℕ in atTop, (if row p q L = tone L j then (1:ℂ) else 0) = matchTone p q j := by
  filter_upwards [eventually_gt_atTop (offset j-q).natAbs] with L hL
  rw [tone_eq,matchTone]
  by_cases same : p = leading j
  · simp [row,same]
  have diff : row p q L ≠ row (leading j) (offset j) L := by
    intro eq
    have id : (p-leading j) * L = offset j - q := by
      unfold row at eq
      linear_combination eq
    rw [← id,Int.natAbs_mul,Int.natAbs_natCast] at hL
    exact hL.not_ge (Nat.le_mul_of_pos_left L (Int.natAbs_pos.mpr (sub_ne_zero.mpr same)))
  simp [diff,same]

private theorem div_sq_limit (x : ℝ) :
    Tendsto (fun L : ℕ => x / (L:ℝ)^2) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)

private theorem weight_limit (a d : ℝ) :
    Tendsto (fun L : ℕ => weight a d L / (L:ℝ)^2) atTop (𝓝 a) := by
  have h := (div_sq_limit d).const_add a
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with L hL
  have nz : (L:ℝ)^2 ≠ 0 := by positivity
  rw [weight,add_div,mul_div_cancel_right₀ _ nz]

private theorem row_limit (p q : ℤ) :
    Tendsto (fun L : ℕ => (row p q L : ℝ) / L) atTop (𝓝 (p:ℝ)) := by
  have h : Tendsto (fun L : ℕ => (q : ℝ) / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim := h.const_add (p:ℝ)
  rw [add_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 0] with L hL
  have nz : (L:ℝ) ≠ 0 := by positivity
  simp [row,add_div,mul_div_cancel_right₀ _ nz]

private theorem heat_limit (a d : ℝ) (p q : ℤ) :
    Tendsto (fun L : ℕ =>
      ((weight a d L - (1+(row p q L : ℝ)^2) : ℝ) : ℂ) / (L:ℂ)^2)
      atTop (𝓝 ((a-(p:ℝ)^2 : ℝ) : ℂ)) := by
  have h := ((weight_limit a d).sub ((div_sq_limit 1).add ((row_limit p q).pow 2))).ofReal
  simpa only [zero_add,div_pow,← add_div,← sub_div,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_natCast] using h

private theorem transfer_limit (b : ℝ) :
    Tendsto (fun L : ℕ => (-Complex.I * (b : ℂ)) / (L:ℂ)^2) atTop (𝓝 0) := by
  simpa only [mul_div_assoc,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_zero,mul_zero] using (div_sq_limit b).ofReal.const_mul (-Complex.I)

private def scaled (b : ℝ) (j : Option (Fin m)) (n : ℕ) (a d : ℝ) (p q : ℤ) (L : ℕ) : ℂ :=
  signal b L j n (weight a d L) (row p q L) / (L:ℂ)^(2*n)

private def leadingTerm (j : Option (Fin m)) (n : ℕ) (a : ℝ) (p q : ℤ) : ℂ :=
  ((a-(p:ℝ)^2 : ℝ) : ℂ)^n * matchTone p q j

private theorem scaled_succ (b : ℝ) (j : Option (Fin m)) (n : ℕ) (a d : ℝ) (p q : ℤ) (L : ℕ) :
    scaled b j (n+1) a d p q L =
      ((weight a d L - (1+(row p q L : ℝ)^2) : ℝ) : ℂ) / (L:ℂ)^2 * scaled b j n a d p q L +
      (-Complex.I * (b : ℂ)) / (L:ℂ)^2 * ∑ i : Option (Fin m),
        (scaled b j n (a-(leading i : ℝ)^2) (d-(offset i : ℝ)^2)
          (p-leading i) (q-offset i) L +
        scaled b j n (a-(leading i : ℝ)^2) (d-(offset i : ℝ)^2)
          (p+leading i) (q+offset i) L) := by
  unfold scaled
  rw [signal_succ, show 2*(n+1) = 2+2*n by omega, pow_add, add_div,
    mul_div_mul_comm, mul_div_mul_comm, Finset.sum_div]
  simp only [add_div,weight_shift,row_sub,row_add]


/-- At scale L^(2n), a term containing even one transfer disappears. -/
private theorem scaled_limit (b : ℝ) (j : Option (Fin m)) (n : ℕ) (a d : ℝ) (p q : ℤ) :
    Tendsto (scaled b j n a d p q) atTop (𝓝 (leadingTerm j n a p q)) := by
  induction n generalizing a d p q with
  | zero =>
    simp only [leadingTerm,pow_zero,one_mul]
    apply tendsto_const_nhds.congr'
    filter_upwards [match_limit p q j] with L hL
    simp [scaled,signal_zero,hL]
  | succ n ih =>
    have off := tendsto_finsetSum Finset.univ (fun i (_ : i ∈ (Finset.univ :
        Finset (Option (Fin m)))) =>
      (ih (a-(leading i : ℝ)^2) (d-(offset i : ℝ)^2)
        (p-leading i) (q-offset i)).add
      (ih (a-(leading i : ℝ)^2) (d-(offset i : ℝ)^2)
        (p+leading i) (q+offset i)))
    have lim := ((heat_limit a d p q).mul (ih a d p q)).add ((transfer_limit b).mul off)
    rw [zero_mul, add_zero] at lim
    have id : leadingTerm j (n+1) a p q =
        ((a-(p:ℝ)^2 : ℝ) : ℂ) * leadingTerm j n a p q := by
      unfold leadingTerm
      ring
    rw [id]
    exact lim.congr' (Eventually.of_forall (fun L => (scaled_succ b j n a d p q L).symm))

private theorem central_zero (j : Option (Fin m)) (n : ℕ) :
    leadingTerm j n 0 0 0 = 0 := by
  have off : ¬ (0 = leading j ∧ 0 = offset j) := by
    cases j <;> simp [leading,offset]
    omega
  simp [leadingTerm,matchTone,off]

private theorem side_term (i j : Option (Fin m)) (n : ℕ) :
    leadingTerm j n (0-(leading i : ℝ)^2) (0-leading i) (0-offset i) +
    leadingTerm j n (0-(leading i : ℝ)^2) (0+leading i) (0+offset i) =
      if i = j then node j ^ n else 0 := by
  have off : ¬ (0-leading i = leading j ∧ 0-offset i = offset j) := by
    cases i <;> cases j <;> simp [leading,offset]
    omega
  have same : (leading i = leading j ∧ offset i = offset j) ↔ i = j := by
    cases i <;> cases j <;> simp [leading,offset,Fin.ext_iff]
  simp only [leadingTerm,matchTone,if_neg off,same,mul_zero,zero_add]
  split_ifs with h
  · subst j
    rw [mul_one]
    congr 1
    cases i <;> simp [leading,node]
    ring
  rw [mul_zero]

private theorem entry_eq (b : ℝ) (i : Fin m) (j : Option (Fin m)) (L : ℕ) :
    entry b L i j = -scaled b j i.val 0 0 0 0 L +
      (-Complex.I * (b : ℂ)) * ∑ r : Option (Fin m),
        (scaled b j i.val (0-(leading r : ℝ)^2) (0-(offset r : ℝ)^2)
          (0-leading r) (0-offset r) L +
        scaled b j i.val (0-(leading r : ℝ)^2) (0-(offset r : ℝ)^2)
          (0+leading r) (0+offset r) L) := by
  simp only [scaled,← weight_shift,← row_sub,← row_add]
  rw [entry,signal_succ,add_div,mul_div_assoc,mul_div_assoc,Finset.sum_div]
  simp [weight,row,add_div]


/-- Only the transfer matched to the initial tone survives. The
limiting high-frequency columns are a common factor times a
Vandermonde matrix, even with all nonlinear paths present. -/
theorem entry_limit (b : ℝ) (i : Fin m) (j : Option (Fin m)) :
    Tendsto (fun L => entry b L i j) atTop (𝓝 (-Complex.I * (b:ℂ) * node j ^ i.val)) := by
  have off := tendsto_finsetSum Finset.univ (fun r (_ : r ∈ (Finset.univ :
      Finset (Option (Fin m)))) =>
    (scaled_limit b j i.val (0-(leading r : ℝ)^2) (0-(offset r : ℝ)^2)
      (0-leading r) (0-offset r)).add
    (scaled_limit b j i.val (0-(leading r : ℝ)^2) (0-(offset r : ℝ)^2)
      (0+leading r) (0+offset r)))
  have lim := (scaled_limit b j i.val 0 0 0 0).neg.add (off.const_mul (-Complex.I * (b:ℂ)))
  simp only [side_term,central_zero] at lim
  simp only [neg_zero,zero_add,Finset.sum_ite_eq',Finset.mem_univ,if_true] at lim
  apply lim.congr'
  exact Eventually.of_forall (fun L => by simpa only [zero_add] using (entry_eq b i j L).symm)

end
end APulso.Slice.Cluster
