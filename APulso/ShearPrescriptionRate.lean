import APulso.ShearPrescriptionEdges

/-! The logarithmic rate of the actual positive square at an arbitrary
date of a global unforced coast. The horizontal shear, the finite vertical
head and the date are fixed before choosing the rate. -/

namespace APulso.ShearBand
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure Toromi.Lifetime
open APulso.Slice Interference RelayPositive Set
noncomputable section

/-- Outputs and partners on the vertical line, counting coincident
indices once when specifying values. -/
def vertices (g : ℤ) : Finset ℤ := {0,g,-1,g-2,g-1,-2}

/-- An edge of the chosen square, with the shear given first. -/
def edge (K : ℕ) (x : State) (m j : ℤ) (t : ℝ) :=
  c (PeriodicIVP.flow.value x t) (output K j,H m)

def positive (K : ℕ) (g : ℤ) (x : State) (T : ℝ) : Prop :=
  0 < edge K x 1 0 T ∧ 0 < edge K x 2 g T ∧ 0 < edge K x 1 g T ∧ 0 < edge K x 2 0 T

def logRatio (K : ℕ) (g : ℤ) (x : State) (t : ℝ) :=
  Real.log (SquareRate.ratio (PeriodicIVP.flow.value x t) (H 1) (H 2) (output K 0) (output K g))

variable {K J : ℕ} {A f : ℤ → ℝ} {T b : ℝ} {m j g : ℤ}

private theorem edge_positive (hf : Band (phase A)) (hk : 0 < K) (hT : 0 ≤ T)
    (hb : 0 < b) (hm : 0 < A m)
    (row : profile K (start hf hk J f) j T = b)
    (other : profile K (start hf hk J f) (j-m) T = b) :
    0 < edge K (start hf hk J f) m j T := by
  have len := zero_lt_one.trans_le
    (frequency_gap (show output K j ≠ 0 by simp [output,hk.ne']))
  rw [edge,contribution hf hk J f m j hT,row,other,heat]
  positivity

private def relative (A : ℤ → ℝ) (K : ℕ) (x : State) (T b : ℝ) (j : ℤ) :=
  -rate K j + drive K (slice (heat A) T) (slice (profile K x) T) j / b

private theorem row_rate (hf : Band (phase A)) (hk : 0 < K) (hT : 0 ≤ T)
    (hb : 0 < b) (row : profile K (start hf hk J f) j T = b) :
    let x := start hf hk J f
    HasDerivWithinAt (profile K x j)
      (relative A K x T b j * profile K x j T) (Ici T) T := by
  intro x
  apply ((start_law hf hk J f (hT.trans (le_add_of_nonneg_right zero_le_one))).law
    j T ⟨hT,lt_add_one T⟩).congr_deriv
  unfold x relative
  rw [row,add_mul,div_mul_cancel₀ _ hb.ne']

private theorem edge_rate (hf : Band (phase A)) (hk : 0 < K) (hT : 0 ≤ T)
    (hb : 0 < b) (row : profile K (start hf hk J f) j T = b)
    (other : profile K (start hf hk J f) (j-m) T = b) :
    let x := start hf hk J f
    HasDerivWithinAt (edge K x m j)
      ((-(m:ℝ)^2 + relative A K x T b j + relative A K x T b (j-m)) *
        edge K x m j T) (Ici T) T := by
  intro x
  have shear : HasDerivWithinAt (heat A m) (-(m:ℝ)^2 * heat A m T) (Ici T) T := by
    apply (((((hasDerivAt_id' T).const_mul (-(m:ℝ)^2)).exp).const_mul
      (A m)).hasDerivWithinAt).congr_deriv
    unfold heat
    ring
  have d := ((((shear.const_mul (K:ℝ)).mul (row_rate hf hk hT hb row)).mul
    (row_rate hf hk hT hb other)).const_mul (length (output K j)))
  apply HasDerivWithinAt.congr_of_mem _ (fun t ht =>
    contribution hf hk J f m j (hT.trans ht)) self_mem_Ici
  apply d.congr_deriv
  rw [edge,contribution hf hk J f m j hT]
  simp only [x, Pi.mul_apply]
  ring

private theorem ratio_rate {a b c d : ℝ → ℝ} {A B C D : ℝ}
    (ha : HasDerivWithinAt a (A * a T) (Ici T) T)
    (hb : HasDerivWithinAt b (B * b T) (Ici T) T)
    (hc : HasDerivWithinAt c (C * c T) (Ici T) T)
    (hd : HasDerivWithinAt d (D * d T) (Ici T) T)
    (pa : 0 < a T) (pb : 0 < b T) (pc : 0 < c T) (pd : 0 < d T) :
    HasDerivWithinAt (fun t => Real.log (a t * b t / (c t * d t)))
      (A + B - C - D) (Ici T) T := by
  have den := (mul_pos pc pd).ne'
  have nz := (div_pos (mul_pos pa pb) (mul_pos pc pd)).ne'
  apply (((ha.mul hb).div (hc.mul hd) den).log nz).congr_deriv
  simp only [Pi.div_apply,Pi.mul_apply]
  field_simp
  ring

/-- The two common shear terms and both output terms cancel. The heat
contribution at the partners is the negative of the mark, hence +2g. -/
theorem log_rate (hf : Band (phase A)) (hk : 0 < K)
    (h₁ : 0 < A 1) (h₂ : 0 < A 2) (hT : 0 ≤ T) (hb : 0 < b)
    (fixed : ∀ j ∈ vertices g, profile K (start hf hk J f) j T = b) :
    let x := start hf hk J f
    positive K g x T ∧
      HasDerivWithinAt (logRatio K g x) (2*g + reading A K g x T / b) (Ici T) T := by
  intro x
  have v₀ := fixed 0 (by simp [vertices])
  have vg := fixed g (by simp [vertices])
  have v₁ := fixed (0-1) (by simp [vertices])
  have v₂ := fixed (0-2) (by simp [vertices])
  have vg₁ := fixed (g-1) (by simp [vertices])
  have vg₂ := fixed (g-2) (by simp [vertices])
  have p₁₁ := edge_positive hf hk hT hb h₁ v₀ v₁
  have p₂₂ := edge_positive hf hk hT hb h₂ vg vg₂
  have p₁₂ := edge_positive hf hk hT hb h₁ vg vg₁
  have p₂₁ := edge_positive hf hk hT hb h₂ v₀ v₂
  refine ⟨⟨p₁₁,p₂₂,p₁₂,p₂₁⟩,?_⟩
  apply (ratio_rate (edge_rate hf hk hT hb v₀ v₁) (edge_rate hf hk hT hb vg vg₂)
    (edge_rate hf hk hT hb vg vg₁) (edge_rate hf hk hT hb v₀ v₂)
    p₁₁ p₂₂ p₁₂ p₂₁).congr_deriv
  simp only [relative,rate,reading,squareDrive,x,zero_sub,Int.cast_sub,Int.cast_neg,
    Int.cast_one,Int.cast_zero,Int.cast_ofNat]
  ring

/-- Keep a prescribed vertical head and the full horizontal shear fixed.
At any chosen date the square of mark −2g can have any real right
logarithmic rate. The vertical launch has finite support. -/
theorem every_rate (hf : Band (phase A)) (infinite : InfiniteShear A)
    (h₁ : 0 < A 1) (h₂ : 0 < A 2) (hk : 2 < K) (hg : 0 < g)
    (hT : 0 ≤ T) (hb : 0 < b) (n : ℕ) (target : ℤ → ℝ)
    (fixed : ∀ j ∈ vertices g, target j = b) (r : ℝ) :
    ∃ J : ℕ, n ≤ J ∧ size K A < (J:ℝ)+1/2 ∧ ∃ f : ℤ → ℝ,
      let x := start hf (show 0 < K by omega) J f
      0 < observable x ∧
      (∀ j : ℤ, j.natAbs ≤ n → line K x j T = (target j:ℂ)) ∧
      (∀ j ∈ vertices g, line K x j T = (b:ℂ)) ∧
      positive K g x T ∧ HasDerivWithinAt (logRatio K g x) r (Ici T) T := by
  have pos : 0 < K := by omega
  let m := n + g.natAbs + 2
  have nm : n ≤ m := by unfold m; omega
  have mem (j : ℤ) (hj : j ∈ vertices g) : j.natAbs ≤ m := by
    unfold m
    simp only [vertices,Finset.mem_insert,Finset.mem_singleton] at hj
    omega
  obtain ⟨J,mj,gap,f,live,head,last⟩ :=
    prescribe_square hf infinite pos hg hT m target ((r-2*g)*b)
  have common (j : ℤ) (hj : j ∈ vertices g) : line K (start hf pos J f) j T = (b:ℂ) := by
    rw [head j (mem j hj),fixed j hj]
  have values (j : ℤ) (hj : j ∈ vertices g) : profile K (start hf pos J f) j T = b := by
    rw [profile,common j hj,Complex.ofReal_re]
  obtain ⟨good,law⟩ := log_rate hf pos h₁ h₂ hT hb values
  refine ⟨J,nm.trans mj,gap,f,live,fun j hj => head j (hj.trans nm),common,good,?_⟩
  apply law.congr_deriv
  rw [last,mul_div_cancel_right₀ _ hb.ne']
  ring

/-- One concrete choice of signed shear, with arbitrarily small positive
scale. The same horizontal launch works for every date, head and rate. -/
def geometric (d : ℝ) (m : ℤ) : ℝ := d * m * (1/2)^m.natAbs

theorem geometric_positive {d : ℝ} (hd : 0 < d) {m : ℤ} (hm : 0 < m) :
    0 < geometric d m := by unfold geometric; positivity

theorem geometric_infinite {d : ℝ} (hd : 0 < d) : InfiniteShear (geometric d) := by
  intro n
  exact ⟨n+1,by omega,(geometric_positive hd (by omega)).ne'⟩

theorem geometric_band (d : ℝ) : Band (phase (geometric d)) := by
  refine ⟨?_,by simp [phase,geometric],fun m => ?_⟩
  · intro k
    have s : Summable (fun n : ℕ => |d| * n * (1/2 : ℝ)^n * (1+n)^k) := by
      have aux := (summable_nat_add_iff 1).mpr
        (summable_pow_mul_geometric_of_norm_lt_one (k+1) (r := (1/2:ℝ)) (by norm_num))
      apply Summable.of_nonneg_of_le (fun i => by positivity) _ (aux.mul_left (2*|d|))
      intro i
      rw [Nat.cast_add,Nat.cast_one,pow_succ,pow_succ]
      calc
        _ ≤ |d| * ((i:ℝ)+1) * (1/2)^i * (1+i)^k := by gcongr; linarith
        _ = _ := by ring
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [phase,geometric,abs_mul,abs_pow] using s
  · have two : starRingEnd ℂ 2 = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
    simp [phase,geometric,two]

end
end APulso.ShearBand
