import APulso.ShearPrescriptionCoast

/-! The square on shears 1 and 2 and outputs 0 and g. Its alternating
drive is a summable linear reading. Finite support of the reading would
make the first differences of the shear coefficients periodic on a tail. -/

namespace APulso.ShearBand
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure APulso.Slice Set
noncomputable section

/-- There are nonzero positive shifts beyond every finite observation. -/
def InfiniteShear (A : ℤ → ℝ) : Prop := ∀ n : ℕ, ∃ m : ℤ, (n:ℤ) < m ∧ A m ≠ 0

def squareDrive (N g : ℤ) (a v : ℤ → ℝ) : ℝ :=
  drive N a v (-1) + drive N a v (g-2) - drive N a v (g-1) - drive N a v (-2)

def weights (N g : ℤ) (a : ℤ → ℝ) (i : ℤ) : ℝ :=
  (N:ℝ) * (a (-1-i) + a (g-2-i) - a (g-1-i) - a (-2-i))

variable {a v : ℤ → ℝ} {N g : ℤ} {M : ℝ}

private theorem shift (ha : Summable a) (j : ℤ) : Summable (fun i => a (j-i)) :=
  ((Equiv.subLeft j).summable_iff (f := a)).mpr ha

theorem weights_summable (N g : ℤ) (ha : Summable a) : Summable (weights N g a) :=
  ((((shift ha (-1)).add (shift ha (g-2))).sub (shift ha (g-1))).sub
    (shift ha (-2))).mul_left (N:ℝ)

theorem read_weights (N g : ℤ) (ha : Summable a) (hv : ∀ j, |v j| ≤ M) :
    read (weights N g a) v = squareDrive N g a v := by
  have term (j : ℤ) := read_summable (shift ha j) hv
  have eq (j : ℤ) : (∑' i, a (j-i) * v i) = ∑' m, a m * v (j-m) := by
    simpa only [Equiv.subLeft_apply,sub_sub_cancel] using
      (Equiv.subLeft j).tsum_eq (fun m => a m * v (j-m))
  simp only [read, weights, mul_assoc, sub_mul, add_mul, tsum_mul_left,
    (((term (-1)).add (term (g-2))).sub (term (g-1))).tsum_sub (term (-2)),
    ((term (-1)).add (term (g-2))).tsum_sub (term (g-1)),
    (term (-1)).tsum_add (term (g-2)), eq, squareDrive, drive]
  ring

private theorem periodic_zero {d : ℤ} (hd : 0 < d) (ha : Summable a) {n : ℤ}
    (period : ∀ i, n < i → a (i+d) = a i) (m : ℤ) (hm : n < m) : a m = 0 := by
  have inj : Function.Injective (fun i : ℕ => m + i*d) := by
    intro i j eq
    exact_mod_cast (mul_right_cancel₀ hd.ne' (add_left_cancel eq))
  have same (i : ℕ) : a (m + i*d) = a m := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,period _ (hm.trans_le
        (le_add_of_nonneg_right (mul_nonneg (by positivity) hd.le))),ih]
  exact (summable_const_iff (β := ℕ) (a m)).mp ((ha.comp_injective inj).congr same)

/-- No spacing assumption on the infinite shear is needed. -/
theorem weights_unbounded (hn : N ≠ 0) (hg : 0 < g)
    (ha : Summable a) (infinite : InfiniteShear a) : UnboundedSupport (weights N g a) := by
  intro n
  by_contra! finite
  let d (j : ℤ) := a (j+1) - a j
  have sd : Summable d :=
    (ha.comp_injective (i := fun j : ℤ => j+1) (by intro i j h; exact add_right_cancel h)).sub ha
  have period (i : ℤ) (hi : (n:ℤ) < i) : d (i+g) = d i := by
    have eq := finite (-2-i) (by omega)
    rw [weights,mul_eq_zero] at eq
    have e := eq.resolve_left (by exact_mod_cast hn)
    rw [show -1-(-2-i) = i+1 by ring,show g-2-(-2-i) = i+g by ring,
      show g-1-(-2-i) = i+g+1 by ring,show -2-(-2-i) = i by ring] at e
    unfold d
    linarith only [e]
  obtain ⟨m,hm,nz⟩ := infinite n
  exact nz (periodic_zero one_pos ha (fun i hi =>
    sub_eq_zero.mp (periodic_zero hg sd period i hi)) m hm)

theorem InfiniteShear.heat (h : InfiniteShear a) (t : ℝ) :
    InfiniteShear (slice (ShearBand.heat a) t) := by
  intro n
  obtain ⟨m,hm,nz⟩ := h n
  exact ⟨m,hm,mul_ne_zero nz (Real.exp_pos _).ne'⟩

variable {A : ℤ → ℝ} {K : ℕ} {T : ℝ}

/-- The four partner drives at the chosen date, still using the whole
infinite shear and all the vertical rows of the single coast. -/
def reading (A : ℤ → ℝ) (K : ℕ) (g : ℤ) (x : State) (T : ℝ) : ℝ :=
  squareDrive K g (slice (heat A) T) (slice (profile K x) T)

theorem reading_eq (hf : Band (phase A)) (hk : 0 < K)
    (J : ℕ) (f : ℤ → ℝ) (g : ℤ) (hT : 0 ≤ T) :
    read (weights K g (slice (heat A) T)) (slice (profile K (start hf hk J f)) T) =
      reading A K g (start hf hk J f) T := by
  obtain ⟨M,cap⟩ := (start_law hf hk J f hT).bounded
  exact read_weights _ _ ((heat_bound K hf T).summable T (right_mem_Icc.mpr hT))
    (fun j => cap j T (right_mem_Icc.mpr hT))

/-- Any prescribed terminal band together with any value for the
alternating drive can be reached at an arbitrary nonnegative date. -/
theorem prescribe_square (hf : Band (phase A)) (hA : InfiniteShear A)
    (hk : 0 < K) (hg : 0 < g) (hT : 0 ≤ T) (n : ℕ) (target : ℤ → ℝ) (value : ℝ) :
    ∃ J : ℕ, n ≤ J ∧ size K A < (J:ℝ) + 1/2 ∧ ∃ f : ℤ → ℝ,
      let x := start hf hk J f
      0 < observable x ∧
      (∀ j : ℤ, j.natAbs ≤ n → line K x j T = (target j:ℂ)) ∧
      reading A K g x T = value := by
  have sm := (heat_bound K hf T).summable T (right_mem_Icc.mpr hT)
  obtain ⟨J,nj,gap,f,live,head,last⟩ := prescribe_coast hf hk hT
    (weights_summable K g sm) (weights_unbounded (by omega) hg sm (hA.heat T)) n target value
  exact ⟨J,nj,gap,f,live,head,(reading_eq hf hk J f g hT).symm.trans last⟩

theorem detect_square (hf : Band (phase A)) (hk : 0 < K)
    {J₁ J₂ n : ℕ} (j₁ : J₁ ≤ n) (j₂ : J₂ ≤ n) (gap : size K A < (n:ℝ)+1/2)
    {f h : ℤ → ℝ} (hT : 0 ≤ T)
    (different : reading A K g (start hf hk J₁ f) T ≠ reading A K g (start hf hk J₂ h) T)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ j : ℤ, j.natAbs ≤ n ∧
      profile K (start hf hk J₁ f) j t ≠ profile K (start hf hk J₂ h) j t := by
  rw [← reading_eq hf hk J₁ f g hT,← reading_eq hf hk J₂ h g hT] at different
  exact detect_coasts hf hk j₁ j₂ gap hT different ht

end
end APulso.ShearBand
