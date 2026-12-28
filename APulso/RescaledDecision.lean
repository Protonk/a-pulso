import APulso.DecisionHistory

/-! For the rescaled effect F(t) = exp(4t) D(t), a common threshold
can hold at every attained date. Recovering the first N derivatives
of D from those of F costs at most a factor of 5^N. -/

namespace APulso.Interference.Cosine
open Toromi Toromi.SuccessorProcedure Toromi.Lifetime APulso.Slice APulso.Brocot
open Set Real
noncomputable section

namespace Contact

/-- Differentiate exp(4t) D⁽ᵐ⁾(t) another n times. -/
def shifted (z : ℤ → ℝ → ℂ) : ℕ → ℕ → ℝ → ℝ
  | 0, m, t => exp (4*t) * order z m t
  | n+1, m, t => 4 * shifted z n m t + shifted z n (m+1) t

abbrev rescaled (z : ℤ → ℝ → ℂ) (n : ℕ) := shifted z n 0

variable {z : ℤ → ℝ → ℂ} {t T : ℝ}

theorem shifted_rate (h : Chain z 1 1 2 T) (ht : t ∈ Ico 0 T) (n m : ℕ) :
    HasDerivWithinAt (shifted z n m) (shifted z (n+1) m t) (Ici t) t := by
  induction n generalizing m with
  | zero =>
    apply ((((hasDerivAt_id' t).const_mul 4).exp.hasDerivWithinAt).mul
      (order_rate h m t ht)).congr_deriv
    simp only [shifted]
    ring
  | succ n ih => exact ((ih m).const_mul 4).add (ih (m+1))

/-- Each inverse step subtracts four times the current entry from
the next. The largest possible loss per step is a factor of five. -/
theorem rescaled_hit {N : ℕ} {ε : ℝ} (ht : 0 ≤ t)
    (hit : ∃ i ≤ N, ε ≤ |order z i t|) : ∃ n ≤ N, ε / 5^N ≤ |rescaled z n t| := by
  by_contra! small
  have pos := (abs_nonneg _).trans_lt (small 0 (Nat.zero_le _))
  have bound (m n : ℕ) (h : m+n ≤ N) : |shifted z n m t| < 5^m * (ε / 5^N) := by
    induction m generalizing n with
    | zero => simpa [rescaled] using small n (by omega)
    | succ m ih =>
      have step : shifted z n (m+1) t = shifted z (n+1) m t - 4 * shifted z n m t := by
        rw [shifted]; ring
      rw [step,pow_succ]
      apply (abs_sub ..).trans_lt
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
      linarith only [ih n (by omega),ih (n+1) (by omega)]
  obtain ⟨i,hi,big⟩ := hit
  have low := (bound i 0 (by omega)).trans_le
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) pos.le)
  rw [shifted,abs_mul,abs_of_pos (exp_pos _),mul_div_cancel₀ _ (by positivity)] at low
  exact low.not_ge (big.trans (le_mul_of_one_le_left (abs_nonneg _) (one_le_exp (by positivity))))

end Contact

open ComplexCoast Contact

variable {u : State} {t δ : ℝ}

theorem InWind.rescaled_zero (h : InWind u 0) (live : t ∈ (flowPrefix u).attained) :
    rescaled (trace u) 0 t = exp (4*t) * effect (PeriodicIVP.flow.value u t) (V (-1))
      (PeriodicIVP.flow.value u t).val (V 0) := by
  rw [rescaled,shifted,Contact.zero,(h.later live).left]

theorem InWind.rescaled_rate (h : InWind u 0) (live : t ∈ (flowPrefix u).attained) (n : ℕ) :
    HasDerivWithinAt (rescaled (trace u) n) (rescaled (trace u) (n+1) t) (Ici t) t := by
  have room : ∃ T, t < T ∧ T ∈ (flowPrefix u).attained := by
    cases e : PeriodicIVP.flow.limit u with
    | none => exact ⟨t+1,lt_add_one _,live.1.trans (lt_add_one t).le,
        fun _ eq => by rw [e] at eq; contradiction⟩
    | some b =>
      obtain ⟨T,lo,hi⟩ := exists_between (live.2 b e)
      exact ⟨T,lo,live.1.trans lo.le,fun _ eq => by rw [e] at eq; cases eq; exact hi⟩
  obtain ⟨T,lt,done⟩ := room
  exact shifted_rate (h.law done) ⟨live.1,lt⟩ n 0

/-- Test through one unit past the deadline. Beyond that extended
interval, order zero alone clears the fixed margin δ. -/
theorem rescaled_history (B : ℝ) (pos : 0 < δ) :
    ∃ N : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ u : State, InWind u 0 → initial u ∈ family B δ →
      ∀ t ∈ (flowPrefix u).attained, ∃ n ≤ N, η ≤ |rescaled (trace u) n t| := by
  have nn : 0 ≤ deadline B δ := by unfold deadline; positivity
  have heard (c) (hc : c ∈ family B δ) : ∃ t : ℝ, 0 < t ∧ order (path c) 0 t ≠ 0 :=
    ⟨_,nn.trans_lt (lt_add_one _),(after_deadline hc.1 pos hc.2 (lt_add_one _)).ne⟩
  obtain ⟨N,ε,e,test⟩ := (ComplexCoast.window (compact_family B δ) (B := B)
    (fun _ h => h.1) heard (nn.trans (lt_add_one _).le)).1
  refine ⟨N,min (ε / 5^N) δ,by positivity,fun u h mem t live => ?_⟩
  rcases le_or_gt t (deadline B δ + 1) with early|late
  · obtain ⟨i,hi,big⟩ := test _ mem t ⟨live.1,early⟩
    rw [← h.order_path live] at big
    obtain ⟨n,hn,hit⟩ := rescaled_hit live.1 (N := N) ⟨i,hi,big⟩
    exact ⟨n,hn,(min_le_left _ _).trans hit⟩
  refine ⟨0,Nat.zero_le _,(min_le_right _ _).trans ?_⟩
  rw [rescaled,shifted,h.order_path live]
  have cmp := contact_allowance (chain mem.1 t live.1) live.1
    (fun j _ ht => scaled_box mem.1 j ht.1) (δ := δ) (A := 4*(ceiling B)^2)
    (by positivity) (fun x hx => mem.2 x hx.1)
  have d := (div_lt_iff₀ pos).mp (show deadline B δ < t-1 from by linarith only [late])
  exact le_trans (by linarith only [d,cmp]) (neg_le_abs _)

end
end APulso.Interference.Cosine
