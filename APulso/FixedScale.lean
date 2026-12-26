import APulso.LateRelease

/-! Once the dates and the wind are fixed, one scale suffices for the
whole unit cube of targets. The price estimate uses the sum of the
vertical prices for a family of coordinate solutions. -/

namespace APulso.Slice.Late
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Filter Real
open scoped Topology
noncomputable section

variable {n m : ℕ} {f : ℤ → ℂ} {g : Fin n → ℤ → ℂ} {B c : ℝ}

/-- The same release guarantees as `Record`, with the response scale
specified before choosing the target. -/
structure FixedRecord (B c : ℝ) (t y : Fin m → ℝ) (x : State) : Prop where
  price : 3 * minusOne x.val < B
  floor : exp (-B) < observable x
  start : sineMode.signal x 0 = 0
  zero : sineMode.amplitude x = 0
  values : ∀ i, sineMode.center x (t i) = c * y i

theorem FixedRecord.record {x : State} {t y : Fin m → ℝ}
    (w : FixedRecord B c t y x) (hc : 0 < c) : Record B t y x :=
  ⟨w.price,w.floor,w.start,w.zero,c,hc,w.values⟩

private def fit (b : Fin m → Fin n → ℝ) (a : Fin m → ℝ) (i : Fin n) :=
  ∑ l, a l * b l i

private theorem test_fit (q : Fin n → ℝ) (b : Fin m → Fin n → ℝ) (a : Fin m → ℝ) :
    ∑ i, q i * fit b a i = ∑ l, a l * ∑ i, q i * b l i := by
  simp only [fit,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem cargo_fit (hg : ∀ i, Band (g i)) (b : Fin m → Fin n → ℝ) (a : Fin m → ℝ) :
    minusOne (Band.combine hg (fit b a)).cargo.val ≤
      ∑ l, |a l| * minusOne (Band.combine hg (b l)).cargo.val := by
  let u (l : Fin m) := Band.combine hg (b l)
  let v (l : Fin m) := ((u l).scale (a l)).cargo
  have coeff : (fun j => ∑ i, (fit b a i : ℂ) * g i j) =
      fun j => ∑ l, (a l : ℂ) * ∑ i, (b l i : ℂ) * g i j := by
    funext j
    simp only [fit,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    exact Finset.sum_comm
  have eq : (Band.combine hg (fit b a)).cargo.val = (sumState v Finset.univ).val := by
    ext k i
    rw [sumState_apply]
    simp only [v,Band.cargo,coeff,Band.line,Pi.add_apply,PiLp.add_apply]
    split_ifs <;> simp [PiLp.single_apply,Finset.sum_add_distrib]
  rw [eq]
  apply (sumState_size _ _).trans
  refine Finset.sum_le_sum fun l _ => ?_
  have scaled : (v l).val = a l • (u l).cargo.val := by
    ext k i
    simp only [v,Band.cargo,Band.line,Pi.smul_apply,PiLp.smul_apply,Pi.add_apply,PiLp.add_apply]
    split_ifs <;> simp [PiLp.single_apply,Complex.real_smul]
  rw [scaled]
  exact ((NegativeBound.state (u l).cargo).smul (a l)).total

/-- Solve once for each coordinate, then shrink their entire linear
combination by a factor independent of the target in the unit cube. -/
theorem uniform_scale (hf : Band f) (hg : ∀ i, Band (g i))
    (small : 3 * minusOne hf.shear.val < allowance B)
    (live : ∀ i, 0 < observable (hf.pair (hg i)))
    {t : Fin m → ℝ} (ht : ∀ i, 0 ≤ t i)
    (solve : ∀ y : Fin m → ℝ, ∃ b : Fin n → ℝ,
      (∑ i, sineMode.amplitude (hf.pair (hg i)) * b i = 0) ∧
      ∀ l, ∑ i, sineMode.center (hf.pair (hg i)) (t l) * b i = y l) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : Fin m → ℝ, (∀ i, |y i| ≤ 1) → ∃ a : Fin n → ℝ,
      FixedRecord B c t y (hf.pair (Band.combine hg a)) := by
  choose b kill read using fun l : Fin m => solve (fun i => if i = l then 1 else 0)
  let M := ∑ l, minusOne (Band.combine hg (b l)).cargo.val
  have lim : ∀ᶠ c : ℝ in 𝓝 0, 3 * (minusOne hf.shear.val + |c| * M) < allowance B :=
    (show Continuous (fun c => 3 * (minusOne hf.shear.val + |c| * M))
      by fun_prop).continuousAt.eventually (gt_mem_nhds (by simpa using small))
  have pos : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c := self_mem_nhdsWithin
  obtain ⟨c,hc,ok⟩ := (pos.and (mem_nhdsWithin_of_mem_nhds lim)).exists
  refine ⟨c,hc,fun y hy => ?_⟩
  let a (l : Fin m) := c * y l
  let mix := Band.combine hg (fit b a)
  let x := hf.pair mix
  have size : minusOne mix.cargo.val ≤ |c| * M := by
    apply (cargo_fit hg b a).trans
    unfold M
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right ?_ (minusOne_nonneg _)
    rw [show a l = c * y l by rfl,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hy l)
  have cost : 3 * minusOne x.val < allowance B := by
    apply lt_of_le_of_lt _ ok
    exact mul_le_mul_of_nonneg_left
      ((NegativeBound.state hf.shear).add ((NegativeBound.state mix.cargo).mono size)).total
      (by norm_num : (0:ℝ) ≤ 3)
  have floor : exp (-B) < observable x := by
    apply lt_of_lt_of_le _ (terminal_floor x)
    linarith only [(lt_min_iff.mp cost).2]
  have full := (exp_pos _).trans floor
  refine ⟨fit b a,(lt_min_iff.mp cost).1,floor,start _ _,?_,fun i => ?_⟩
  · rw [Band.amplitude_combine hf hg _ live full,test_fit]
    simp [kill]
  rw [Band.center_combine hf hg _ live full (ht i),test_fit]
  simp [read,a]

end
end APulso.Slice.Late
