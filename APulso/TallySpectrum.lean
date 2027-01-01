import APulso.TallyEstimates

/-! The same convolution bound applies to the full velocity and to its
low frequencies. For outputs of length at most 2N, every split lost by
cutting inputs at 4N has two high inputs. Their energy pays for the loss. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Brocot Finset
open scoped InnerProductSpace
noncomputable section

private def source (a : Lattice → ℝ) (p : Lattice) :=
  length p * ∑' q, a q * a (p-q)

private theorem source_bound {a : Lattice → ℝ} {A N : ℝ} (zero : a 0 = 0)
    (total : HasSum (fun q => (length q * a q)^2) A) (nn : 0 ≤ N)
    (F : Finset Lattice) (low : ∀ p ∈ F, length p ≤ 2*N) :
    ∑ p ∈ F, source a p ^ 2 ≤ 624*N*A^2 := by
  have conv := SupplyConvolution.bound zero zero total total
  have paid : (∑ p ∈ F, source a p ^ 2 / length p) ≤ 312*(A*A) :=
    (conv.1.sum_le_tsum F fun _ _ => div_nonneg (sq_nonneg _) (norm_nonneg _)).trans conv.2
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left paid (by positivity : 0 ≤ 2*N)).trans_eq
    (by ring))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rcases (show 0 ≤ length p from norm_nonneg _).eq_or_lt with e|pos
  · simp [source,← e]
  rw [← mul_div_assoc,le_div_iff₀ pos,mul_comm]
  exact mul_le_mul_of_nonneg_right (low p hp) (sq_nonneg _)

private theorem slope_cost (v : State) {N : ℝ} (nn : 0 ≤ N)
    (F : Finset Lattice) (low : ∀ p ∈ F, length p ≤ 2*N) :
    ∑ p ∈ F, ‖bilinear v.val v.val p‖^2 ≤ 624*N*slopeSize v^2 := by
  have reg := lower_order v.property.1.1 (by decide : 0 ≤ 5) v.property.2
  have total : HasSum (fun q => (length q * ‖v.val q‖)^2) (slopeSize v) := by
    simpa only [profile,pow_one,slopeSize] using squares v 1 (by decide)
  exact (sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _)
    (LocalH3.pointwise reg reg v.property.1.2.2 p) 2).trans
    (source_bound (by simp [v.property.1.1]) total nn F low)

private def shortInput (v : State) (N : ℝ) (q : Lattice) :=
  if length q ≤ 4*N then ‖v.val q‖ else 0

private def longSquare (v : State) (N : ℝ) (q : Lattice) :=
  if N ≤ length q then ‖v.val q‖^2 else 0

private theorem split_cost (v : State) {p : Lattice} {N : ℝ} (nn : 0 ≤ N)
    (low : length p ≤ 2*N) (q : Lattice) :
    ‖v.val q‖ * ‖v.val (p-q)‖ ≤ shortInput v N q * shortInput v N (p-q) +
      (longSquare v N q + longSquare v N (p-q)) := by
  by_cases both : length q ≤ 4*N ∧ length (p-q) ≤ 4*N
  · rw [shortInput,shortInput,if_pos both.1,if_pos both.2]
    exact le_add_of_nonneg_right (by unfold longSquare; split_ifs <;> positivity)
  have tri (k : Lattice) : length (p-k) ≤ length p + length k := by
    have vec : vector (p-k) = vector p - vector k := by
      ext i
      fin_cases i <;> simp [vector]
    unfold length
    rw [vec]
    exact norm_sub_le ..
  have rev := tri (p-q)
  rw [sub_sub_cancel] at rev
  have high : N ≤ length q ∧ N ≤ length (p-q) := by
    rcases not_and_or.mp both with h|h <;> constructor <;> linarith only [h,rev,tri q,nn,low]
  rw [longSquare,longSquare,if_pos high.1,if_pos high.2]
  refine le_trans ?_ (le_add_of_nonneg_left (by unfold shortInput; split_ifs <;> positivity))
  nlinarith [sq_nonneg (‖v.val q‖ - ‖v.val (p-q)‖)]

section
variable (v : State) {M N : ℝ} (mn : 0 ≤ M)
    (tail : ∀ R : ℝ, 1 ≤ R → R ≤ 4*N → ∀ G : Finset Lattice,
      (∀ p ∈ G, R ≤ length p) → R * (∑ p ∈ G, ‖v.val p‖^2) ≤ M)

include tail mn in
private theorem short_sum (nn : 0 ≤ N) :
    ∃ A : ℝ, 0 ≤ A ∧ A ≤ 16*M*N ∧ HasSum (fun q => (length q * shortInput v N q)^2) A := by
  have bound (G : Finset Lattice) : ∑ q ∈ G, (length q * shortInput v N q)^2 ≤ 16*M*N := by
    have cap := low_slope_of_tail_through v tail mn (by positivity : 0 ≤ 4*N)
      (G.filter fun p => length p ≤ 4*N) (fun p hp => (mem_filter.mp hp).2)
    rw [sum_filter] at cap
    simpa [shortInput,mul_ite,ite_pow,profile] using cap.trans_eq (by ring : 4*M*(4*N) = 16*M*N)
  exact ⟨_,tsum_nonneg fun _ => sq_nonneg _,Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) bound,
    (summable_of_sum_le (fun _ => sq_nonneg _) bound).hasSum⟩

include tail in
private theorem long_sum (one : 1 ≤ N) :
    ∃ H : ℝ, HasSum (longSquare v N) H ∧ N*H ≤ M := by
  have pos := zero_lt_one.trans_le one
  have bound (G : Finset Lattice) : ∑ q ∈ G, longSquare v N q ≤ M/N := by
    unfold longSquare
    rw [← sum_filter,le_div_iff₀ pos,mul_comm]
    exact tail N one (by linarith only [one]) _ fun q hq => (mem_filter.mp hq).2
  have nn (q) : 0 ≤ longSquare v N q := by unfold longSquare; split <;> positivity
  exact ⟨_,(summable_of_sum_le nn bound).hasSum,
    (le_div_iff₀' pos).mp (Real.tsum_le_of_sum_le nn bound)⟩

include tail mn in
/-- The low inputs cost at most 624 N (16 M N)² in squared norm.
The omitted splits cost at most 4M at each of at most (5N)³ outputs.
We round the combined squared cost up to 600² M² N³. -/
private theorem clock_cost (one : 1 ≤ N) (F : Finset Lattice)
    (low : ∀ p ∈ F, length p ≤ 2*N) :
    ∑ p ∈ F, ‖bilinear v.val v.val p‖^2 ≤ 360000*M^2*N^3 := by
  have np := zero_lt_one.trans_le one
  have zero : shortInput v N 0 = 0 := by simp [shortInput,v.property.1.1]
  obtain ⟨A,an,cap,sa⟩ := short_sum v mn tail np.le
  obtain ⟨H,sh,cost⟩ := long_sum v tail one
  have hn : 0 ≤ H := sh.tsum_eq ▸ tsum_nonneg fun _ => by unfold longSquare; split <;> positivity
  have row (p) (hp : p ∈ F) :
      ‖bilinear v.val v.val p‖^2 ≤ 2*source (shortInput v N) p ^ 2 + 32*M^2 := by
    have pair := (SupplyConvolution.converges zero zero sa.summable sa.summable p).hasSum
    have both := pair.add (sh.add ((Equiv.subLeft p).hasSum_iff.mpr sh))
    have dom := split_cost v np.le (low p hp)
    have sm := Summable.of_nonneg_of_le (fun _ => by positivity) dom both.summable
    have reg := lower_order v.property.1.1 (by decide : 0 ≤ 5) v.property.2
    have bound := (LocalH3.pointwise reg reg v.property.1.2.2 p).trans
      (mul_le_mul_of_nonneg_left (hasSum_le dom sm.hasSum both) (norm_nonneg _))
    rw [mul_add] at bound
    have extra : length p * (H + H) ≤ 4*M := by
      linarith only [mul_le_mul_of_nonneg_right (low p hp) hn,cost]
    have le : ‖bilinear v.val v.val p‖ ≤ source (shortInput v N) p + 4*M :=
      bound.trans (add_le_add le_rfl extra)
    refine (pow_le_pow_left₀ (norm_nonneg _) le 2).trans ?_
    linarith only [sq_nonneg (source (shortInput v N) p - 4*M)]
  have card : (F.card : ℝ) ≤ (5*N)^3 := by
    have sub : F ⊆ cube ⌊2*N⌋₊ := fun p hp =>
      (mem_cube p _).mpr (Nat.le_floor ((radius_le p).trans (low p hp)))
    refine (Nat.cast_le.mpr (card_le_card sub)).trans ?_
    rw [card_cube]
    push_cast
    exact pow_le_pow_left₀ (by positivity)
      (by linarith only [one,Nat.floor_le (by positivity : 0 ≤ 2*N)]) 3
  refine (sum_le_sum row).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have short := (source_bound zero sa np.le F low).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ an cap 2) (by positivity))
  linarith only [short,mul_le_mul_of_nonneg_right card (by positivity : 0 ≤ 32*M^2),
    show 0 ≤ M^2*N^3 by positivity]

include tail mn in
private theorem shell_work (one : 1 ≤ N) (F : Finset Lattice)
    (high : ∀ p ∈ F, N ≤ length p) (low : ∀ p ∈ F, length p ≤ 2*N) :
    ∑ p ∈ F, |LineWork.work v p| ≤ 1200*M*Real.sqrt M*N := by
  have np := zero_lt_one.trans_le one
  have energy : (∑ p ∈ F, ‖v.val p‖^2) ≤ M/N :=
    (le_div_iff₀' np).mpr (tail N one (by linarith only [one]) F high)
  have cs : (∑ p ∈ F, |LineWork.work v p|)^2 ≤
      (∑ p ∈ F, ‖v.val p‖^2) * ∑ p ∈ F, 4*‖bilinear v.val v.val p‖^2 := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul F (fun _ _ => sq_nonneg _)
      (fun _ _ => by positivity) fun p _ => ?_
    rw [LineWork.work,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (abs_real_inner_le_norm ..) zero_le_two) 2).trans_eq (by ring)
  rw [← mul_sum] at cs
  apply le_of_sq_le_sq _ (by positivity)
  refine cs.trans ((mul_le_mul energy (mul_le_mul_of_nonneg_left
    (clock_cost v mn tail one F low) (by norm_num : (0:ℝ) ≤ 4))
    (by positivity) (by positivity)).trans_eq ?_)
  rw [mul_pow,mul_pow,Real.sq_sqrt mn]
  field_simp
  ring

include tail mn in
private theorem low_work (one : 1 ≤ N) (F : Finset Lattice)
    (low : ∀ p ∈ F, length p ≤ N) :
    ∑ p ∈ F, |LineWork.work v p| ≤ 2400*M*Real.sqrt M*N := by
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near one (by norm_num : (1:ℝ) < 2)
  have cut : (∑ p ∈ F, |LineWork.work v p|) = ∑ p ∈ F.erase 0, |LineWork.work v p| := by
    by_cases zero : 0 ∈ F
    · rw [sum_erase_eq_sub zero]
      simp [LineWork.work,v.property.1.1]
    rw [erase_eq_of_notMem zero]
  have start (p) (hp : p ∈ F.erase 0) := frequency_gap (mem_erase.mp hp).1
  have top (p) (hp : p ∈ F.erase 0) := (low p (mem_erase.mp hp).2).trans_lt hi
  rw [cut,SquarePartition.partition length _ _ start top]
  have shell (i : ℕ) (hi : i ∈ range (n+1)) :
      ∑ p ∈ LineScale.band (F.erase 0) i, |LineWork.work v p| ≤ 1200*M*Real.sqrt M*2^i := by
    have top : (2:ℝ)^i ≤ N :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_of_lt_succ (mem_range.mp hi))).trans lo
    exact shell_work v mn (fun R ro le =>
      tail R ro (le.trans (mul_le_mul_of_nonneg_left top (by norm_num))))
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) _
      (fun _ hp => (mem_filter.mp hp).2.1) (fun _ hp => (mem_filter.mp hp).2.2.le)
  refine (sum_le_sum shell).trans ?_
  rw [← mul_sum]
  have geo : (∑ i ∈ range (n+1), (2:ℝ)^i) ≤ 2*N := by
    have eq := geom_sum_mul (2:ℝ) (n+1)
    rw [pow_succ] at eq
    linarith only [lo,eq]
  exact (mul_le_mul_of_nonneg_left geo (by positivity : 0 ≤ 1200*M*Real.sqrt M)).trans_eq
    (by ring)

end

/-- At one date the tails through 4N pay for all three estimates on
outputs through 2N. Split at N before summing the smaller shells so
that the last shell never needs a tail above 4N. -/
theorem spectrum_of_tail_through (v : State) {C L N : ℝ}
    (co : 1 ≤ C) (lo : 1 ≤ L) (no : 1 ≤ N)
    (tail : ∀ R : ℝ, 1 ≤ R → R ≤ 4*N → ∀ G : Finset Lattice,
      (∀ p ∈ G, R ≤ length p) → R * (∑ p ∈ G, ‖v.val p‖^2) ≤ C*L)
    (F : Finset Lattice) (low : ∀ p ∈ F, length p ≤ 2*N) :
    (∑ p ∈ F, |LineWork.work v p|) ≤ 360000*C^2*L*Real.sqrt L*N ∧
    (∑ p ∈ F, ‖bilinear v.val v.val p‖^2) ≤ 360000*C^2*L^2*N^3 ∧
    (∑ p ∈ F, ‖bilinear v.val v.val p‖^2) ≤ 360000*C^2*N*slopeSize v^2 := by
  have cp := zero_lt_one.trans_le co
  have lp := zero_lt_one.trans_le lo
  have np := zero_lt_one.trans_le no
  have mn := mul_nonneg cp.le lp.le
  have sq : C ≤ C^2 := le_self_pow₀ co (by decide)
  refine ⟨?_,(clock_cost v mn tail no F low).trans_eq (by ring),?_⟩
  · have left := low_work v mn tail no (F.filter fun p => length p ≤ N)
      fun _ hp => (mem_filter.mp hp).2
    have right := shell_work v mn tail no (F.filter fun p => ¬ length p ≤ N)
      (fun _ hp => (lt_of_not_ge (mem_filter.mp hp).2).le)
      (fun p hp => low p (mem_filter.mp hp).1)
    have full := add_le_add left right
    rw [sum_filter_add_sum_filter_not, Real.sqrt_mul cp.le] at full
    have root : Real.sqrt C ≤ C := Real.sqrt_le_iff.mpr ⟨cp.le,sq⟩
    have cap : 3600*C*Real.sqrt C ≤ 360000*C^2 := by
      linarith only [mul_le_mul_of_nonneg_left root cp.le,sq_nonneg C]
    exact full.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cap lp.le)
        (Real.sqrt_nonneg _)) np.le))
  · have rate : 624 ≤ 360000*C^2 := by linarith only [co,sq]
    exact (slope_cost _ np.le F low).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rate np.le) (sq_nonneg _))

/-- One enlargement of the constant gives the two source bounds and
the absolute work bound on every prefix with the same tail estimate. -/
theorem band_bounds {C : ℝ} (co : 1 ≤ C) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (u : ℝ → State) (r b L : ℝ),
      ClockEnergy u r b L C → BandBounds u r b L D := by
  have sq : C ≤ C^2 := le_self_pow₀ co (by decide)
  have big : C ≤ 360000*C^2 := sq.trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
  refine ⟨360000*C^2,co.trans big,fun u r b L h => ?_⟩
  have lp := zero_lt_one.trans_le h.scale
  have grow := mul_le_mul_of_nonneg_right big lp.le
  have bounds (y) (hy : y ∈ Set.Icc r b) (N) (no : 1 ≤ N) :=
    spectrum_of_tail_through (u y) co h.scale no (fun R ro _ => h.tail y hy R ro)
  refine ⟨⟨co.trans big,h.scale,fun y hy R ro F high => (h.tail y hy R ro F high).trans grow,
    fun x y rx xy yb => (h.diss x y rx xy yb).trans
      (mul_le_mul_of_nonneg_right grow (Real.sqrt_nonneg _))⟩,?_,?_,?_⟩
  · intro y hy R ro F low
    exact (bounds y hy R ro F fun p hp => (low p hp).trans (by linarith only [ro])).1
  · exact fun y hy N no F low => (bounds y hy N no F low).2.1
  · exact fun y hy N no F low => (bounds y hy N no F low).2.2

end
end APulso.CutFlow
