import APulso.SquareScreenBase
import APulso.SquareLong
import APulso.OutputMass

/-! Select one graph before any list of forbidden names is chosen.
Strictness of the four tests permits keeping that graph while the
date and the list both vary. -/

namespace APulso.SquareScreen
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Brocot RelayOrders RelayPositive RelayRoots RelayInterval RelayMarks
open RelayDeletion SquareRepair Finset Filter Topology
open scoped Classical
noncomputable section

variable {x : State} {G : Finset Order} {P : Set Lattice}
  {K N a b E W κ ε α₀ : ℝ}

/-- Each removal acts only on the part left by its predecessors.
The four costs all refer to G, even if some of the tests fail together. -/
theorem discard (h : Kept x P G (10*K) α₀) (hk : 0 < K)
    (hN : 0 ≤ N) (ha : 0 ≤ a) (hE : energy x ≤ E) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (long : LongBound x G b W) :
    let S := ∑ e ∈ G, c x e
    ∃ F ⊆ G, (∀ e ∈ F, tests x S N a b κ ε e) ∧
      (∑ e ∈ G \ F, c x e) ≤ cost K N a E W κ ε * S := by
  intro S
  have hs : 0 ≤ S := sum_nonneg fun e he => (h.positive e he).le
  let U := G.filter fun e => N < longest e
  let V := U.filter fun e => a * S^((2:ℝ)/7) < longest e
  let Y := V.filter fun e => longest e < b * S^((4:ℝ)/7)
  let F := Y.filter fun e => κ * S * SquareErrors.weight x e < ε * c x e
  have ug : U ⊆ G := filter_subset _ _
  have vu : V ⊆ U := filter_subset _ _
  have yv : Y ⊆ V := filter_subset _ _
  have fy : F ⊆ Y := filter_subset _ _
  have fg := ((fy.trans yv).trans vu).trans ug
  have first : (∑ e ∈ G \ U, c x e) ≤ 26*N^2 / (10*K) * S := by
    refine SquareShort.small_share h sdiff_subset hN ?_ (by positivity)
    intro e he
    obtain ⟨hg,off⟩ := mem_sdiff.mp he
    exact le_of_not_gt fun lt => off (mem_filter.mpr ⟨hg,lt⟩)
  have second : (∑ e ∈ U \ V, c x e) ≤
      Real.sqrt 26 * a^((7:ℝ)/2) * E^((3:ℝ)/2) * S := by
    refine SquareShort.low ha hs hE ?_
    intro e he
    obtain ⟨hu,off⟩ := mem_sdiff.mp he
    exact le_of_not_gt fun lt => off (mem_filter.mpr ⟨hu,lt⟩)
  have third : (∑ e ∈ V \ Y, c x e) ≤ W * S := by
    refine long _ (sdiff_subset.trans (vu.trans ug)) ?_
    intro e he
    obtain ⟨hv,off⟩ := mem_sdiff.mp he
    exact le_of_not_gt fun lt => off (mem_filter.mpr ⟨hv,lt⟩)
  have fourth : (∑ e ∈ Y \ F, c x e) ≤ κ*(234*E)/ε * S := by
    have fail (e) (he : e ∈ Y \ F) : ε * c x e ≤ κ * S * SquareErrors.weight x e := by
      obtain ⟨hy,off⟩ := mem_sdiff.mp he
      exact le_of_not_gt fun lt => off (mem_filter.mpr ⟨hy,lt⟩)
    rw [div_mul_eq_mul_div, le_div_iff₀' hε]
    refine (SquareErrors.discard x _ (c x) (mul_nonneg hκ hs) fail).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE
      (by norm_num : (0:ℝ) ≤ 234)) (mul_nonneg hκ hs)).trans_eq (by ring)
  refine ⟨F,fg,?_,?_⟩
  · intro e he
    obtain ⟨hy,rate⟩ := mem_filter.mp he
    obtain ⟨hv,upper⟩ := mem_filter.mp hy
    obtain ⟨hu,lower⟩ := mem_filter.mp hv
    exact ⟨(mem_filter.mp hu).2,lower,upper,rate⟩
  · unfold cost
    linarith only [first,second,third,fourth,sum_sdiff (f := c x) ug,
      sum_sdiff (f := c x) vu,sum_sdiff (f := c x) yv,sum_sdiff (f := c x) fy,
      sum_sdiff (f := c x) fg]

variable {u : ℝ → State} {f : ℝ → Coeffs} {s H t θ η M A L α β δ : ℝ} {d : ℕ}

private theorem weight_cont (arc : Arc u f s H) (e : Order) :
    ContinuousOn (fun y => SquareErrors.weight (u y) e) (Set.Icc s H) := by
  have row (k) := (OutputMass.row_cont arc.regular k).norm
  exact ((((row (e.1-e.2)).mul (row e.2)).add
    ((row (e.1-e.2)).mul (row e.1))).add ((row e.2).mul (row e.1))).div_const _

private theorem nearby (arc : Arc u f s H) (ht : t ∈ Set.Ioo s H)
    {S : ℝ} {R : Finset Order} (hs : 0 < S) (pos : ∀ e ∈ G, 0 < c (u t) e)
    (eq : (∑ e ∈ G, c (u t) e) = S) (ok : ∀ e ∈ R, tests (u t) S N a b κ ε e) :
    ∀ᶠ y in 𝓝 t, (∀ e ∈ R, tests (u y) S N a b κ ε e) ∧
      (∀ F ⊆ G, (∑ e ∈ F, c (u y) e) < 2*S) := by
  have nb : Set.Icc s H ∈ 𝓝 t :=
    mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Set.Ioo_subset_Icc_self
  have pass : ∀ᶠ y in 𝓝 t, ∀ e ∈ R, tests (u y) S N a b κ ε e := by
    refine (eventually_all_finset R).mpr fun e he => ?_
    obtain ⟨n,lo,hi,rate⟩ := ok e he
    have left := ((weight_cont arc e).const_mul (κ*S)).continuousAt nb
    have right := ((RelayOpen.c_cont arc e).const_mul ε).continuousAt nb
    filter_upwards [left.tendsto.eventually_lt right.tendsto rate] with y hy
    exact ⟨n,lo,hi,hy⟩
  have positive : ∀ᶠ y in 𝓝 t, ∀ e ∈ G, 0 < c (u y) e :=
    (eventually_all_finset G).mpr fun e he =>
      (RelayOpen.c_cont arc e).continuousAt nb |>.tendsto.eventually_const_lt (pos e he)
  have total : ContinuousOn (fun y => ∑ e ∈ G, c (u y) e) (Set.Icc s H) :=
    continuousOn_finsetSum _ fun e _ => RelayOpen.c_cont arc e
  have limit : (∑ e ∈ G, c (u t) e) < 2*S := by linarith only [hs,eq]
  filter_upwards [pass,positive,(total.continuousAt nb).tendsto.eventually_lt_const limit]
    with y py posy cap
  exact ⟨py, fun _ sub =>
    (sum_le_sum_of_subset_of_nonneg sub (fun e he _ => (posy e he).le)).trans_lt cap⟩

/-- The sum S and the surviving graph R are fixed at t. Every date in
the resulting open interval permits every admissible list of removals.
The upper bound on subgraph sums also uses the fixed S. -/
theorem interval (arc : Arc u f s H) (ht : t ∈ Set.Ioo s H) (hm : 0 ≤ M)
    (orig : Kept (u t) (marked u s θ η M d t) G (10*K) α₀)
    (h0 : 0 < α₀) (hN : 0 ≤ N) (ha : 0 ≤ a) (hb : 0 < b)
    (hE : energy (u t) ≤ E) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (budget : cost K N a E (SquareLong.cost α₀ b) κ ε ≤ δ)
    (room : δ < 7/10) (share : β ≤ (1-10*δ/7)*α₀)
    (hA : 0 ≤ A) (hl : 0 ≤ L) (large : L < K - 4*A) (reserve : α ≤ (1-4*A/K)*β) :
    let S := ∑ e ∈ G, c (u t) e
    ∃ R ⊆ G, Retains (c (u t)) G R ∧
      7 * (∑ e ∈ G \ R, c (u t) e) ≤ 10 * (δ*S) ∧
      ∃ l r, t ∈ Set.Ioo l r ∧ Set.Ioo l r ⊆ Set.Ioo s H ∧ ∀ y ∈ Set.Ioo l r,
        Kept (u y) (marked u s θ η M d y) R K β ∧
        (∀ e ∈ R, tests (u y) S N a b κ ε e) ∧
        (∀ F ⊆ R, (∑ e ∈ F, c (u y) e) < 2*S) ∧
        ∀ B, Allowed (u y) A B →
          Kept (u y) (marked u s θ η M d y) (without R (signed B)) L α := by
  intro S
  have hs : 0 < S := (mul_nonneg h0.le (Z_nn _)).trans_lt orig.big
  have hk : 0 < K := by linarith only [hA,hl,large]
  have long : LongBound (u t) G b (SquareLong.cost α₀ b) :=
    fun _ sub cut => SquareLong.high orig sub h0 hb cut
  obtain ⟨F,fg,pass,loss⟩ := discard orig hk hN ha hE hκ hε long
  have cut := loss.trans (mul_le_mul_of_nonneg_right budget hs.le)
  obtain ⟨R,rf,keep,repair,l,r,hit,sub,stable⟩ :=
    SquareRepair.interval arc ht hm orig fg cut room share hA hl large reserve
  have near := nearby (R := R) arc ht hs orig.positive rfl (fun e he => pass e (rf he))
  have all := near.and (show ∀ᶠ y in 𝓝 t, y ∈ Set.Ioo l r from Ioo_mem_nhds hit.1 hit.2)
  obtain ⟨i,j,inside,ok⟩ := mem_nhds_iff_exists_Ioo_subset.mp all
  have rg := rf.trans fg
  refine ⟨R,rg,keep,repair.trans (mul_le_mul_of_nonneg_left cut (by norm_num)),
    i,j,inside,fun _ hy => sub (ok hy).2,?_⟩
  intro y hy
  obtain ⟨⟨good,cap⟩,mem⟩ := ok hy
  exact ⟨(stable y mem).1,good,fun F sub => cap F (sub.trans rg),(stable y mem).2⟩

end
end APulso.SquareScreen
