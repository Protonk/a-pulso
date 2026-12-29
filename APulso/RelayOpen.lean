import APulso.RelayPositive
import APulso.RelayVertices

/-! The fixed finite family of current splits left by pruning persists
on a common open interval. Each comparison uses the same three places
as at the date when the family was selected. -/

namespace APulso.RelayOpen
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime RelayOrders RelayRoots RelayPositive
open RelayVertices RelayMarks Set Filter Topology
open scoped Classical InnerProductSpace
noncomputable section

variable {u : ℝ → State} {f : ℝ → Coeffs} {s b t θ η M K α : ℝ} {d : ℕ}

private theorem mode (v : State) {n : ℕ} (hn : n ≤ 3) (k : Lattice) :
    lowerOperator (3-n) (hilbert3 v) k = length k ^ n • v.val k := by
  change (length k ^ (3-n))⁻¹ • (length k ^ 3 • v.val k) = _
  by_cases hk : k = 0
  · simp [hk, v.property.1.1]
  have nz := (zero_lt_one.trans_le (frequency_gap hk)).ne'
  rw [smul_smul, show length k ^ 3 = length k ^ (3-n) * length k ^ n by
    rw [← pow_add, Nat.sub_add_cancel hn], inv_mul_cancel_left₀ (pow_ne_zero _ nz)]

/-- Pair the unweighted velocity with a continuous multiplier of
its H³ representative. This handles both X and Z, including k=0. -/
theorem moment_cont (arc : Arc u f s b) {n : ℕ} (hn : n ≤ 3) :
    ContinuousOn (fun r => ∑' k, length k ^ n * ‖(u r).val k‖ ^ 2) (Icc s b) := by
  have left := PeriodicL2.unweight.continuous.comp_continuousOn arc.regular
  have right := (lowerOperator (3-n)).continuous.comp_continuousOn arc.regular
  apply (Complex.continuous_re.comp_continuousOn (left.inner (𝕜 := ℂ) right)).congr
  intro r _
  change _ = (∑' k, inner ℂ (PeriodicL2.unweight (hilbert3 (u r)) k)
    (lowerOperator (3-n) (hilbert3 (u r)) k)).re
  rw [Complex.re_tsum (lp.summable_inner ..)]
  apply tsum_congr
  intro k
  have eq := PeriodicL2.unweight_modes (E := hilbert3 (u r)) (u r).property.1.1
    (fun _ => rfl) k
  rw [eq, mode _ hn, ← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul]
  exact congrArg (length k ^ n * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) ((u r).val k)).symm

theorem X_cont (arc : Arc u f s b) : ContinuousOn (fun r => X (u r)) (Icc s b) := by
  simpa only [pow_one, X] using moment_cont arc (by decide : 1 ≤ 3)

theorem Z_cont (arc : Arc u f s b) : ContinuousOn (fun r => Z (u r)) (Icc s b) :=
  moment_cont arc le_rfl

/-- Both ordered interactions and the receiving row vary in time. -/
theorem c_cont (arc : Arc u f s b) (e : Order) :
    ContinuousOn (fun r => c (u r) e) (Icc s b) := by
  let get := (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 e.1).comp PeriodicL2.unweight
  have row : ContinuousOn (fun r => (u r).val e.1) (Icc s b) := by
    apply (get.continuous.comp_continuousOn arc.regular).congr
    intro r _
    exact (PeriodicL2.unweight_modes (E := hilbert3 (u r))
      (u r).property.1.1 (fun _ => rfl) e.1).symm
  have term (q : Lattice) := Complex.continuous_re.comp_continuousOn
    (row.inner (𝕜 := ℂ) (FourierProducts.incoming_cont arc e.1 q))
  exact continuousOn_const.mul ((term e.2).add (term (e.1-e.2)))

private theorem marked_near (arc : Arc u f s b) (ht : t ∈ Ioo s b) (hM : 0 ≤ M)
    {k : Lattice} (mem : k ∈ marked u s θ η M d t) :
    ∀ᶠ r in 𝓝 t, k ∈ marked u s θ η M d r := by
  obtain ⟨A, op, eq⟩ := isOpen_induced_iff.mp (marked_open arc hM θ η d k)
  have iff (r) (hr : r ∈ Icc s b) : r ∈ A ↔ k ∈ marked u s θ η M d r :=
    Set.ext_iff.mp eq (⟨r,hr⟩ : Icc s b)
  have start := (iff t (Ioo_subset_Icc_self ht)).mpr mem
  filter_upwards [op.mem_nhds start, Ioo_mem_nhds ht.1 ht.2] with r hr ir
  exact (iff r (Ioo_subset_Icc_self ir)).mp hr

private theorem local_near (arc : Arc u f s b) (ht : t ∈ Ioo s b)
    (G : Finset Order) (e : Order)
    (strict : ∀ v, inc e v →
      K * (1 + X (u t)) * longest e * c (u t) e < RelayPeel.total inc (c (u t)) G v) :
    ∀ᶠ r in 𝓝 t, ∀ v, inc e v →
      K * (1 + X (u r)) * longest e * c (u r) e < RelayPeel.total inc (c (u r)) G v := by
  let V : Finset (Bool × Lattice) := {(true,e.1), (false,e.2), (false,e.1-e.2)}
  have hits (v) : inc e v ↔ v ∈ V := by
    rcases v with ⟨tag,k⟩
    cases tag <;> simp [inc,V,eq_comm]
  simp_rw [hits] at strict ⊢
  refine (eventually_all_finset V).mpr fun v hv => ?_
  have nb : Icc s b ∈ 𝓝 t := mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self
  have left : ContinuousOn (fun r => K * (1 + X (u r)) * longest e * c (u r) e) (Icc s b) :=
    ((continuousOn_const.mul (continuousOn_const.add (X_cont arc))).mul
      continuousOn_const).mul (c_cont arc e)
  have right : ContinuousOn (fun r => RelayPeel.total inc (c (u r)) G v) (Icc s b) :=
    continuousOn_finsetSum _ fun a _ => c_cont arc a
  exact (left.continuousAt nb).tendsto.eventually_lt (right.continuousAt nb).tendsto (strict v hv)

/-- Keep G fixed on a neighborhood of the pruning date. All three keys
stay marked, all combined components stay positive and every local and
aggregate inequality stays strict. -/
theorem interval (arc : Arc u f s b) (ht : t ∈ Ioo s b) (hM : 0 ≤ M)
    (G : Finset Order) (orient : Oriented G)
    (mem : ∀ e ∈ G, e.1 ∈ marked u s θ η M d t ∧ e.2 ∈ marked u s θ η M d t ∧
      e.1-e.2 ∈ marked u s θ η M d t)
    (pos : ∀ e ∈ G, 0 < c (u t) e)
    (large : α * Z (u t) < ∑ e ∈ G, c (u t) e)
    (strict : ∀ e ∈ G, ∀ v, inc e v →
      K * (1 + X (u t)) * longest e * c (u t) e < RelayPeel.total inc (c (u t)) G v) :
    ∃ l r, t ∈ Ioo l r ∧ Ioo l r ⊆ Ioo s b ∧ ∀ y ∈ Ioo l r,
      Oriented G ∧
      (∀ e ∈ G, e.1 ∈ marked u s θ η M d y ∧ e.2 ∈ marked u s θ η M d y ∧
        e.1-e.2 ∈ marked u s θ η M d y) ∧
      (∀ e ∈ G, 0 < c (u y) e) ∧
      α * Z (u y) < (∑ e ∈ G, c (u y) e) ∧
      ∀ e ∈ G, ∀ v, inc e v →
        K * (1 + X (u y)) * longest e * c (u y) e < RelayPeel.total inc (c (u y)) G v := by
  have nb : Icc s b ∈ 𝓝 t := mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self
  have keys : ∀ᶠ y in 𝓝 t, ∀ e ∈ G, e.1 ∈ marked u s θ η M d y ∧
      e.2 ∈ marked u s θ η M d y ∧ e.1-e.2 ∈ marked u s θ η M d y := by
    refine (eventually_all_finset G).mpr fun e he => ?_
    obtain ⟨a,b,c⟩ := mem e he
    exact (marked_near arc ht hM a).and ((marked_near arc ht hM b).and (marked_near arc ht hM c))
  have positive : ∀ᶠ y in 𝓝 t, ∀ e ∈ G, 0 < c (u y) e :=
    (eventually_all_finset G).mpr fun e he =>
      (c_cont arc e).continuousAt nb |>.tendsto.eventually_const_lt (pos e he)
  have sum : ContinuousOn (fun y => ∑ e ∈ G, c (u y) e) (Icc s b) :=
    continuousOn_finsetSum _ fun e _ => c_cont arc e
  have big := ((continuousOn_const (c := α)).mul (Z_cont arc)).continuousAt nb
    |>.tendsto.eventually_lt (sum.continuousAt nb).tendsto large
  have keep : ∀ᶠ y in 𝓝 t, ∀ e ∈ G, ∀ v, inc e v →
      K * (1 + X (u y)) * longest e * c (u y) e < RelayPeel.total inc (c (u y)) G v :=
    (eventually_all_finset G).mpr fun e he => local_near arc ht G e (strict e he)
  have all := (keys.and (positive.and (big.and keep))).and
    (show ∀ᶠ y in 𝓝 t, y ∈ Ioo s b from Ioo_mem_nhds ht.1 ht.2)
  obtain ⟨l,r,hit,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp all
  exact ⟨l,r,hit,fun _ h => (sub h).2,fun _ h => ⟨orient,(sub h).1⟩⟩

end
end APulso.RelayOpen
