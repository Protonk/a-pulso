import APulso.LateLinear

/-! From a linear experiment on the vertical rows to a release within
a given budget. Shrinking just the vertical input preserves cancellation
of the leading amplitude and every ratio of readings. -/

namespace APulso.Slice.Late
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Filter Real
open scoped Topology
noncomputable section

variable {n m : ℕ} {f h : ℤ → ℂ} {g : Fin n → ℤ → ℂ} {B : ℝ}

/-- The price of a kick from rest is below B and fresh G exceeds
exp (-B). The readings are prescribed up to one common positive factor. -/
structure Record (B : ℝ) (t y : Fin m → ℝ) (x : State) : Prop where
  price : 3 * minusOne x.val < B
  floor : exp (-B) < observable x
  start : sineMode.signal x 0 = 0
  zero : sineMode.amplitude x = 0
  values : ∃ c : ℝ, 0 < c ∧ ∀ i, sineMode.center x (t i) = c * y i

theorem Record.action {x : State} {t y : Fin m → ℝ} (w : Record B t y x) {s : ℝ}
    (hs : 0 ≤ s) : flowAction x s < B := by
  have e := w.floor.trans_le (G_le_prefix _ (SlowMode.global_of_floor w.floor.le s hs))
  exact neg_lt_neg_iff.mp (exp_lt_exp.mp e)

theorem start (hf : Band f) (hg : Band h) : sineMode.signal (hf.pair hg) 0 = 0 := by
  simp [sineMode_signal,meanRow,Band.init,hg.zero]

def allowance (B : ℝ) := min B (1 - exp (-B))

theorem allowance_pos (p : 0 < B) : 0 < allowance B :=
  lt_min p (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos p)))

theorem wind_small (hf : Band f) (p : 0 < B) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 3 * minusOne (hf.scale r).shear.val < allowance B := by
  have lim : ∀ᶠ r : ℝ in 𝓝 0, 3 * (|r| * minusOne hf.shear.val) < allowance B :=
    (show Continuous (fun r => 3 * (|r| * minusOne hf.shear.val)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using allowance_pos p))
  filter_upwards [mem_nhdsWithin_of_mem_nhds lim] with r hr
  have eq : (hf.scale r).shear.val = r • hf.shear.val := by
    ext k i
    simp only [Band.shear,Band.line,Pi.smul_apply,PiLp.smul_apply]
    split_ifs <;> simp [PiLp.single_apply,Complex.real_smul]
  rw [eq]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((NegativeBound.state _).smul r).total
    (by norm_num : (0:ℝ) ≤ 3)) hr

theorem cargo_small (hf : Band f) (hg : Band h)
    (small : 3 * minusOne hf.shear.val < allowance B) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, 3 * minusOne (hf.pair (hg.scale c)).val < allowance B := by
  let v := hg.cargo
  have lim : ∀ᶠ c : ℝ in 𝓝 0,
      3 * (minusOne hf.shear.val + |c| * minusOne v.val) < allowance B :=
    (show Continuous (fun c => 3 * (minusOne hf.shear.val + |c| * minusOne v.val))
      by fun_prop).continuousAt.eventually (gt_mem_nhds (by simpa using small))
  filter_upwards [mem_nhdsWithin_of_mem_nhds lim] with c le
  have eq : (hg.scale c).cargo.val = c • v.val := by
    ext k i
    simp only [v,Band.cargo,Band.line,Pi.smul_apply,PiLp.smul_apply,Pi.add_apply,
      PiLp.add_apply]
    split_ifs <;> simp [PiLp.single_apply,Complex.real_smul]
  simp only [Band.pair,addKick,eq]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((NegativeBound.state hf.shear).add ((NegativeBound.state v).smul c)).total
    (by norm_num : (0:ℝ) ≤ 3)) le

theorem add_small (hf : Band f) (hg : ∀ i, Band (g i)) (b : Fin n → ℝ)
    (small : 3 * minusOne hf.shear.val < allowance B) :
    ∃ c : ℝ, 0 < c ∧ 3 * minusOne (hf.pair (Band.combine hg (c • b))).val < allowance B := by
  have pos : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c := self_mem_nhdsWithin
  obtain ⟨c,hc,le⟩ := (pos.and
    (cargo_small hf (Band.combine hg b) small)).exists
  have eq : (fun j => ∑ i, ((c • b) i : ℂ) * g i j) =
      fun j => (c:ℂ) * ∑ i, (b i : ℂ) * g i j := by
    funext j
    simp [Finset.mul_sum,mul_assoc]
  refine ⟨c,hc,?_⟩
  simp only [Band.pair,Band.cargo,eq]
  exact le

theorem realize (hf : Band f) (hg : ∀ i, Band (g i)) (b : Fin n → ℝ)
    (small : 3 * minusOne hf.shear.val < allowance B)
    (live : ∀ i, 0 < observable (hf.pair (hg i)))
    {t y : Fin m → ℝ} (ht : ∀ i, 0 ≤ t i)
    (kill : ∑ i, sineMode.amplitude (hf.pair (hg i)) * b i = 0)
    (read : ∀ l, ∑ i, sineMode.center (hf.pair (hg i)) (t l) * b i = y l) :
    ∃ a : Fin n → ℝ, Record B t y (hf.pair (Band.combine hg a)) := by
  obtain ⟨c,hc,le⟩ := add_small hf hg b small
  let x := hf.pair (Band.combine hg (c • b))
  have floor : exp (-B) < observable x := by
    apply lt_of_lt_of_le _ (terminal_floor x)
    linarith only [(lt_min_iff.mp le).2]
  have full := (exp_pos _).trans floor
  refine ⟨c • b,(lt_min_iff.mp le).1,floor,start _ _,?_,c,hc,fun l => ?_⟩
  · rw [Band.amplitude_combine hf hg _ live full,← mul_zero c,← kill,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ c _
  rw [Band.center_combine hf hg _ live full (ht l),← read l,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ c _

end
end APulso.Slice.Late
