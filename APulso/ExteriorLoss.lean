import APulso.FaceLoss

/-! Test the first Cartesian velocity of a swirl on two faces. The
profile is an additional hypothesis, independent of the existence of
a periodic flow with unbounded point speeds. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.TorusSeries
open Toromi.TorusExtraction TerminalRows Real Filter Set
open scoped Topology
noncomputable section

variable {a b h m s T : ℝ} {H : ℝ → ℝ} {u g : ℝ → State}
variable {V : ℝ → Fin 3 → Point → ℂ}

/-- At radius r, the tangential velocity is r^(-1-2h) H(τ/r²).
Only its first component is used. A constant amplitude can be
included in H. -/
def swirlX (H : ℝ → ℝ) (h τ x y : ℝ) : ℂ :=
  ((-y * (x^2 + y^2) ^ (-h - 1) * H (τ / (x^2 + y^2)) : ℝ) : ℂ)

private theorem face_difference (ha : 0 < a) (hh : 0 < h) (hm : 0 < m)
    (low : ∀ q ∈ Icc (0:ℝ) (1 / a^2), m ≤ H q)
    {τ x : ℝ} (ht : 0 < τ)
    (hx : x ∈ Icc (a * √τ) (3 / 2 * a * √τ)) :
    (a/2 * (4*a^2) ^ (-h-1) * m) * τ ^ (-h) / √τ ≤
      ‖swirlX H h τ x (a*√τ/2) - swirlX H h τ x 0‖ := by
  let y := a*√τ/2
  let r := x^2 + y^2
  have hp : 0 < y := by unfold y; positivity
  have hr : 0 < r := by unfold r; positivity
  have root := Real.sq_sqrt ht.le
  have small : a^2 * τ ≤ r := by
    have lo := pow_le_pow_left₀ (by positivity) hx.1 2
    rw [mul_pow,root] at lo
    exact lo.trans (le_add_of_nonneg_right (sq_nonneg y))
  have large : r ≤ 4*a^2*τ := by
    have hi := pow_le_pow_left₀ ((show 0 ≤ a*√τ by positivity).trans hx.1) hx.2 2
    rw [mul_pow,root] at hi
    have id : y^2 = a^2*τ/4 := by unfold y; rw [div_pow,mul_pow,root]; norm_num
    unfold r
    rw [id]
    linarith only [hi,show 0 ≤ a^2*τ by positivity]
  have profile := low (τ/r) ⟨by positivity,(div_le_div_iff₀ hr (sq_pos_of_pos ha)).mpr
    (by rw [one_mul,mul_comm]; exact small)⟩
  have scale := rpow_le_rpow_of_nonpos hr large (show -h-1 ≤ 0 by linarith)
  have norm : ‖swirlX H h τ x y - swirlX H h τ x 0‖ = y * r ^ (-h-1) * H (τ/r) := by
    have pos := hm.trans_le profile
    simp only [swirlX,neg_zero,zero_mul,Complex.ofReal_zero,sub_zero,Complex.norm_real,
      Real.norm_eq_abs,neg_mul,abs_neg]
    exact abs_of_pos (by change 0 < y * r ^ (-h-1) * H (τ/r); positivity)
  rw [norm]
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left scale hp.le) profile hm.le
    (by positivity))
  rw [Real.mul_rpow (by positivity) ht.le, Real.rpow_sub_one ht.ne']
  have hs := Real.sqrt_pos.mpr ht
  apply le_of_eq
  unfold y
  field_simp
  rw [root]

/-- A local velocity test on the two planes y = 0 and y = aρ/2.
All positions and times are in the paper's units. -/
def Exterior (V : ℝ → Fin 3 → Point → ℂ) (T a b h : ℝ) (H : ℝ → ℝ) : Prop :=
  ∀ᶠ t in 𝓝[<] T, let ρ := √(T-t)
    ∀ x ∈ Icc (a*ρ) (3/2*a*ρ), ∀ z ∈ Icc 0 (b*ρ), ∀ y ∈ ({0,a*ρ/2} : Set ℝ),
      V t 0 (point x y z) = swirlX H h (T-t) x y

/-- A fixed power excess in the swirl gives a diverging scaled slope.
No derivative bound on the profile is assumed. -/
theorem Exterior.scaled_slope (field : Exterior V T a b h H)
    (same : ∀ᶠ t in 𝓝[<] T, velocity (u t).val = V t)
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hm : 0 < m)
    (low : ∀ q ∈ Icc (0:ℝ) (1 / a^2), m ≤ H q) :
    Tendsto (fun t => √(T-t) * Brocot.slopeSize (u t)) (𝓝[<] T) atTop := by
  have dt : Tendsto (fun t => T-t) (𝓝[<] T) (𝓝[>] 0) := by
    have idt : Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using idt.const_sub T,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht using mem_Ioi.mpr (sub_pos.mpr (mem_Iio.mp ht))
  have grow : Tendsto (fun t => (a/2 * (4*a^2) ^ (-h-1) * m) * (T-t) ^ (-h))
      (𝓝[<] T) atTop :=
    ((tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hh)).comp dt).const_mul_atTop
      (by positivity)
  apply scaled_slope_of_face ha hb grow
  filter_upwards [field,self_mem_nhdsWithin,same] with t field ht eq
  intro x hx z hz
  rw [eq,field x hx z hz _ (Set.mem_insert_of_mem _ rfl),field x hx z hz _ (Set.mem_insert _ _)]
  exact face_difference ha hh hm low (sub_pos.mpr ht) hx

/-- Fix the start and the budget. Even deleting a changing list
of the largest rows cannot keep the scaled matched sum bounded. -/
theorem Exterior.matched_limsup (field : Exterior V T a b h H) (run : Run u g s T)
    (same : ∀ t ∈ Ico s T, velocity (u t).val = V t)
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hm : 0 < m)
    (low : ∀ q ∈ Icc (0:ℝ) (1 / a^2), m ≤ H q)
    {r : ℝ} (hr : r ∈ Ico s T) (D : ℝ → Finset Lattice) {L : ℝ}
    (budget : ∀ᶠ t in 𝓝[<] T, (D t).card * √(T-t) ≤ L) :
    limsup (fun t => ((√(T-t) *
      (matchedRate u g r t - ∑ p ∈ D t, matched u g r t p) : ℝ) : EReal)) (𝓝[<] T) = ⊤ :=
  matched_limsup_top_after_deletions run (field.scaled_slope (by
    filter_upwards [Ico_mem_nhdsLT run.lt] with t ht using same t ht) ha hb hh hm low) hr D budget

end
end APulso.CutFlow
