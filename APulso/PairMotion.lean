import APulso.ReceiptCoast
import APulso.Approximation

/-! Change a single conjugate pair in any admissible direction. The
surviving rates are affine in the step, even for a previously empty pair. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime
open scoped InnerProductSpace
noncomputable section

def pairPart (k : Lattice) (f : Coeffs) : Coeffs :=
  fun p => if p ∈ (Rows.pair k).keys then f p else 0

def pairStep (k : Lattice) {f : Coeffs} (hf : admissible f) : State := by
  refine ⟨pairPart k f, ?_, ?_⟩
  · let w (p : Lattice) := if p ∈ (Rows.pair k).keys then (1 : ℝ) else 0
    have even (p : Lattice) : w (-p) = w p := by simp [w, Rows.paired]
    unfold pairPart
    simpa [w,ite_smul] using MildState.even_weight w even hf
  · apply summable_of_ne_finset_zero (s := (Rows.pair k).keys)
    intro p hp
    simp [profile,pairPart,hp]

/-- The part of the change of the surviving rate at q due to ±k.
Both input slots move. We never count the changing pair as an observer. -/
def effect (u : State) (k : Lattice) (f : Coeffs) (q : Lattice) : ℝ :=
  if q ∈ (Rows.pair k).keys then 0 else
    (inner ℂ (u.val q) (bilinear (pairPart k f) u.val q + bilinear u.val (pairPart k f) q)).re

private theorem freq_diff (k p : Lattice) : freq (k-p) = freq k - freq p := by
  ext i
  fin_cases i <;> simp [freq]

private theorem perp (k p : Lattice) {f : Coeffs} (hf : admissible f) :
    inner ℂ (freq k) (pairPart k f p) = 0 := by
  unfold pairPart
  split
  · rename_i h
    simp only [Rows.pair, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact hf.2.2 _
    · have hneg : freq (-k) = -freq k := by ext i; fin_cases i <;> simp [freq]
      simpa only [hneg, inner_neg_left, neg_eq_zero] using hf.2.2 (-k)
  · exact inner_zero_right _

private theorem self_zero (k q : Lattice) {f : Coeffs} (hf : admissible f) :
    bilinear (pairPart k f) (pairPart k f) q = 0 := by
  have z (p : Lattice) : advectTerm (pairPart k f) (pairPart k f) q p = 0 := by
    by_cases h : q-p ∈ (Rows.pair k).keys
    · simp only [Rows.pair, Finset.mem_insert, Finset.mem_singleton] at h
      have hneg : freq (-k) = -freq k := by ext i; fin_cases i <;> simp [freq]
      rcases h with e|e <;> simp [advectTerm,e,hneg,perp k p hf]
    · simp [advectTerm,pairPart,h]
  simp [bilinear,z,projection]

theorem input_unchanged (u : State) (k : Lattice) {f : Coeffs} (hf : admissible f) :
    bilinear (pairPart k f) u.val k = 0 ∧ bilinear u.val (pairPart k f) k = 0 := by
  have l (p : Lattice) : advectTerm (pairPart k f) u.val k p = 0 := by
    rw [advectTerm, freq_diff, inner_sub_left, perp k p hf,
      show inner ℂ (freq p) (pairPart k f p) = 0 from (pairStep k hf).property.1.2.2 p]
    simp
  have r (p : Lattice) : advectTerm u.val (pairPart k f) k p = 0 := by
    by_cases h : k-p ∈ (Rows.pair k).keys
    · simp only [Rows.pair, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with e|e
      · have hp : p = 0 := by simpa using e
        simp [advectTerm,hp,u.property.1.1]
      · have eq : freq k - freq p = -freq k := by
          rw [← freq_diff,e]; ext i; fin_cases i <;> simp [freq]
        have d := congrArg (fun v => inner ℂ v (u.val p)) eq
        simp only [inner_sub_left, u.property.1.2.2, sub_zero, inner_neg_left] at d
        have z : inner ℂ (freq k) (u.val p) = 0 := self_eq_neg.mp d
        simp [advectTerm,freq_diff,inner_sub_left,z,u.property.1.2.2]
    · simp [advectTerm,pairPart,h]
  simp [bilinear,l,r,projection]

private theorem shifted (u : State) (k : Lattice) {f : Coeffs} (hf : admissible f)
    (q : Lattice) :
    let v := addKick u (pairStep k hf)
    bilinear v.val v.val q - bilinear u.val u.val q =
      bilinear (pairPart k f) u.val q + bilinear u.val (pairPart k f) q := by
  have conv (x y : State) : converges x.val y.val :=
    convolution_converges (lower_order x.property.1.1 (by decide : 0 ≤ 5) x.property.2)
      (lower_order y.property.1.1 (by decide : 1 ≤ 5) y.property.2)
  let a := pairStep k hf
  have e := subtract_vector_fields u.val a.val (conv u u) (conv u a) (conv a u) (conv a a) q
  rw [show bilinear a.val a.val q = 0 from self_zero k q hf,add_zero,
    add_comm (bilinear u.val a.val q)] at e
  exact e

theorem effect_change (u : State) (k : Lattice) {f : Coeffs} (hf : admissible f)
    {q : Lattice} (hq : q ∉ (Rows.pair k).keys) :
    gain (addKick u (pairStep k hf)) q - gain u q = effect u k f q := by
  have eq : (addKick u (pairStep k hf)).val q = u.val q := by
    change u.val q + pairPart k f q = _
    simp [pairPart,hq]
  rw [gain,gain,rowWork,rowWork,eq,sub_sub_sub_cancel_right,
    ← Complex.sub_re,← inner_sub_right,shifted u k hf,effect,if_neg hq]

theorem effect_sum (u : State) (k : Lattice) {f : Coeffs} (hf : admissible f) :
    HasSum (effect u k f) (-2 * (inner ℂ (f k) (bilinear u.val u.val k)).re) := by
  let v := addKick u (pairStep k hf)
  have eq : omitRows (Rows.pair k) v = omitRows (Rows.pair k) u := by
    apply Subtype.ext
    funext q
    rw [omitRows_apply,omitRows_apply]
    by_cases h : q ∈ (Rows.pair k).keys
    · rw [if_pos h,if_pos h]
    · change (if _ then 0 else u.val q + pairPart k f q) = _
      simp [pairPart,h]
  have b : bilinear v.val v.val k = bilinear u.val u.val k := by
    have h := shifted u k hf k
    dsimp only at h
    rw [(input_unchanged u k hf).1,(input_unchanged u k hf).2,zero_add] at h
    exact sub_eq_zero.mp h
  have vk : v.val k = u.val k + f k := by
    change u.val k + pairPart k f k = _
    simp [pairPart,Rows.pair]
  have h := (outsideReceipt_sum (Rows.pair k) u).sub (outsideReceipt_sum (Rows.pair k) v)
  rw [pair_sum,pair_sum,show 2 * rowWork u k - 2 * rowWork v k =
    -2 * (inner ℂ (f k) (bilinear u.val u.val k)).re by
      rw [rowWork,rowWork,b,vk,inner_add_left,Complex.add_re]; ring] at h
  refine h.congr_fun ?_
  intro q
  by_cases hq : q ∈ (Rows.pair k).keys
  · simp [effect,outsideReceipt,hq]
  · have hq' : gain v q - gain u q = effect u k f q := effect_change u k hf hq
    simp only [← rate_change _ _ hq,eq,← hq']
    ring

theorem effect_scale (u : State) (k : Lattice) (f : Coeffs) (t : ℝ) (q : Lattice) :
    effect u k (t • f) q = t * effect u k f q := by
  let a := pairPart k f
  have e : pairPart k (t • f) = t • a := by
    funext p
    simp [a,pairPart,Pi.smul_apply,smul_ite]
  have l (p : Lattice) : advectTerm (t • a) u.val q p = t • advectTerm a u.val q p := by
    simp only [advectTerm,Pi.smul_apply,← Complex.coe_smul,inner_smul_right,smul_smul]
    rw [mul_left_comm]
  have r (p : Lattice) : advectTerm u.val (t • a) q p = t • advectTerm u.val a q p := by
    simp only [advectTerm,Pi.smul_apply]
    rw [smul_comm]
  have proj (x : CVec) : projection q (t • x) = t • projection q x := by
    simp only [projection, ← Complex.coe_smul, inner_smul_right, smul_sub, smul_smul,
      mul_div_assoc]
  unfold effect
  split
  · rw [mul_zero]
  · rw [e]
    simp only [bilinear,l,r,tsum_const_smul'',proj,← smul_add]
    rw [← Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul]

/-- An exact change of rate for any step, without advancing the other rows. -/
theorem effect_step (u : State) (k : Lattice) {f : Coeffs} (hf : admissible f)
    {q : Lattice} (hq : q ∉ (Rows.pair k).keys) (t : ℝ) :
    gain (addKick u (rescale (pairStep k hf) t)) q - gain u q = t * effect u k f q := by
  have legal : admissible (t • f) := MildState.even_weight (fun _ => t) (fun _ => rfl) hf
  have eq : rescale (pairStep k hf) t = pairStep k legal := by
    apply Subtype.ext
    change t • pairPart k f = pairPart k (t • f)
    funext p
    simp [pairPart,smul_ite]
  rw [eq,effect_change u k legal hq,effect_scale]

theorem effect_presence (u : State) (k q : Lattice) :
    effect u k u.val q = -outsideReceipt (Rows.pair k) u q := by
  by_cases h : q ∈ (Rows.pair k).keys
  · simp [effect,outsideReceipt,h]
  have neg : admissible ((-1:ℝ) • u.val) := (rescale u (-1)).property.1
  have eq : addKick u (pairStep k neg) = omitRows (Rows.pair k) u := by
    apply Subtype.ext
    funext p
    change u.val p + pairPart k ((-1:ℝ) • u.val) p = _
    rw [omitRows_apply]
    by_cases hp : p ∈ (Rows.pair k).keys <;> simp [pairPart,hp]
  have e := effect_change u k neg h
  rw [eq,rate_change _ _ h,effect_scale] at e
  linarith

end
end APulso.Brocot
