import APulso.Carrier
import APulso.Excursion
import APulso.Vertical

/-! The x-frequency one rows in the replay transverse to the kick.
All vertical input and feedback at these keys are accounted for. -/

namespace APulso.Nine
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set Complex
open scoped InnerProductSpace
noncomputable section

def key (m : ℤ) : Lattice := (1,m,0)

def row (u : State) (m : ℤ) : ℂ := u.val (key m) 2

def direction (m : ℤ) : ℂ := if m = 1 ∨ m = -1 then -I else 0

/-- Vertical excess per unit signed kick. There is no horizontal
contribution at the keys being read. -/
def change (v : ℝ → State) (a : ℝ → ℝ) (ε : ℝ) (m : ℤ) (t : ℝ) : ℂ :=
  (row (v t) m - row (ux a t) m) / ε

def input (a : ℝ → ℝ) (s x : ℝ) : ℝ := Real.exp (-(x-s)) * a x / 4

def feed (z : ℤ → ℝ → ℂ) (ε s : ℝ) (m : ℤ) (x : ℝ) : ℂ :=
  -I * ((speed ε s x : ℂ)/2) * (z (m-1) x + z (m+1) x)

theorem x_vertical (a : ℝ → ℝ) (t : ℝ) : Vertical (ux a t).val := by
  constructor
  · intro k hk
    apply Wave.rows_off
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> intro h <;> subst k <;> exact hk rfl
  · intro k
    simp only [ux, Wave.cosine, Wave.harmonic, Wave.rows]
    split_ifs <;> simp [xMode]
  · intro k
    simp only [ux, Wave.cosine, Wave.harmonic, Wave.rows]
    split_ifs <;> simp [xMode]

private theorem transport (b : ℝ) (y : Coeffs) (m : ℤ) :
    bilinear (kick b).val y (key m) 2 =
      -I * ((b:ℂ)/2) * (y (key (m-1)) 2 + y (key (m+1)) 2) := by
  have off (p : Lattice) (hp : p ∉ ({hMode.k, -hMode.k} : Finset Lattice)) :
      advectTerm (kick b).val y (key m) p = 0 := by
    simp [advectTerm, kick, Wave.cosine, Wave.harmonic, Wave.rows_off _ _ hp]
  have neg : (kick b).val (-hMode.k) = ((b:ℂ)/2) • hMode.v := by
    simp [kick, Wave.cosine, Wave.harmonic, Wave.rows_neg]
  have pos : (kick b).val hMode.k = ((b:ℂ)/2) • hMode.v := Wave.rows_pos hMode ((b:ℂ)/2)
  have dot (n : ℤ) : inner ℂ (freq (key n)) hMode.v = 1 := by
    simp [key, hMode, freq, PiLp.inner_apply, Fin.sum_univ_three]
  have proj (z : CVec) : projection (key m) z 2 = z 2 := by
    simp [projection, freq, key]
  rw [bilinear, proj, tsum_eq_sum off, Finset.sum_pair hMode.ne_neg]
  simp only [advectTerm, pos, neg, inner_smul_right,
    show key m - hMode.k = key (m-1) by ext <;> simp [key,hMode],
    show key m - -hMode.k = key (m+1) by ext <;> simp [key,hMode],
    dot, mul_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add]

private theorem x_row (a : ℝ → ℝ) (t : ℝ) (m : ℤ) :
    row (ux a t) m = if m = 0 then (a t:ℂ)/2 else 0 := by
  by_cases h : m = 0
  · subst m
    simp [row, ux, Wave.cosine, Wave.harmonic, Wave.rows, key, xMode]
  · have off : key m ∉ ({xMode.k,-xMode.k} : Finset Lattice) := by
      simp [key,xMode,h]
    simp only [row,ux,Wave.cosine,Wave.harmonic,Wave.rows_off _ _ off,if_neg h]
    rfl

private theorem x_source (a : ℝ → ℝ) (t : ℝ) (m : ℤ) :
    -I * (row (ux a t) (m-1) + row (ux a t) (m+1)) =
      (a t:ℂ)/2 * direction m := by
  rw [x_row, x_row, direction]
  by_cases p : m = 1
  · subst m; norm_num; ring
  by_cases n : m = -1
  · subst m; norm_num; ring
  rw [if_neg (by omega : m-1 ≠ 0), if_neg (by omega : m+1 ≠ 0), if_neg (by tauto)]
  ring

/-- The forced field has exactly the horizontal shear of the kick. -/
theorem vertical_replay {a g : ℝ → ℝ} {s H ε : ℝ} {v : ℝ → State}
    (hv : Arc v (fun x => (ux g x).val) s H) (jump : v s = addKick (ux a s) (kick ε)) :
    ∀ t ∈ Icc s H, Vertical ((v t).val - (carrier ε s t).val) := by
  apply hv.vertical_difference (carrier_arc ε s H) (fun t _ => kick_plane _)
  · exact fun x _ => (x_vertical _ x).sub Vertical.zero
  · rw [jump, carrier_start, addKick, add_sub_cancel_right]
    exact x_vertical _ _

private theorem field_row {v : ℝ → State} {ε s t : ℝ} (a : ℝ → ℝ)
    (vert : Vertical ((v t).val - (carrier ε s t).val)) (ne : ε ≠ 0) (m : ℤ) :
    (vectorField 1 (v t).val (key m) 2 - vectorField 1 (ux a t).val (key m) 2) / ε =
      (-(length (key m))^2) • change v a ε m t + input a s t • direction m +
        feed (change v a ε) ε s m t := by
  have adv := vert.nonlinear_eq (kick_plane (speed ε s t))
  rw [carrier, kick, Wave.cosine_bilinear, sub_zero] at adv
  have tr := transport (speed ε s t) ((v t).val - (carrier ε s t).val) m
  simp only [Pi.sub_apply, PiLp.sub_apply, carrier, kick_flat, sub_zero] at tr
  rw [vectorField, vectorField, adv, show bilinear (ux a t).val (ux a t).val = 0 from
    Wave.cosine_bilinear _ _]
  simp only [Pi.zero_apply, add_zero, one_smul, PeriodicStability.laplacian, PiLp.add_apply,
    PiLp.smul_apply, Complex.real_smul]
  unfold kick at tr
  rw [tr]
  have nz : (ε : ℂ) ≠ 0 := by exact_mod_cast ne
  simp only [change, input, feed, speed, row, ofReal_mul, ofReal_div, ofReal_ofNat]
  have source := x_source a t m
  unfold row at source
  field_simp
  linear_combination 4 * (ε:ℂ) * (Real.exp (-(t-s)):ℂ) * source

/-- Every row (1,m,0) has diagonal heat damping and two neighbors.
The prescribed input reaches exactly the two rows m = ±1. -/
theorem change_law {u : ℝ → State} {a g : ℝ → ℝ} {ε s H : ℝ}
    (base : Arc (ux a) (fun x => (ux g x).val) s H)
    (hu : Arc u (fun x => (ux g x).val) s H)
    (jump : u s = addKick (ux a s) (kick ε)) (ne : ε ≠ 0)
    (m : ℤ) (t : ℝ) (ht : t ∈ Ico s H) :
    HasDerivWithinAt (change u a ε m)
      ((-(length (key m))^2) • change u a ε m t + input a s t • direction m +
        feed (change u a ε) ε s m t) (Ici t) t := by
  let read := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) 2
  have d := read.hasFDerivAt.comp_hasDerivWithinAt t (base.difference_equation hu ht (key m))
  rw [← field_row a (vertical_replay hu jump t ⟨ht.1,ht.2.le⟩) ne m]
  exact d.div_const (ε:ℂ)

end
end APulso.Nine
