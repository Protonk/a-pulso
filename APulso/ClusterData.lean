import APulso.ClusterPacket
import APulso.ClusterLimit
import APulso.ClusterMatrix
import APulso.SliceSupport

/-! Add finitely many pairs of short waves to a fixed unit-scale
experiment. The correction cancels any finite list of initial time
derivatives, and can be arbitrarily cheap in inverse-frequency mass. -/

namespace APulso.Slice
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set Filter
open scoped Topology
noncomputable section

variable {m L : ℕ} {b H : ℝ}

/-- Keep this field fixed while increasing the number of tests. -/
def reference (b : ℝ) (c : ℂ) : State :=
  addKick (wind one_pos (2*b)) (basePacket c)

theorem tone_pos (hL : 2 ≤ L) (i : Option (Fin m)) : 0 < tone L i := by
  cases i with
  | none => exact one_pos
  | some i => exact Nat.mul_pos (Nat.succ_pos i.val) (by omega)

def launch (hL : 2 ≤ L) (b : ℝ) (a : Option (Fin m) → ℂ) : State :=
  addKick (stream (tone_pos (m := m) hL) b 0) (packet L a)

theorem launch_gap (hL : 2 ≤ L) (b : ℝ) (a : Option (Fin m) → ℂ) :
    Vertical ((launch hL b a).val - (stream (tone_pos (m := m) hL) b 0).val) := by
  rw [launch,addKick,add_sub_cancel_left]
  exact packet_vertical _ _

theorem launch_row (hL : 2 ≤ L) (b : ℝ) (a : Option (Fin m) → ℂ) (j : ℤ) :
    (launch hL b a).val (key 1 1 j) 2 = ∑ i, if j = (tone L i : ℤ) then a i else 0 := by
  simp only [launch,addKick,Pi.add_apply,PiLp.add_apply,stream_flat,zero_add,packet_row]

private theorem stream_gap (hL : 2 ≤ L) (b : ℝ) (m : ℕ) :
    minusOne ((stream (tone_pos (m := m) hL) b 0).val - (wind one_pos (2*b)).val)
      ≤ m * (2*|b|/L) := by
  let f (i : Fin m) := wind (tone_pos hL (some i)) (2*b)
  have split : (stream (tone_pos (m := m) hL) b 0).val =
      (wind one_pos (2*b)).val + (sumState f Finset.univ).val := by
    simp only [stream,sumState_val,Fintype.sum_option,breeze_zero]
    rfl
  rw [split,add_sub_cancel_left]
  refine (sumState_size f Finset.univ).trans ?_
  calc
    _ ≤ ∑ _ : Fin m, 2*|b|/L := by
      apply Finset.sum_le_sum
      intro i _
      unfold f
      rw [wind, Wave.cosine_size, horizontal_length, horizontal_norm,
        mul_one, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_comm, ← div_eq_mul_inv]
      apply div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (by omega))
      exact Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (Nat.succ_pos i.val))
    _ = _ := by simp

theorem launch_distance (hL : 2 ≤ L) (b : ℝ) (a : Option (Fin m) → ℂ)
    {B : ℝ} (cap : ∀ i, ‖a (some i)‖ ≤ B) :
    minusOne ((launch hL b a).val - (reference b (a none)).val)
      ≤ (m * (2*|b| + 2*B)) / L := by
  let w := stream (tone_pos (m := m) hL) b 0
  have s := (NegativeBound.state (stateDifference w (wind one_pos (2*b)))).mono
    (stream_gap hL b m)
  have p := (NegativeBound.state (stateDifference (packet L a) (basePacket (a none)))).mono
    (packet_gap L a hL cap)
  rw [launch,reference,addKick,addKick,add_sub_add_comm]
  exact (s.add p).total.trans_eq (by ring)

/-- Row i tests the actual derivative of order i+1. -/
def Cancelled (L : ℕ) (b : ℝ) (a : Option (Fin m) → ℂ) : Prop :=
  ∀ i : Fin m, ∑ j, Cluster.entry b L i j * a j = 0

/-- For each finite test, the fields passing it accumulate at the
same base field. The equations solved at finite L are exact. -/
theorem cancel_near (hb : b ≠ 0) (c : ℂ) (m : ℕ) {δ : ℝ} (tol : 0 < δ) :
    ∃ (L : ℕ) (hL : 2 ≤ L) (a : Option (Fin m) → ℂ),
      a none = c ∧ Cancelled L b a ∧
      minusOne ((launch hL b a).val - (reference b c).val) < δ := by
  obtain ⟨x,B,_,solve⟩ := Cluster.cancel (m := m) hb c (Cluster.entry b)
    (fun i j => Cluster.entry_limit b i (some j)) (fun i => Cluster.entry_limit b i none)
  have decay : Tendsto (fun L : ℕ => (m * (2*|b| + 2*B)) / (L:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨L,⟨bound,cancel⟩,hL,close⟩ :=
    (solve.and ((eventually_ge_atTop 2).and (decay.eventually_lt_const tol))).exists
  let a : Option (Fin m) → ℂ := fun j => Option.elim j c (x L)
  refine ⟨L,hL,a,rfl,fun i => ?_,(launch_distance hL b a bound).trans_lt close⟩
  rw [Fintype.sum_option]
  exact cancel i

theorem launch_system {u : ℝ → State} {a : Option (Fin m) → ℂ} {hL : 2 ≤ L}
    (hu : Arc u (fun _ => 0) 0 H) (init : u 0 = launch hL b a) :
    Cluster (rows 1 1 u) m L b H := by
  have p := strip 1 (tone_pos (m := m) hL) hu (b := b)
    (by rw [init]; exact launch_gap _ _ _)
  refine ⟨p.cont,fun j t ht => ?_⟩
  simpa only [Nat.cast_one,one_pow,Complex.ofReal_one,mul_one] using p.law j t ht

theorem launch_only {u : ℝ → State} {a : Option (Fin m) → ℂ} {hL : 2 ≤ L}
    (hu : Arc u (fun _ => 0) 0 H) (init : u 0 = launch hL b a) {t : ℝ} (ht : t ∈ Icc 0 H) :
    Only 1 (u t) := by
  apply only_of_strips (tone_pos (m := m) hL) hu (b := b) _ _ ht
  · rw [init]
    exact launch_gap _ _ _
  · intro k ne j
    simp only [rows,init,launch,addKick,Pi.add_apply,PiLp.add_apply,stream_flat,
      packet_other L a k ne j,zero_add]

theorem Cancelled.quiet {u : ℝ → State} {a : Option (Fin m) → ℂ} {hL : 2 ≤ L}
    (done : Cancelled L b a) (hu : Arc u (fun _ => 0) 0 H) (init : u 0 = launch hL b a)
    (live : 0 < H) : ∀ l ≤ m, jet l (rows 1 1 u 0) 0 = 0 := by
  have start (j : ℤ) : rows 1 1 u j 0 = ∑ i, if j = (tone L i : ℤ) then a i else 0 := by
    rw [rows,init,launch_row]
  rintro (_|n) le
  · rw [jet,start]
    exact Finset.sum_eq_zero fun i _ =>
      if_neg (ne_of_lt (Int.natCast_pos.mpr (tone_pos hL i)))
  let i : Fin m := ⟨n,le⟩
  have eq := (launch_system hu init).jet_entry live start i
  rw [done i] at eq
  have nz : (L:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (div_eq_zero_iff.mp eq).resolve_right (pow_ne_zero _ nz)

end
end APulso.Slice
