import APulso.LineRun
import APulso.LineDemand

/-! Give the links the sign of the actual discrepancy. Above the
path threshold even the set of run endpoints escapes every
prescribed quadratic count. -/

namespace APulso.LinePath
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Filter Finset LineMatch LineLink LineScale
open LineDefect (cut)
open scoped Topology Classical
noncomputable section

variable {u g : ℝ → State} {s T ε C : ℝ} {h : ℕ} {k : Lattice}

private theorem mirror {P : Finset Lattice} {p : Lattice} (hp : p ∈ cut k P) :
    k-p ∈ cut k P := by
  rcases mem_union.mp hp with a|b
  · exact mem_union_right _ (mem_image_of_mem _ a)
  obtain ⟨q,hq,rfl⟩ := mem_image.mp b
  rw [sub_sub_cancel]
  exact mem_union_left _ hq

private theorem twice (x : Coeffs) (k : Lattice) (f : Test) (I P : Finset Lattice) :
    ∑ p ∈ cut k I \ cut k P, link x k f p =
      2 * ∑ p ∈ cut k I \ cut k P, f (LineOutput.term x k p) := by
  let F := cut k I \ cut k P
  have m (p) (hp : p ∈ F) : k-p ∈ F := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨mirror a,fun he => b (by simpa only [sub_sub_cancel] using mirror he)⟩
  have exchange : (∑ p ∈ F, f (LineOutput.term x k (k-p))) = ∑ p ∈ F, f (LineOutput.term x k p) :=
    sum_nbij' (k-·) (k-·) m m (fun _ _ => sub_sub_cancel _ _) (fun _ _ => sub_sub_cancel _ _)
      (fun _ _ => rfl)
  simp only [link,map_add,sum_add_distrib,two_mul]
  exact congrArg (_ + ·) exchange

private theorem enough (a D ε L main bad tail last : ℝ) (bound : a ≤ 1)
    (nn : 0 ≤ L) (he : 0 < ε)
    (big : (a*D/2+3*ε-ε)*L < main)
    (equal : 2*main = tail+bad)
    (drop : bad ≤ ε*L)
    (paid : tail ≤ L*(a*(D+ε)) + last) :
    ε*L < last := by
  linarith only [big,equal,drop,paid,mul_nonneg he.le nn,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr bound) he.le) nn]

/-- A single finite set can be chosen for all the comparisons
between successive links at this output and date. -/
theorem runs (r : Run u g s T) (hh : 0 < h) (he : 0 < ε) (hc : 0 ≤ C)
    (Q : Finset Lattice) :
    ∀ᶠ t in 𝓝[<] T, ∀ k : Lattice,
      let z := bilinear (u t).val (u t).val k - bilinear (trace u T) (trace u T) k
      (rate h * TerminalMass.gap u g s T / 2 + 3*ε) * length k < ‖z‖ →
      ∃ G : Finset Lattice,
        (∀ p ∈ G, p ∉ Q ∧ p-k ∉ Q ∧ Good (u t).val k (LineDemand.direction z)
          (ε/(2*(RelayLate.reserve (u s) g s T + 1))) p) ∧
        ε * length k < ∑ p ∈ ends k h G, link (u t).val k (LineDemand.direction z) p ∧
        ¬Thin C (ends k h G) := by
  obtain ⟨N,small⟩ := LineOutput.products r hc he
  obtain ⟨P₀,hP⟩ := eventually_atTop.1
    ((LineDefect.trace_sum r).eventually (lt_mem_nhds (sub_lt_self _ he)))
  let P := cut 0 (P₀ ∪ Q ∪ cube (2^N))
  have inc : P₀ ∪ Q ∪ cube (2^N) ⊆ P := subset_union_left
  have incl : Q ⊆ P := subset_trans (subset_trans subset_union_right subset_union_left) inc
  have tail : TerminalMass.tail (trace u T) P < ε := by
    rw [LineDefect.rest (LineDefect.trace_sum r)]
    exact sub_lt_comm.mp (hP P (subset_trans (subset_trans subset_union_left subset_union_left) inc))
  let D := TerminalMass.gap u g s T
  have late := (r.tail_limit P).eventually (gt_mem_nhds (add_lt_add_right tail D))
  have move := LineOutput.substitution r (by positivity : 0 ≤ 2 * (P.card:ℝ)) (half_pos he)
  filter_upwards [late,move,Ico_mem_nhdsLT r.lt] with t ht hm ts k z large
  let v := u t
  let f := LineDemand.direction z
  have hf := LineDemand.unit z
  obtain ⟨I,hi⟩ := eventually_atTop.1
    (retain r v hf tail (hm k _ (LineDefect.thin k P)) (large.trans_eq (LineDemand.read z).symm))
  let F := cut k I \ cut k P
  let c := ε/(2*(RelayLate.reserve (u s) g s T + 1))
  let G := F.filter (Good v.val k f c)
  have outside (p : Lattice) (hp : p ∈ G) : p ∉ P ∧ p-k ∉ P := by
    have off := (mem_sdiff.mp (mem_filter.mp hp).1).2
    refine ⟨fun e => off (mem_union_left _ e),fun e => ?_⟩
    have q : k-p ∈ P := by simpa only [zero_sub,neg_sub] using mirror (k := 0) e
    exact off (mem_union_right _ (mem_image.mpr ⟨k-p,q,sub_sub_cancel k p⟩))
  have long : ε * length k < ∑ p ∈ ends k h G, link v.val k f p := by
    have total := twice v.val k f I P
    rw [← sum_filter_add_sum_filter_not _ (Good v.val k f c)] at total
    have cap := split v hh hf outside
    have hcap := cap.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_of_lt ht) (rate_bounds hh).1)
        (show 0 ≤ length k from norm_nonneg _)) _)
    exact enough (rate h) D ε (length k) _ _ _ _ (rate_bounds hh).2
      (norm_nonneg _) he (hi (cut k I) subset_union_left) total.symm
      (loss v k f F he (r.energy_le ts)) hcap
  refine ⟨G,fun p hp => ⟨fun e => (outside p hp).1 (incl e),fun e => (outside p hp).2 (incl e),
    (mem_filter.mp hp).2⟩,long,?_⟩
  intro thin
  have high : ∀ p ∈ ends k h G, (2:ℝ)^N ≤ length p := by
    intro p hp
    by_contra! lo
    apply (outside p (mem_filter.mp hp).1).1
    apply inc
    apply mem_union_right
    rw [mem_cube]
    exact_mod_cast (radius_le p).trans lo.le
  apply long.not_ge
  apply (sum_le_sum fun p _ => LineLink.bound v k p hf).trans
  simp_rw [← LineLink.reverse]
  rw [← mul_sum,mul_comm ε]
  exact mul_le_mul_of_nonneg_left (small t ts k _ thin high) (norm_nonneg _)

/-- Throughout a run either order may supply the larger part.
The choice can be made again on every link. -/
theorem Good.order {x : Coeffs} {f : Test} {c : ℝ} {p : Lattice}
    (good : Good x k f c p) :
    Aligned x k f (c/2) p ∨ Aligned x k f (c/2) (k-p) := by
  unfold Good pair link at good
  rw [map_add] at good
  unfold Aligned pair
  rw [sub_sub_cancel]
  by_contra! bad
  linarith only [good,bad.1,bad.2]

/-- For a fixed output, a strict excess over the path bound forces
a common band for many run endpoints on each of many lines. -/
theorem consecutive (r : Run u g s T) (hh : 0 < h) (hk : k ≠ 0)
    {η L m : ℝ} (margin : 0 < η) (hl : 0 ≤ L) (hm : 0 ≤ m) (Q : Finset Lattice) :
    ∀ᶠ t in 𝓝[<] T,
      let z := bilinear (u t).val (u t).val k - bilinear (trace u T) (trace u T) k
      (rate h * TerminalMass.gap u g s T / 2 + η) * length k < ‖z‖ →
      ∃ G : Finset Lattice,
        (∀ p ∈ G, p ∉ Q ∧ p-k ∉ Q ∧ Good (u t).val k (LineDemand.direction z)
          (η/(6*(RelayLate.reserve (u s) g s T + 1))) p) ∧
        ∃ n, LineCrowd.Many k L m (ends k h G) n := by
  have hc : 0 ≤ 5*L + LineCover.cost k m := by unfold LineCover.cost; positivity
  filter_upwards [runs r hh (show 0 < η/3 by positivity) hc Q] with t ht z big
  have atK := ht k
  dsimp only at atK
  rw [show 3 * (η/3) = η by ring] at atK
  obtain ⟨G,good,_,dense⟩ := atK big
  refine ⟨G,?_,LineCrowd.find hk hm dense⟩
  have eq (M : ℝ) : η / 3 / (2*(M+1)) = η / (6*(M+1)) := by
    rw [div_div, show 3 * (2*(M+1)) = 6*(M+1) by ring]
  simp_rw [eq] at good
  exact good

end
end APulso.LinePath
