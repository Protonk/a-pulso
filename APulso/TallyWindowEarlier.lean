import APulso.TallyEarlier
import APulso.TallyCost
import APulso.TallyFloorSpectrum

/-! The opening tail forces the proposed search interval to have
length at least twice the minimum duration. This leaves enough time
for averaging and for the receiving interval that follows. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure TerminalRows Set Real
noncomputable section

variable {u g : ℝ → State} {s T r a₀ t b σ L C N h K : ℝ}

/-- Cauchy gives Z² ≤ D E for opening energy E. Its tail bound
implies N d ≥ 2K for the proposed duration d². -/
private theorem search_duration {D Z E : ℝ}
    (sp : 0 < σ) (small : σ ≤ 1/4) (np : 0 < N) (kp : 0 < K)
    (fits : h*N^2 ≤ K^2) (zp : 0 < Z) (dn : 0 ≤ D)
    (cs : Z^2 ≤ D*E) (tail : K*(N*E) ≤ C*L) :
    2*h ≤ (32*C*L*D / (σ*N^2*Z^2))^2 := by
  let d := 32*C*L*D / (σ*N^2*Z^2)
  have cost : K*N*Z^2 ≤ C*L*D := by
    calc
      _ ≤ K*N*(D*E) := mul_le_mul_of_nonneg_left cs (by positivity)
      _ = K*(N*E)*D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right tail dn
  have length : 2*K ≤ N*d := by
    unfold d
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = 2*σ*(K*N*Z^2)*N := by ring
      _ ≤ 32*(K*N*Z^2)*N := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [small]) (by positivity)) np.le
      _ ≤ 32*(C*L*D)*N := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left cost (by norm_num)) np.le
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos np)
  calc
    _ ≤ (2*K)^2 := by linarith only [fits,sq_nonneg K]
    _ ≤ (N*d)^2 := pow_le_pow_left₀ (by positivity) length 2
    _ = d^2*N^2 := by ring

/-- The tail is used only at t for F. The source bound is used on
[t,b] for that list. All moment estimates refer to the original F. -/
theorem earlier_window_list (run : Run u g s T) (hr : r ∈ Ico s T) (ra₀ : r ≤ a₀)
    (early : a₀ < t) (tb : t < b) (bt : b < T) (room : h ≤ t-a₀)
    (cp : 0 < C) (lp : 0 < L) (sp : 0 < σ) (small : σ ≤ 1/4)
    (np : 1 ≤ N) (kp : 0 < K) (fits : h*N^2 ≤ K^2)
    (F : Finset Lattice) (rows : ∀ p ∈ F, ReadyRow u g r a₀ t b T σ p)
    (high : ∀ p ∈ F, N ≤ length p) (zp : 0 < ∑ p ∈ F, loss u t b p)
    (tail : K*(N*∑ p ∈ F, ‖(u t).val p‖^2) ≤ C*L)
    (diss : ∀ x y, a₀ ≤ x → x < y → y ≤ t → h ≤ y-x →
      (∫ z in x..y, Brocot.slopeSize (u z)) ≤ C*L*√(y-x))
    (clock : ∀ y ∈ Icc t b, (∑ p ∈ F, ‖bilinear (u y).val (u y).val p‖^2) ≤ C*L^2*N^3) :
    let Z := ∑ p ∈ F, loss u t b p
    let D := lossMoment u t b F
    0 < D ∧ D ≤ 2*Z ∧ σ^2*D ≤ 4*C*L^2*N^3*(b-t)^2 ∧
    ∃ a ∈ Ico a₀ t, h ≤ t-a ∧ ∃ G ⊆ F,
      Z/2 ≤ ∑ p ∈ G, loss u t b p ∧ lossMoment u t b G ≤ D ∧
      (∀ p ∈ G, ReadyRow u g r a t b T σ p) ∧
      (t-a)*N^4*Z^4 ≤ (32*C*L*D/σ)^2 ∧
      (∫ z in a..t, Brocot.slopeSize (u z)) ≤ C*L*√(t-a) := by
  have height (p) (hp : p ∈ F) :=
    (rows p hp).height run hr (ra₀.trans early.le) tb.le bt small
  have dp : 0 < lossMoment u t b F := Finset.sum_pos
    (fun p hp => div_pos (sq_pos_of_pos (rows p hp).lost) (height p hp))
    (Finset.nonempty_of_sum_ne_zero zp.ne')
  have span := search_duration sp small (zero_lt_one.trans_le np) kp fits zp dp.le
    (lossMoment_cauchy height) tail
  obtain ⟨coarse,fine⟩ := lossMoment_bounds_on run hr ra₀ early tb bt sp small F clock rows
  obtain ⟨a,ha,long,G,sub,mass,low,delay⟩ := earlier_list_of_diss run hr ra₀ early tb bt cp lp
    diss sp small np F rows high zp room span
  exact ⟨dp,coarse,fine,a,ha,long,G,sub,mass,
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)),
    fun p hp => { rows p (sub hp) with low := low p hp },
    delay,diss a t ha.1 ha.2 le_rfl long⟩

/-- A child interval can use a larger scale L'. Increasing the price
constant from B to at least K B pays for the lower bound on the
duration. The resulting window uses only the retained rows. -/
theorem FloorSpectrum.earlier_window {B L' : ℝ} (cap : FloorSpectrum u r T h L K B)
    (run : Run u g s T) (hr : r ∈ Ico s T) (ra₀ : r ≤ a₀)
    (early : a₀ < t) (tb : t < b) (bt : b < T) (room : h ≤ t-a₀)
    (raise : L ≤ L') (ko : 1 ≤ K) (grow : K*B ≤ C)
    (sp : 0 < σ) (small : σ ≤ 1/4) (np : 1 ≤ N) (fits : h*N^2 ≤ K^2)
    (F : Finset Lattice) (rows : ∀ p ∈ F, ReadyRow u g r a₀ t b T σ p)
    (band : ∀ p ∈ F, N ≤ length p ∧ length p ≤ 2*N) (zp : 0 < ∑ p ∈ F, loss u t b p) :
    let Z := ∑ p ∈ F, loss u t b p
    let D := lossMoment u t b F
    0 < D ∧ D ≤ 2*Z ∧ σ^2*D ≤ 4*C*L'^2*N^3*(b-t)^2 ∧
    ∃ a ∈ Ico a₀ t, h ≤ t-a ∧ ∃ G ⊆ F,
      Z/2 ≤ ∑ p ∈ G, loss u t b p ∧ lossMoment u t b G ≤ D ∧
      (∀ p ∈ G, ReadyRow u g r a t b T σ p) ∧
      (t-a)*N^4*Z^4 ≤ (32*C*L'*D/σ)^2 ∧ WindowBounds u a t b L' C N G := by
  have kp := zero_lt_one.trans_le ko
  have bp := zero_lt_one.trans_le cap.one
  have lp := zero_lt_one.trans_le cap.scale
  have bc := (le_mul_of_one_le_left bp.le ko).trans grow
  have cp := bp.trans_le bc
  have lp' := lp.trans_le raise
  have high (p) (hp : p ∈ F) := (band p hp).1
  have low (p) (hp : p ∈ F) := (band p hp).2
  have openTail := cap.tail t ⟨ra₀.trans early.le,tb.trans bt⟩ N np fits F high
  have tail := (mul_le_mul_of_nonneg_left openTail kp.le).trans
    (show K*(B*L) ≤ C*L' by rw [← mul_assoc]; gcongr)
  have clock := (cap.window raise bc ra₀ early tb.le bt room np fits low).clock
  have diss (x y) (ax : a₀ ≤ x) (xy : x < y) (yt : y ≤ t) (long : h ≤ y-x) :
      (∫ z in x..y, Brocot.slopeSize (u z)) ≤ C*L'*√(y-x) :=
    (cap.diss x y (ra₀.trans ax) xy (yt.trans_lt (tb.trans bt)) long).trans (by gcongr)
  obtain ⟨dp,coarse,fine,a,ha,long,G,sub,mass,moment,ready,delay,_⟩ :=
    earlier_window_list run hr ra₀ early tb bt room cp lp' sp small np kp fits F rows high zp
      tail diss clock
  exact ⟨dp,coarse,fine,a,ha,long,G,sub,mass,moment,ready,delay,
    cap.window raise bc (ra₀.trans ha.1) ha.2 tb.le bt long np fits (fun p hp => low p (sub hp))⟩

end
end APulso.CutFlow
