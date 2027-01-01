import APulso.HistorySelect
import APulso.TallyWindowEarlier

/-! The child interval may be shorter than the minimum duration h
of the parent clock. Raise the scale using just the losses on the
child, keeping the upper cutoff at both durations. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Real Set Filter
noncomputable section

variable {u g : ℝ → State} {s r T : ℝ}

/-- Enlarge the clock to cover every sublist loss while retaining
a fixed fraction on the whole list. -/
private theorem child_scale {L M d γ : ℝ} (lp : 0 < L) (dp : 0 < d) (gp : 0 < γ)
    (large : γ/2*(L*√d) < M) :
    let L' := max L (M/√d)
    M ≤ L'*√d ∧ min (γ/2) (1/2)*(L'*√d) < M := by
  have root := sqrt_pos.mpr dp
  have mp : 0 < M := lt_trans (by positivity) large
  dsimp only
  rw [max_mul_of_nonneg _ _ root.le,div_mul_cancel₀ _ root.ne',
    mul_max_of_nonneg _ _ (by positivity)]
  exact ⟨le_max_right ..,max_lt
    ((mul_le_mul_of_nonneg_right (min_le_left ..) (mul_pos lp root).le).trans_lt large)
    ((mul_le_mul_of_nonneg_right (min_le_right ..) mp.le).trans_lt (by linarith only [mp]))⟩

/-- The child duration and the lower cutoff together control the
dimensionless frequency N √d. -/
private theorem child_frequency {C h P Q U V D d γ δ L N : ℝ}
    (sc : WorkScales u r T C h P Q U V D)
    (gp : 0 < γ) (dp : 0 < δ) (time : 0 < d)
    (raise : Q/√h ≤ L) (long : γ*h ≤ √(Q/√h)*d) (high : δ*P ≤ 2*N) :
    γ*δ^2/4 ≤ L*√L*(N*√d)^2 := by
  have hp := sc.time
  have root := sqrt_pos.mpr hp
  have qp := root.trans_le sc.scale
  have lp := (div_pos qp root).trans_le raise
  have pp := zero_lt_one.trans_le sc.frequency
  have base : 1 ≤ L*h*P^2 := by
    calc
      _ ≤ √h*P^2*Q := sc.loss_floor
      _ = Q/√h*h*P^2 := by
        field_simp
        rw [sq_sqrt hp.le]
      _ ≤ L*h*P^2 := by gcongr
  have rate := long.trans (mul_le_mul_of_nonneg_right (sqrt_le_sqrt raise) time.le)
  calc
    _ ≤ γ*δ^2/4*(L*h*P^2) := le_mul_of_one_le_right (by positivity) base
    _ = γ*h * L * (δ*P)^2 / 4 := by ring
    _ ≤ √L*d * L * (2*N)^2 / 4 := by gcongr
    _ = _ := by rw [mul_pow N,sq_sqrt time.le]; ring

/-- With ξ = N √d, the lower cutoff pays for ξ¹⁸. The narrow
octave estimate uses seventeen powers and ξ ≤ K supplies the last. -/
private theorem child_price {A α K d N L Z : ℝ}
    (ap : 0 < A) (kp : 0 < K) (time : 0 < d) (np : 0 < N)
    (lo : 1 ≤ L) (zp : 0 < Z) (nk : N^2*d ≤ K^2)
    (low : A ≤ L*√L*(N*√d)^2)
    (narrow : α^16*(N*√d) ≤ (Z/(L*√d))^16) :
    min 1 (α^16*A^9/K) ≤ N*Z := by
  let ξ := N*√d
  have xp : 0 < ξ := mul_pos np (sqrt_pos.mpr time)
  have lp := zero_lt_one.trans_le lo
  have top : ξ ≤ K := by
    apply le_of_sq_le_sq _ kp.le
    rwa [show ξ = N*√d from rfl,mul_pow,sq_sqrt time.le]
  have power : (L*√L)^9 ≤ L^16 := by
    have root : √L ≤ L := sqrt_le_iff.mpr ⟨lp.le,le_self_pow₀ lo (by decide)⟩
    calc
      _ = L^13*√L := by
        rw [mul_pow,show (√L)^9 = ((√L)^2)^4*√L by ring,sq_sqrt lp.le]
        ring
      _ ≤ L^13*L^3 := mul_le_mul_of_nonneg_left
        (root.trans (le_self_pow₀ lo (by decide))) (by positivity)
      _ = _ := by ring
  have price : α^16*ξ*(L*ξ)^16 ≤ (N*Z)^16 := by
    apply (le_div_iff₀ (by positivity : 0 < (L*ξ)^16)).mp
    rw [← div_pow,show N*Z/(L*ξ) = Z/(L*√d) by unfold ξ; field_simp]
    exact narrow
  have floor : α^16*A^9/K ≤ (N*Z)^16 := by
    apply (div_le_iff₀ kp).mpr
    calc
      _ ≤ α^16*(L*√L*ξ^2)^9 := by gcongr
      _ = α^16*(L*√L)^9*ξ^18 := by ring
      _ ≤ α^16*L^16*ξ^18 := by gcongr
      _ = α^16*ξ*(L*ξ)^16 * ξ := by ring
      _ ≤ (N*Z)^16 * K := by gcongr
  rcases le_total 1 (N*Z) with full|small
  · exact (min_le_left ..).trans full
  exact ((min_le_right ..).trans floor).trans
    (pow_le_of_le_one (mul_pos np zp).le small (by decide))

/-- Choose the three prices before the scales, the child interval
and the list. Keep the child fixed and shorten only the earlier
interval, on which the omitted work is nonnegative. -/
theorem thirteen_band (run : Run u g s T) (hr : r ∈ Ico s T) {B K σ γ δ : ℝ}
    (_bo : 1 ≤ B) (ko : 1 ≤ K) (sp : 0 < σ) (small : σ ≤ 1/4)
    (gp : 0 < γ) (dp : 0 < δ) :
    ∃ α η Z₀ : ℝ, 0 < α ∧ 0 < η ∧ 0 < Z₀ ∧
      ∀ {C h P Q U V D a₀ t b l : ℝ} {R : Lattice → ℝ → ℝ} {F : Finset Lattice},
        WorkScales u r T C h P Q U V D → FloorSpectrum u r T h (Q/√h) K B →
        r ≤ a₀ → a₀ < t → t < b → b < T → b-t ≤ T-b → h ≤ t-a₀ →
        γ*h ≤ √(Q/√h)*(b-t) → BandError u s T R →
        (∀ p ∈ F, ReadyRow u g r a₀ t b T σ p) →
        (∀ p ∈ F, length p^2*(b-t) ≤ K^2) → (∀ p ∈ F, length p^2*h ≤ K^2) →
        (∀ p ∈ F, δ*P ≤ length p) →
        (∀ p ∈ F, (∫ x in a₀..t, R p x) ≤ l*σ/1000*‖(u t).val p‖^2 ∧
          (∫ x in t..b, R p x) ≤ l*σ/1000*loss u t b p) →
        γ/2*((Q/√h)*√(b-t)) < ∑ p ∈ F, loss u t b p →
        ∃ a L N Z D' G, a₀ ≤ a ∧ G ⊆ F ∧ η*(L*√(b-t)) ≤ score u t b ∧ Z₀ ≤ N*Z ∧
          GuardedBand u g r a t b T σ L (K*B) K α N Z D' R l G := by
  let η := min (γ/2) (1/2)
  have ep : 0 < η := by unfold η; positivity
  have kp := zero_lt_one.trans_le ko
  obtain ⟨α,ap,choose⟩ := company_band (show 0 < 8*η by positivity) ko
  refine ⟨α,η,min 1 (α^16*(γ*δ^2/4)^9/K),ap,ep,by positivity,?_⟩
  intro C h P Q U V D a₀ t b l R F sc cap ra₀ early tb bt room span long
    cost rows cut parent high bills large
  let L := max (Q/√h) ((∑ p ∈ F, loss u t b p)/√(b-t))
  have raise : Q/√h ≤ L := le_max_left ..
  have lo := cap.scale.trans raise
  have rt := ra₀.trans early.le
  have hp := sub_pos.mpr tb
  obtain ⟨total,paid⟩ := child_scale (zero_lt_one.trans_le cap.scale) hp gp large
  have sum := attained_losses run (hr.1.trans rt) tb bt
  have scorePaid : η*(L*√(b-t)) ≤ score u t b :=
    paid.le.trans ((sum.summable.sum_le_tsum F (fun p _ => loss_nn u t b p)).trans sum.tsum_eq.le)
  obtain ⟨N,np,J,sub,band,zp,pay,narrow,wide⟩ :=
    choose _ L hp lo F (loss u t b) (fun p mem => (rows p mem).key)
      cut (loss_nn u t b) (by rw [show 8*η/8 = η by ring]; exact paid)
  let Z := ∑ p ∈ J, loss u t b p
  have zq : Z ≤ L*√(b-t) := (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun p _ _ => loss_nn u t b p)).trans total
  obtain ⟨p,pm⟩ := Finset.nonempty_of_sum_ne_zero zp.ne'
  have n := zero_lt_one.trans_le np
  have lower := pow_le_pow_left₀ n.le (band p pm).1 2
  have nk := (mul_le_mul_of_nonneg_right lower hp.le).trans (cut p (sub pm))
  have fits : h*N^2 ≤ K^2 := (mul_comm ..).le.trans
    ((mul_le_mul_of_nonneg_right lower sc.time.le).trans (parent p (sub pm)))
  have edge := child_frequency sc gp dp hp raise long ((high p (sub pm)).trans (band p pm).2)
  have floor := child_price (by positivity : 0 < γ*δ^2/4) kp hp n lo zp nk edge narrow
  obtain ⟨pos,coarse,fine,a,ha,_,G,gj,mass,moment,ready,delay,window⟩ :=
    cap.earlier_window run hr ra₀ early tb bt span raise ko le_rfl sp small np fits J
      (fun i mem => rows i (sub mem)) band zp
  have gf := gj.trans sub
  refine ⟨a,L,N,Z,lossMoment u t b J,G,ha.1,gf,scorePaid,floor,
    ra₀.trans ha.1,ha.2,tb,bt,room,window,sp,small,np,nk,zp,pos,pay,narrow,wide,zq,
    coarse,fine,delay,?_,moment,ready,fun i hi => band i (gj hi),?_⟩
  · unfold Z
    linarith only [zp,mass]
  intro i hi
  have all := cost.integrable (hr.1.trans ra₀) early.le (tb.trans bt) i
  have part := intervalIntegral.integral_mono_interval ha.1 ha.2.le le_rfl
    (Eventually.of_forall fun _ => cost.nn i _) all
  exact ⟨part.trans (bills i (gf hi)).1,(bills i (gf hi)).2⟩

end
end APulso.CutFlow
