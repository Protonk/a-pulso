import APulso.BandPrepare
import APulso.InteriorMoment
import APulso.OverlapSignal

/-! Keep the release field, the preparation, and the future fixed as
the order of inspection ranges over all natural numbers. -/

namespace APulso.Slice
open Toromi Toromi.Lifetime Toromi.Sobolev Toromi.SuccessorProcedure Toromi.GlobalControl
open Set Filter
open scoped Topology
noncomputable section

variable {H r : ℝ} {x : State}

/-- One continuous preparation realizes all the ordinary two-sided
derivatives together. -/
theorem prepare_all (q : ∀ m, Quiet m x) (ready : Preparable x)
    (hr : 0 < r) (size : minusOne x.val ≤ 5*r) (pos : 0 < H) :
    ∃ u g, ∀ m, Moment m r H x u g := by
  obtain ⟨u,g,p,_⟩ := (q 1).prepared_near le_rfl ready hr size pos hr
  have zero (t : ℝ) (ht : t ∈ Icc (-H) 0) : reading H u t = 0 := by
    have mem : H+t ∈ Icc 0 H := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    simpa [reading] using congrArg (fun z : CVec => z 2) (p.past (H+t) mem 1)
  refine ⟨u,g,fun m => ?_⟩
  have e := glue pos (q m).rates (q m).cont (q m).quiet zero (fun _ h => p.read h)
  exact ⟨p.rest,p.start,p.ends,p.continuous,p.regular,p.cost,p.spent,p.past,p.future,e.1,e.2⟩

namespace Band
variable {f g a b : ℤ → ℂ} {hf : Band f} {hg : Band g}

/-- Silent to every order even when the complete transverse mean
and both quadratures of each of its Fourier coefficients are read. -/
theorem quiet (live : 0 < observable (pair hf hg)) (sep : Apart f g) (m : ℕ) :
    Quiet m (pair hf hg) := by
  have h := current live 1
  refine ⟨live,fun _ ht => only live ht,fun n t ht => h.jet_rate n 0 t ht,
    fun n => h.jet_cont n 0,fun n _ => ?_⟩
  have eq : (fun p => rows 1 1 (PeriodicIVP.flow.value (pair hf hg)) p 0) = g := by
    funext j
    rw [init,if_pos rfl]
  have ap := sep.scale (-Complex.I * (1:ℕ)) 1
  simp only [one_mul] at ap
  rw [meanRow,h.heat_jet (by rw [eq]; exact ap),init,if_pos rfl,hg.zero,mul_zero]

theorem mirror (hf : Band f) (hg : Band g) :
    pair hf (hg.scale (-1)) = Vertical.mirror (pair hf hg) (drift hf 0) := by
  rw [drift_zero]
  apply Subtype.ext
  have flip : (cargo (hg.scale (-1))).val = -(cargo hg).val := by
    funext k
    ext i
    simp only [cargo,line,Pi.add_apply,Pi.neg_apply,PiLp.add_apply,PiLp.neg_apply]
    split_ifs <;> by_cases h : i = 2 <;> simp [h]
  simp only [Vertical.mirror,pair,addKick,stateDifference,flip]
  abel

theorem same_price (hf : Band f) (hg : Band g) :
    minusOne (pair hf (hg.scale (-1))).val = minusOne (pair hf hg).val := by
  rw [mirror]
  exact mirror_size (gap hf hg) (drift_flat _ _)

theorem reflect (left : 0 < observable (pair hf hg))
    (right : 0 < observable (pair hf (hg.scale (-1)))) {t : ℝ} (ht : 0 ≤ t) :
    let x := pair hf hg
    let y := pair hf (hg.scale (-1))
    flowAction x t = flowAction y t ∧
      observable (PeriodicIVP.flow.value x t) = observable (PeriodicIVP.flow.value y t) ∧
      meanRow 1 y t = -meanRow 1 x t := by
  obtain ⟨act,obs,anti⟩ := mirror_coast (drift hf) (fun _ _ => hf.coast _)
    (fun _ _ => drift_plane _ _) (fun _ _ => drift_flat _ _) (gap hf hg) (mirror hf hg)
    ((exactWeight _).global_of_pos left t ht) ((exactWeight _).global_of_pos right t ht)
  exact ⟨act,obs,anti _⟩

theorem negative (sep : Apart f g) :
    Apart f (fun j => ((-1:ℝ):ℂ) * g j) := by
  simpa only [one_mul] using sep.scale 1 ((-1:ℝ):ℂ)

theorem price_small (hf : Band f) (hg : Band g) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, minusOne (pair (hf.scale r) (hg.scale r)).val ≤ B := by
  have lim : ∀ᶠ r : ℝ in 𝓝 0, |r| * minusOne (pair hf hg).val < B :=
    (show Continuous (fun r => |r| * minusOne (pair hf hg).val) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hB))
  filter_upwards [mem_nhdsWithin_of_mem_nhds lim] with r hr
  rw [scaled hf hg]
  exact (((NegativeBound.state _).smul r).total).trans hr.le

/-- Apply the overlap estimate to the unforced solution itself. -/
theorem response {ha : Band (grad a)} {hb : Band (grad b)}
    (live : 0 < observable (pair (ha.scale r) (hb.scale r))) :
    Current (rows 1 1 (PeriodicIVP.flow.value (pair (ha.scale r) (hb.scale r))))
      (Overlap.wind r a) 1 := by
  unfold Overlap.wind
  simpa only [Nat.cast_one,one_pow,mul_one,mul_assoc] using current live 1

end Band
end
end APulso.Slice
