import APulso.ProductionRemoval
import APulso.RecipientWindow

/-! The strict inequalities at a late rise allow the clock to avoid all
boundaries of zero-work sets at once. Each row can have its own interval. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Filter Set Topology
noncomputable section

variable {a : State} {T H : ℝ}

def InteriorZeros (a : State) (s : ℝ) : Prop :=
  ∀ k, rowWork (PeriodicIVP.flow.value a s) k = 0 →
    ∀ᶠ t in 𝓝 s, rowWork (PeriodicIVP.flow.value a t) k = 0

theorem work_continuousOn (live : T ∈ (flowPrefix a).attained) (k : Lattice) :
    ContinuousOn (fun t => rowWork (PeriodicIVP.flow.value a t) k) (Icc 0 T) := by
  have h := (gain_cont live k).add (((coefficient_cont live k).norm.pow 2).const_mul
    (length k ^ 2))
  apply h.congr
  intro t _
  simp [gain]

theorem dense_interior_zeros (live : T ∈ (flowPrefix a).attained) :
    Dense {s | s ∈ Icc 0 T → InteriorZeros a s} := by
  let Z (k : Lattice) := {s ∈ Icc 0 T | rowWork (PeriodicIVP.flow.value a s) k = 0}
  have closed (k : Lattice) : IsClosed (Z k) :=
    isClosed_Icc.isClosed_eq (work_continuousOn live k) continuousOn_const
  have d (k : Lattice) : Dense (frontier (Z k))ᶜ := by
    rw [dense_iff_closure_eq,closure_compl,interior_frontier (closed k),compl_empty]
  apply (dense_iInter_of_isOpen (fun k => isClosed_frontier.isOpen_compl) d).mono
  intro s hs ht k zero
  have outside : s ∉ frontier (Z k) := mem_iInter.mp hs k
  have inside : s ∈ interior (Z k) := by
    rw [(closed k).frontier_eq] at outside
    exact of_not_not fun h => outside ⟨⟨ht,zero⟩,h⟩
  exact mem_of_superset (mem_interior_iff_mem_nhds.mp inside) (fun _ h => h.2)

theorem late_interior_rise (stop : PeriodicIVP.flow.limit a = some H) {M : ℝ} (hM : 0 < M) :
    ∀ᶠ N : ℕ in atTop, ∃ s ∈ Ioo (opening H N) (start H N),
      s ∈ (flowPrefix a).attained ∧ InteriorZeros a s ∧
        let u := PeriodicIVP.flow.value a s
        slopeSize u < (N:ℝ)/16384 ∧ M * N * (1 + slopeSize u) < production u - loss u := by
  filter_upwards [late_rise_below stop M hM,eventually_ge_atTop 4] with n h n4
  obtain ⟨s,hs,live,cap,rise⟩ := h
  let w := PeriodicIVP.flow.value a
  let T := start H n
  have last : T ∈ (flowPrefix a).attained :=
    ((endpoint_iff a H).mp stop).2.1 ⟨live.1.trans hs.2.le,(span H n4).2.1⟩
  have y : ContinuousOn (fun t => slopeSize (w t)) (Icc 0 T) :=
    (sobolev_path PeriodicIVP.flow a (n := 1) (by decide) last.1 last.2).pow 2
  have d : ContinuousOn (fun t => loss (w t)) (Icc 0 T) := by
    simp_rw [loss_eq]
    exact (sobolev_path PeriodicIVP.flow a (n := 2) (by decide) last.1 last.2).pow 2
  have p : ContinuousOn (fun t => production (w t)) (Icc 0 T) :=
    transfer_continuousOn (w := fun k => length k ^ 2) (fun _ => ⟨sq_nonneg _,le_rfl⟩)
      (Arc.of_coast last).regular
  have sub : Icc 0 T ∈ 𝓝[>] s :=
    mem_of_superset (Ioo_mem_nhdsGT hs.2) fun _ h => ⟨live.1.trans h.1.le,h.2.le⟩
  have top : s ∈ Icc 0 T := ⟨live.1,hs.2.le⟩
  have cy := (y s top).mono_of_mem_nhdsWithin sub
  have c := ((p.sub d).sub ((y.const_add 1).const_mul (M * n)) s top).mono_of_mem_nhdsWithin sub
  have good := (cy.tendsto.eventually_lt_const cap).and
    (c.tendsto.eventually_const_lt (sub_pos.mpr rise))
  obtain ⟨t,st,ok⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (good.and (Ioo_mem_nhdsGT hs.2 : Ioo s T ∈ 𝓝[>] s))
  obtain ⟨r,valid,hr⟩ := (dense_interior_zeros last).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr st)
  obtain ⟨⟨low,high⟩,sr,rt⟩ := ok hr
  have nn := live.1.trans sr.le
  exact ⟨r,⟨hs.1.trans_lt sr,rt⟩,⟨nn,fun m hm => rt.trans (last.2 m hm)⟩,
    valid ⟨nn,rt.le⟩,low,sub_pos.mp high⟩

end
end APulso.Brocot
