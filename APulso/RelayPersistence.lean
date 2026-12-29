import APulso.RelayNames
import APulso.OutputMass

/-! Persistence of actual marks and earlier interactions in §1.33.1.
Only the receiving date can move. The earlier observation, its two
input keys and its eligibility masks all remain fixed. -/

namespace APulso.RelayPersistence
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime RelayMarks SupplyBound FourierProducts
open RelayNames Set Filter Topology
open scoped Classical InnerProductSpace
noncomputable section

variable {u : ℝ → State} {f : ℝ → Coeffs} {s b θ η M t v : ℝ}
  {P Q : RelayMarks.Rows} {k : Lattice} {d j : ℕ}

private theorem dates (op : OpenDates s b P) (ht : t ∈ Ioo s b) (mem : k ∈ P t) :
    ∀ᶠ w in 𝓝 t, k ∈ P w := by
  obtain ⟨A,o,e⟩ := isOpen_induced_iff.mp (op k)
  have iff (r) (hr : r ∈ Icc s b) : r ∈ A ↔ k ∈ P r :=
    Set.ext_iff.mp e (⟨r,hr⟩ : Icc s b)
  have start := (iff t (Ioo_subset_Icc_self ht)).mpr mem
  filter_upwards [o.mem_nhds start, Ioo_mem_nhds ht.1 ht.2] with w hw iw
  exact (iff w (Ioo_subset_Icc_self iw)).mp hw

private theorem projection_cont (arc : Arc u f s b) (ht : t ∈ Ioo s b)
    (occ : 0 < ‖(u t).val k‖) (z : CVec) :
    Tendsto (fun w => along (direction (u w) k) z) (𝓝 t)
      (𝓝 (along (direction (u t) k) z)) := by
  have nb : Icc s b ∈ 𝓝 t := mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self
  have row := ((OutputMass.row_cont arc.regular k).continuousAt nb).tendsto
  have dir : Tendsto (fun w => direction (u w) k) (𝓝 t) (𝓝 (direction (u t) k)) :=
    (row.norm.inv₀ occ.ne').smul row
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (dir.inner (𝕜 := ℂ) (tendsto_const_nhds (x := z)))

/-- Both strict inequalities compare the same earlier observation
with a projection that depends continuously on the receiving date. -/
theorem passing (arc : Arc u f s b) (ht : t ∈ Ioo s b) (occ : 0 < ‖(u t).val k‖)
    (h : Passing u η M P Q k t v) : ∀ᶠ w in 𝓝 t, Passing u η M P Q k w v := by
  have c : Tendsto (fun w => component u k w v) (𝓝 t) (𝓝 (component u k t v)) :=
    projection_cont arc ht occ (bilinear (u v).val (u v).val k)
  exact (tendsto_const_nhds.eventually_lt c h.1).and
    (tendsto_const_nhds.eventually_lt (tendsto_const_nhds.mul c) h.2)

variable {x p q : Node}

private theorem date_limit (x : Node) (t : ℝ) :
    Tendsto (fun w => date w x) (𝓝 t) (𝓝 (date t x)) := by
  rcases x with ⟨_ | v,k⟩
  · exact tendsto_id
  · exact tendsto_const_nhds

/-- A moving start retains its rank locally. A fixed earlier node
retains its own date, regardless of how the start date varies. -/
theorem mark (arc : Arc u f s b) (hM : 0 ≤ M) (h : Mark u s b θ η M t d j x) :
    ∀ᶠ w in 𝓝 t, Mark u s b θ η M w d j x := by
  have f := date_limit x t
  have near : ∀ᶠ w in 𝓝 t, date w x ∈ Ioo s b := f (Ioo_mem_nhds h.1.1 h.1.2)
  cases d with
  | zero =>
    have pos := dates (marked_open arc hM θ η 0) h.1 (k := x.2) h.2
    exact near.and (f.eventually pos)
  | succ d =>
    have op := stage_open arc hM (marked_open arc hM θ η d) θ η j
    have mem := dates op h.1 (k := x.2) h.2.2
    filter_upwards [near, f.eventually mem] with w hw hm
    exact ⟨hw,h.2.1,hm⟩

/-- The same earlier date, rank and two signed inputs witness the
split at all sufficiently close receiving dates. -/
theorem fixed (arc : Arc u f s b) (hM : 0 ≤ M) (h : Split u s b θ η M t x p q) :
    ∀ᶠ I in (𝓝 t).smallSets, Fixed u s b θ η M I x p q := by
  obtain ⟨v,d,n,hp,hq,eq,hv,hm,pass,good,pos⟩ := h
  have act : n < RelayRank.cap (length x.2) := Nat.lt_of_succ_le hm.2.1
  have occ := ((stage_step act).mp hm.2.2).1
  have f := date_limit x t
  have ok := passing arc hm.1 occ pass
  have proj := projection_cont arc hm.1 occ (combined (u v) p.2 q.2)
  suffices near : ∀ᶠ w in 𝓝 t, AtRank u s b θ η M w x p q v d n by
    exact eventually_smallSets.mpr ⟨_, near, fun _ sub => ⟨v,d,n,fun _ hw => sub hw⟩⟩
  filter_upwards [f.eventually_const_lt hv.2, mark arc hM hm, f.eventually ok,
    f.eventually (proj.eventually_const_lt pos)] with w hw mw pw zw
  exact ⟨hp,hq,eq,⟨hv.1,hw⟩,mw,pw,good,zw⟩

theorem split (arc : Arc u f s b) (hM : 0 ≤ M) (h : Split u s b θ η M t x p q) :
    ∀ᶠ w in 𝓝 t, Split u s b θ η M w x p q := by
  obtain ⟨I,near,ok⟩ := eventually_smallSets.mp (fixed arc hM h)
  obtain ⟨v,d,n,all⟩ := ok I Subset.rfl
  exact mem_of_superset near fun w hw => ⟨v,d,n,all w hw⟩

end
end APulso.RelayPersistence
