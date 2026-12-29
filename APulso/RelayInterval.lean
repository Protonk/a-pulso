import APulso.RelaySurplus
import APulso.RelayDeletion

/-! A single collection on an open interval, followed by arbitrary
deletion. The collection is fixed before the forbidden set, which may
be different at every date. It provides both the current sum and
the set of marked inputs at which to apply (64). -/

namespace APulso.RelayInterval
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime MeasureTheory Set Filter
open scoped Classical
noncomputable section

open RelaySurplus RelayRoots RelayMarks RelayOrders RelayPositive RelayVertices
open RelayLate RelayDeletion

variable {a : State} {g u : ℝ → State} {f : ℝ → Coeffs} {d : ℕ}
  {s b t H θ M A L α V ε : ℝ}

/-- Reserve a share before deletions and enough room for all erasures.
V is the allocation bound for the sparse selections in (61). -/
structure Parameters (A L α V ε : ℝ) where
  η : ℝ
  γ : ℝ
  β : ℝ
  D : ℝ
  K : ℝ
  mid : ℝ
  eta : η ∈ Ioo (0 : ℝ) 1
  pos : 0 < γ
  gap : γ < β
  beta : β < 1
  hd : 0 < D
  hk : 0 < K
  remove : L < K - 4*A
  keep : α ≤ (1 - 4*A/K) * mid
  share : mid ≤ (1-η)*γ
  room : 6 * Real.sqrt (2*K) ≤ 2 * (1-η) * Real.sqrt D
  sparse : 36 * V * (78/D) < ε^2

/-- Prescribe the marking tolerance before choosing the two higher
shares. The whole range 0 < η < 1−α is available. -/
theorem parameters_at {η : ℝ} (ha : 0 ≤ A) (hl : 0 ≤ L) (hp : α ∈ Ioo (0 : ℝ) 1)
    (he : 0 < ε) (V : ℝ) (hη : η ∈ Ioo (0 : ℝ) (1-α)) :
    ∃ p : Parameters A L α V ε, p.η = η := by
  have el : η < 1 := hη.2.trans (sub_lt_self _ hp.1)
  obtain ⟨m,am,mo⟩ := exists_between (show α < 1-η by linarith only [hη.2])
  have pos := sub_pos.mpr el
  obtain ⟨γ,mg,go⟩ := exists_between ((div_lt_one pos).mpr mo)
  obtain ⟨β,gb,bo⟩ := exists_between go
  have gp := (div_pos (hp.1.trans am) pos).trans mg
  let K := max (L+4*A+1) (4*A*m/(m-α))
  have lk := le_max_left (L+4*A+1) (4*A*m/(m-α))
  change L+4*A+1 ≤ K at lk
  have kp : 0 < K := by linarith
  have km : 4*A*m ≤ K * (m-α) :=
    (div_le_iff₀ (sub_pos.mpr am)).mp (le_max_right _ _)
  let p := 6 * Real.sqrt (2*K) / (2*(1-η))
  let q := 36 * V * 78 / ε^2
  let D := max (p^2) q + 1
  have pd : p^2 < D := (le_max_left _ _).trans_lt (lt_add_one _)
  have dp := (sq_nonneg _).trans_lt pd
  have qd : q < D := (le_max_right _ _).trans_lt (lt_add_one _)
  refine ⟨⟨η,γ,β,D,K,m,⟨hη.1,el⟩,gp,gb,bo,dp,kp,by linarith,?_,?_,?_,?_⟩,rfl⟩
  · rw [sub_mul, one_mul, div_mul_eq_mul_div, le_sub_comm, div_le_iff₀ kp]
    linarith only [km]
  · exact ((div_lt_iff₀' pos).mp mg).le
  · have pp : 0 ≤ p := div_nonneg (by positivity) (by linarith)
    have pp' : p ≤ Real.sqrt D := (Real.le_sqrt pp dp.le).mpr pd.le
    exact (div_le_iff₀' (by linarith : 0 < 2*(1-η))).mp pp'
  · rw [← mul_div_assoc, div_lt_iff₀ dp]
    exact ((div_lt_iff₀ (sq_pos_of_pos he)).mp qd).trans_eq (mul_comm ..)

theorem parameters (ha : 0 ≤ A) (hl : 0 ≤ L) (hp : α ∈ Ioo (0 : ℝ) 1)
    (he : 0 < ε) (V : ℝ) : Nonempty (Parameters A L α V ε) := by
  obtain ⟨η,hη⟩ := exists_between (sub_pos.mpr hp.2)
  obtain ⟨p,_⟩ := parameters_at ha hl hp he V (show η ∈ Ioo (0 : ℝ) (1-α) from hη)
  exact ⟨p⟩

/-- Allow an infinite list specified by one key per name. -/
def Allowed (x : State) (A : ℝ) (F : Set Lattice) : Prop :=
  0 ∉ F ∧ ∀ R : Finset Lattice, ↑R ⊆ F → (∑ k ∈ R, (length k)⁻¹) ≤ A*(1+X x)

/-- Each signed input occurs once in the sum for (64). -/
def inputs (G : Finset Order) :=
  G.image Prod.snd ∪ G.image (fun e => e.1-e.2)

theorem both {G : Finset Order} {e : Order} (h : e ∈ G) :
    e.2 ∈ inputs G ∧ e.1-e.2 ∈ inputs G :=
  ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.snd h),
   Finset.mem_union_right _ (Finset.mem_image_of_mem (fun a => a.1-a.2) h)⟩

/-- The two strict conclusions of (59), for a retained set. -/
structure Kept (x : State) (P : Set Lattice) (G : Finset Order) (L α : ℝ) : Prop where
  oriented : Oriented G
  membership : ∀ e ∈ G, e.1 ∈ P ∧ e.2 ∈ P ∧ e.1-e.2 ∈ P
  positive : ∀ e ∈ G, 0 < c x e
  big : α * Z x < ∑ e ∈ G, c x e
  small : ∀ e ∈ G, ∀ v, inc e v →
    L * (1+X x) * longest e * c x e < RelayPeel.total inc (c x) G v

variable {x : State} {P : Set Lattice} {G : Finset Order}

theorem Kept.marked_inputs (h : Kept x P G L α) (k) (hk : k ∈ inputs G) : k ∈ P := by
  rcases Finset.mem_union.mp hk with first | second
  · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp first
    exact (h.membership e he).2.1
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp second
  exact (h.membership e he).2.2

theorem Kept.current (h : Kept x P G L α) : RelayMotion.Current x (inputs G) α :=
  expand x h.oriented (fun _ he => both he) h.big

theorem remove (p : Parameters A L α V ε) (ha : 0 ≤ A) (hl : 0 ≤ L)
    (h : Kept x P G p.K p.mid) (F : Set Lattice) (allow : Allowed x A F) :
    Kept x P (without G (signed F)) L α := by
  obtain ⟨big,loc⟩ := RelayDeletion.current G (c x) (X_nn x) (Z_nn x) ha hl p.remove
    p.keep h.oriented (fun e he => (h.positive e he).le) h.small h.big F allow.1 allow.2
  exact ⟨h.oriented.subset RelayDeletion.subset,
    fun e he => h.membership e (RelayDeletion.subset he),
    fun e he => h.positive e (RelayDeletion.subset he),big,loc⟩

/-- One finite G works throughout. The lists and the sparse selections
tested against it can be changed independently, even at the same date. -/
def Works (x : State) (P : Set Lattice) (G : Finset Order) (A L α V ε : ℝ) : Prop :=
  (∀ F, Allowed x A F → Kept x P (without G (signed F)) L α) ∧
  (∀ S, RelaySource.Admissible S V →
    (∑' k, selected x S k) < ε * Z x)

theorem interval (p : Parameters A L α V ε) (arc : Arc u f s b) (ht : t ∈ Ioo s b)
    (ha : 0 ≤ A) (hl : 0 ≤ L) (hv : 0 ≤ V) (he : 0 < ε) (hm : 0 ≤ M)
    (hit : Surplus u s θ p.η M d p.γ p.D t) :
    ∃ G l r, t ∈ Ioo l r ∧ Ioo l r ⊆ Ioo s b ∧ ∀ y ∈ Ioo l r,
      Works (u y) (marked u s θ p.η M d y) G A L α V ε := by
  have hsmall := small_at_date hit p.pos.le p.hd hv p.sparse
  obtain ⟨R,inR,high⟩ := hit
  have pass (k) (hk : k ∈ R) : Current (u t) p.η (marked u s θ p.η M d t) k :=
    of_passing (occupied (inR k hk).1) (inR k hk).2
  have enough := surplus (u t) R p.eta.2 p.hk.le p.hd.le p.share p.room high
  have hx := X_nn (u t)
  obtain ⟨G,orient,mem,pos,strict,big⟩ := pruned (u t) R _ p.eta.2
    (by have := p.hk; positivity : 0 ≤ p.K * (1+X (u t))) pass enough
  have keys (e) (h : e ∈ G) := And.intro (inR _ (mem e h).1).1 (mem e h).2
  obtain ⟨l,r,hit,sub,stable⟩ := RelayOpen.interval arc ht hm G orient keys pos big strict
  have nb : Icc s b ∈ nhds t := mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self
  have le : ContinuousOn (fun y => 36 * V * energy (u y) * Brocot.slopeSize (u y))
      (Icc s b) := ((energy_cont arc).const_mul _).mul arc.slope_cont
  have gt := ((RelayOpen.Z_cont arc).const_mul (ε^2))
  have near := ((le.continuousAt nb).tendsto.eventually_lt
    (gt.continuousAt nb).tendsto hsmall).and (show ∀ᶠ y in nhds t, y ∈ Ioo l r from Ioo_mem_nhds hit.1 hit.2)
  obtain ⟨l',r',contains,inner⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  refine ⟨G,l',r',contains,fun _ h => sub (inner h).2,?_⟩
  intro y hy
  obtain ⟨orient',keys',pos',big',strict'⟩ := stable y (inner hy).2
  exact ⟨remove p ha hl ⟨orient',keys',pos',big',strict'⟩,
    fun _ sel => sparse hv he (inner hy).1 sel⟩


/-- A common interval for (59), the sparse test and the small ratio
in (64). The late start and the family are fixed before the list, the
receiving date and the earlier allocation are chosen. -/
def Window (a : State) (g : ℝ → State) (b H s θ M : ℝ) (d : ℕ)
    (A L α V ε : ℝ) (U : ℝ → ℝ) : Prop :=
  ∃ r e u η G l h, s ≤ r ∧ Prefix a g b H e u ∧ η ∈ Ioo (0 : ℝ) 1 ∧
    l < h ∧ Ioo l h ⊆ Ioo r e ∧ ∀ t ∈ Ioo l h,
      Works (u t) (marked u r θ η M d t) G A L α V ε ∧
      ∀ F, Allowed (u t) A F → ∀ S, RelayMotion.Selection S U r t →
        let I := inputs (without G (signed F))
        0 < RelayActual.demand u r t θ η M d I ∧
        RelayMotion.total (u t) I (RelayMotion.received u S r t) /
          RelayActual.demand u r t θ η M d I < ε

/-- Apply the adjustable form of (50) on attained prefixes. The
hypothesis is used for just one choice of η and β at one late start. -/
theorem application {U : ℝ → ℝ} {v : ℝ → State}
    (base : Prefix a g b H s v) (hb : 0 ≤ b)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H))
    (miss : forcedEndpoint g b H a = none) (B : RelayLate.Budget a g b H U)
    (ht : 0 < θ) (ha : 0 ≤ A) (hl : 0 ≤ L) (hv : 0 ≤ V) (hp : α ∈ Ioo (0 : ℝ) 1)
    (he : 0 < ε) (hm : 0 ≤ M) (hd : 0 < d)
    (excess : ∀ r w, s ≤ r → Prefix a g b H r w → ∀ η β : ℝ,
       η ∈ Ioo (0 : ℝ) 1 → β ∈ Ioo (0 : ℝ) 1 → Unbounded a g b H r θ η M d β) :
    Window a g b H s θ M d A L α V ε U := by
  obtain ⟨p⟩ := parameters ha hl hp he V
  obtain ⟨r,w,sr,pr,_,small⟩ := RelayActual.late base hb cg miss B ht hp.1 he
  have h := excess r w sr pr p.η p.β p.eta ⟨p.pos.trans p.gap,p.beta⟩
  obtain ⟨e,u,pu,t,hit,high⟩ := h.obtain_date pr.date.1
    ((Primitive.continuous3 cg).mono (Icc_subset_Icc_left hb)) p.hd.le p.gap
  obtain ⟨G,l,h',inside,sub,all⟩ := interval p (pu.arc.restrict pr.date.1 le_rfl)
    hit ha hl hv he hm high
  refine ⟨r,e,u,p.η,G,l,h',sr,pu,p.eta,inside.1.trans inside.2,sub,?_⟩
  intro y hy
  refine ⟨all y hy, ?_⟩
  intro F ok S sel
  have good := (all y hy).1 F ok
  have ry := (sub hy).1.le
  exact small y u (pu.restrict ⟨pr.date.1.trans ry,(sub hy).2.le⟩) ry S sel _ good.current
    p.η M d hd good.marked_inputs

end
end APulso.RelayInterval
