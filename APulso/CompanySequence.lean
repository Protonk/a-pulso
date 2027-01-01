import APulso.CompanyCount
import APulso.TallySequence

/-! After each block, include its entire past in the next inventory.
The requests can grow with the number of rows already retired. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

structure CompanyRequest where
  multiple : ℝ
  tolerance : ℝ
  error : ℝ
  erase : ℕ
  classes : ℕ
  rate : ℝ
  large : 1 ≤ multiple
  relative : tolerance ∈ Ioo (0:ℝ) 1
  accuracy : error ∈ Ioo (0:ℝ) 1

/-- One block measured against the record through b₀. -/
def RecordedBlock (u g : ℝ → State) (s r b₀ T η μ δ κ χ : ℝ)
    (req : CompanyRequest) (z : ReadingBlock) : Prop :=
  let A := req.multiple
  let l := req.tolerance
  let ε := req.error
  let k := req.erase
  ∃ V B E, Orders u g s b₀ T V B A l ε k ∧
    (∀ {i x}, x ∈ Ioo b₀ T → E i < ‖(u x).val i‖^2 → EarlierOrder u g s b₀ x B A l ε k i) ∧
    CompanyBlock u g r z.a z.t z.b T η μ δ κ χ req.rate E
      (fun i t => historyCost B A k (u t) i) l z.rows req.classes

/-- At each step choose a block and the additional names to retire
together. The next step sees all those names and the entire block. -/
theorem retirements_with {r T : ℝ} (rt : r < T) (H : Finset Lattice)
    (c : ℕ → ℝ) (hc : ∀ n, c n < T)
    (mark : ℕ → Finset Lattice → ℝ → ReadingBlock → Finset Lattice → Prop)
    (step : ∀ n (G : Finset Lattice) b₀, b₀ ∈ Ico r T →
      ∃ z : ReadingBlock, ∃ D, b₀ < z.a ∧ z.a < z.t ∧ z.t < z.b ∧ z.b < T ∧
        Disjoint z.rows (G ∪ G.image (fun p => -p)) ∧ mark n G b₀ z D) :
    ∃ inputs : ℕ → Finset Lattice, ∃ f : ℕ → ReadingBlock,
    ∃ retired : ℕ → Finset Lattice, ∃ old : ℕ → ℝ,
      retired 0 = H ∧ ∀ n,
        retired (n+1) = retired n ∪ (f n).rows ∪ inputs n ∧
        (f n).b ≤ old (n+1) ∧ r ≤ old n ∧ c n ≤ old n ∧ old n < (f n).a ∧
        (f n).a < (f n).t ∧ (f n).t < (f n).b ∧ (f n).b < T ∧
        Disjoint (f n).rows (retired n ∪ (retired n).image (fun p => -p)) ∧
        mark n (retired n) (old n) (f n) (inputs n) := by
  let Stage := Ico r T × Finset Lattice
  let endOfFilm (n : ℕ) (x : Stage) := max (x.1 : ℝ) (c n)
  have live (n : ℕ) (x : Stage) : endOfFilm n x ∈ Ico r T :=
    ⟨x.1.property.1.trans (le_max_left ..),max_lt x.1.property.2 (hc n)⟩
  have ready (n : ℕ) (x : Stage) := step n x.2 _ (live n x)
  choose pick input hp using ready
  have inside (n : ℕ) (x : Stage) : (pick n x).b ∈ Ico r T := by
    obtain ⟨xa,at',tb,bt,_⟩ := hp n x
    exact ⟨(live n x).1.trans (xa.trans (at'.trans tb)).le,bt⟩
  let stage : ℕ → Stage := Nat.rec (motive := fun _ => Stage) (⟨r,le_rfl,rt⟩,H)
    (fun n x => (⟨(pick n x).b,inside n x⟩,x.2 ∪ (pick n x).rows ∪ input n x))
  refine ⟨fun n => input n (stage n),fun n => pick n (stage n),
    fun n => (stage n).2,fun n => endOfFilm n (stage n),rfl,fun n => ?_⟩
  exact ⟨rfl,le_max_left ..,(live n _).1,le_max_right ..,hp n (stage n)⟩

/-- The extra list D can depend on the actual witnesses of this block. -/
private theorem inventories_with {u g : ℝ → State} {s r T : ℝ}
    (run : Run u g s T) (hr : r ∈ Ico s T) (miss : ¬ Joins u g s T) :
    ∃ η μ δ κ χ : ℝ, 0 < η ∧ 0 < μ ∧ 0 < δ ∧ 0 < κ ∧ 0 < χ ∧
      ∀ H : Finset Lattice, ∀ c : ℕ → ℝ, (∀ n, c n < T) →
      ∀ ask : ℕ → Finset Lattice → CompanyRequest,
      ∀ mark : ℕ → Finset Lattice → ℝ → ReadingBlock → Finset Lattice → Prop,
      (∀ n H b₀ (z : ReadingBlock), b₀ < z.a → z.b < T →
        RecordedBlock u g s r b₀ T η μ δ κ χ (ask n H) z → ∃ D, mark n H b₀ z D) →
      ∃ inputs : ℕ → Finset Lattice, ∃ f : ℕ → ReadingBlock,
      ∃ retired : ℕ → Finset Lattice, ∃ old : ℕ → ℝ,
        retired 0 = H ∧ ∀ n,
          retired (n+1) = retired n ∪ (f n).rows ∪ inputs n ∧
          (f n).b ≤ old (n+1) ∧ r ≤ old n ∧ c n ≤ old n ∧ old n < (f n).a ∧
          (f n).a < (f n).t ∧ (f n).t < (f n).b ∧ (f n).b < T ∧
          Disjoint (f n).rows (retired n ∪ (retired n).image (fun p => -p)) ∧
          mark n (retired n) (old n) (f n) (inputs n) := by
  obtain ⟨η,μ,δ,κ,χ,ep,mp,dp,kp,xp,next⟩ := missed_orders run hr miss
  refine ⟨η,μ,δ,κ,χ,ep,mp,dp,kp,xp,fun H c hc ask mark more =>
    retirements_with hr.2 H c hc mark ?_⟩
  intro n G b₀ ready
  let req := ask n G
  obtain ⟨V,B,E,orders,prior,choose⟩ := next _ ⟨hr.1.trans ready.1,ready.2⟩
    _ req.large _ req.relative _ req.accuracy req.erase
  obtain ⟨a,t,b,late,at',tb,bt,F,fresh,block⟩ := choose _ ready G req.classes req.rate
  have za := (max_lt_iff.mp late).1
  obtain ⟨D,hd⟩ := more n G _ ⟨a,t,b,F⟩ za bt ⟨V,B,E,orders,prior,block⟩
  exact ⟨⟨a,t,b,F⟩,D,za,at',tb,bt,fresh,hd⟩

/-- The old film includes every previous block and a prescribed cutoff.
All the nested receipts for this block occur after that cutoff. -/
theorem missed_inventories {u g : ℝ → State} {s r T : ℝ}
    (run : Run u g s T) (hr : r ∈ Ico s T) (miss : ¬ Joins u g s T) :
    ∃ η μ δ κ χ : ℝ, 0 < η ∧ 0 < μ ∧ 0 < δ ∧ 0 < κ ∧ 0 < χ ∧
      ∀ H : Finset Lattice, ∀ c : ℕ → ℝ, (∀ n, c n < T) →
      ∀ ask : ℕ → Finset Lattice → CompanyRequest,
      ∃ f : ℕ → ReadingBlock, ∃ retired : ℕ → Finset Lattice, ∃ old : ℕ → ℝ,
        retired 0 = H ∧ ∀ n,
          retired (n+1) = retired n ∪ (f n).rows ∧
          (f n).b ≤ old (n+1) ∧ r ≤ old n ∧ c n ≤ old n ∧ old n < (f n).a ∧
          (f n).a < (f n).t ∧ (f n).t < (f n).b ∧ (f n).b < T ∧
          Disjoint (f n).rows (retired n ∪ (retired n).image (fun p => -p)) ∧
          RecordedBlock u g s r (old n) T η μ δ κ χ (ask n (retired n)) (f n) := by
  obtain ⟨η,μ,δ,κ,χ,ep,mp,dp,kp,xp,next⟩ := inventories_with run hr miss
  refine ⟨η,μ,δ,κ,χ,ep,mp,dp,kp,xp,fun H c hc ask => ?_⟩
  obtain ⟨D,f,R,o,init,step⟩ := next H c hc ask
    (fun n G b₀ z D => D = ∅ ∧ RecordedBlock u g s r b₀ T η μ δ κ χ (ask n G) z)
    (fun _ _ _ _ _ _ h => ⟨∅,rfl,h⟩)
  refine ⟨f,R,o,init,fun n => ?_⟩
  obtain ⟨add,film,hr,deadline,start,early,late,stop,free,empty,h⟩ := step n
  exact ⟨by rw [add,empty,Finset.union_empty],film,hr,deadline,start,early,late,stop,free,h⟩

open Real

/-- D consists of the input names of the seven orders for each
sampled output at both observation dates. They avoid the sample F
and all previous names H. Other members of S can occur among them. -/
def SampledBlock (u g : ℝ → State) (s r b₀ T η μ δ κ χ : ℝ)
    (req : CompanyRequest) (H : Finset Lattice) (f : ReadingBlock) (D : Finset Lattice) : Prop :=
  let A := req.multiple
  let l := req.tolerance
  let ε := req.error
  let k := req.erase
  let cls := fun p => ({p,-p} : Finset Lattice)
  ∃ V B E, Orders u g s b₀ T V B A l ε k ∧
    (∀ {i x}, x ∈ Ioo b₀ T → E i < ‖(u x).val i‖^2 → EarlierOrder u g s b₀ x B A l ε k i) ∧
    CompanyBlock u g r f.a f.t f.b T η μ δ κ χ req.rate E
      (fun i t => historyCost B A k (u t) i) l f.rows req.classes ∧
    ∃ L, 1 ≤ L ∧ ∃ z, ∃ S ⊆ f.rows, req.classes < (S.image cls).card ∧
      CompanyReading u g r f.a f.t f.b L δ req.rate E (fun i t => historyCost B A k (u t) i) l z S ∧
      μ < √(f.t-f.a) * (∑ i ∈ f.rows, receiving u g r z.1 i) ∧
      μ < √(f.b-f.t) * (∑ i ∈ f.rows, matched u g r z.2 i) ∧
      κ*(L*√(f.b-f.t)) ≤ score u f.t f.b ∧
      χ*(∑ i ∈ f.rows, receiving u g r z.1 i) ≤ L^3*(∑ i ∈ S, receiving u g r z.1 i) ∧
      χ*(∑ i ∈ f.rows, matched u g r z.2 i) ≤ L^3*(∑ i ∈ S, matched u g r z.2 i) ∧
      ∃ F ⊆ S, F.card = req.classes ∧ (F.image cls).card = req.classes ∧
        HistoryUsing u g s b₀ A V B (F ×ˢ (Finset.univ : Finset Bool)) (H ∪ F) Prod.fst
          (fun j => if j.2 then z.1 else z.2) Prod.snd D ∧
        (D.image cls).card = 28 * req.classes ∧ Disjoint (D.image cls) ((H ∪ F).image cls)

/-- Count j distinct sampled outputs with m new input classes per
output. Unsampled rows are allowed to occur among those inputs. -/
theorem ReadingBlock.new_classes {f : ReadingBlock} {H F D : Finset Lattice} {j m : ℕ}
    (free : Disjoint f.rows (H ∪ H.image (fun p => -p))) (sub : F ⊆ f.rows)
    (size : (F.image fun p => ({p,-p} : Finset Lattice)).card = j)
    (count : (D.image fun p => ({p,-p} : Finset Lattice)).card = m*j)
    (apart : Disjoint (D.image fun p => ({p,-p} : Finset Lattice))
      ((H ∪ F).image fun p => ({p,-p} : Finset Lattice))) :
    let cls := fun p => ({p,-p} : Finset Lattice)
    (H.image cls).card + (m+1)*j ≤ ((H ∪ f.rows ∪ D).image cls).card := by
  let cls := fun p => ({p,-p} : Finset Lattice)
  have off : Disjoint (H.image cls) (F.image cls) := by
    refine Finset.disjoint_left.mpr ?_
    intro c hc hd
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hd
    apply Finset.disjoint_left.mp free (sub hq)
    have mem : q ∈ cls p := eq ▸ (show q ∈ cls q from Finset.mem_insert_self ..)
    rcases Finset.mem_insert.mp mem with he|he
    · exact Finset.mem_union_left _ (he.symm ▸ hp)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,hp,(Finset.mem_singleton.mp he).symm⟩)
  have incl : H ∪ F ∪ D ⊆ H ∪ f.rows ∪ D :=
    Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _) sub)
      (Finset.Subset.refl _)
  refine le_trans ?_ (Finset.card_le_card (Finset.image_subset_image incl (f := cls)))
  rw [Finset.image_union,Finset.card_union_of_disjoint apart.symm,Finset.image_union,
    Finset.card_union_of_disjoint off,size,count,Nat.succ_mul,Nat.add_comm (m*j),Nat.add_assoc]

/-- Count the sampled outputs and their inputs once each up to
reflection. The unsampled rows can contribute more classes. -/
theorem SampledBlock.new_classes {u g : ℝ → State} {s r b₀ T η μ δ κ χ : ℝ}
    {req : CompanyRequest} {H D : Finset Lattice} {f : ReadingBlock}
    (h : SampledBlock u g s r b₀ T η μ δ κ χ req H f D)
    (free : Disjoint f.rows (H ∪ H.image (fun p => -p))) :
    let cls := fun p => ({p,-p} : Finset Lattice)
    (H.image cls).card + 29*req.classes ≤ ((H ∪ f.rows ∪ D).image cls).card := by
  obtain ⟨_,_,_,_,_,_,_,_,_,S,sub,_,_,_,_,_,_,_,F,chosen,_,size,_,count,apart⟩ := h
  exact ReadingBlock.new_classes free (chosen.trans sub) size count apart

/-- Retire every sampled input as well as every row on the list.
The number of erasures may be increased at each step to cover the
retired and sampled keys, in either sign and either input slot. -/
theorem missed_retirements {u g : ℝ → State} {s r T : ℝ}
    (run : Run u g s T) (hr : r ∈ Ico s T) (miss : ¬ Joins u g s T) :
    ∃ η μ δ κ χ : ℝ, 0 < η ∧ 0 < μ ∧ 0 < δ ∧ 0 < κ ∧ 0 < χ ∧
      ∀ H : Finset Lattice, ∀ c : ℕ → ℝ, (∀ n, c n < T) →
      ∀ ask : ℕ → Finset Lattice → CompanyRequest,
      (∀ n G, 4*(G.card + 29*(ask n G).classes) ≤ (ask n G).erase) →
      ∃ inputs : ℕ → Finset Lattice, ∃ f : ℕ → ReadingBlock,
      ∃ retired : ℕ → Finset Lattice, ∃ old : ℕ → ℝ,
        retired 0 = H ∧ ∀ n,
          retired (n+1) = retired n ∪ (f n).rows ∪ inputs n ∧
          (f n).b ≤ old (n+1) ∧ r ≤ old n ∧ c n ≤ old n ∧ old n < (f n).a ∧
          (f n).a < (f n).t ∧ (f n).t < (f n).b ∧ (f n).b < T ∧
          Disjoint (f n).rows (retired n ∪ (retired n).image (fun p => -p)) ∧
          SampledBlock u g s r (old n) T η μ δ κ χ (ask n (retired n)) (retired n) (f n) (inputs n) := by
  obtain ⟨η,μ,δ,κ,χ,ep,mp,dp,kp,xp,next⟩ := inventories_with run hr miss
  refine ⟨η,μ,δ,κ,χ,ep,mp,dp,kp,xp,fun H c hc ask budget => ?_⟩
  refine next H c hc ask (fun n G b₀ => SampledBlock u g s r b₀ T η μ δ κ χ (ask n G) G) ?_
  intro n G b₀ f start stop h
  obtain ⟨V,B,E,orders,prior,block⟩ := h
  obtain ⟨_,L,_,_,_,lo,_,_,_,_,_,_,z,_,read,many,left,right,paid,first,second⟩ := block.paid
  obtain ⟨F,sub,size,distinct⟩ := sample_classes many
  have history := read.fresh_history orders prior start.le stop.le G F sub
    (by rw [size]; exact budget n G)
  obtain ⟨D,used,count,off⟩ := history.count
  refine ⟨D,V,B,E,orders,prior,block,L,lo,z,_,Finset.filter_subset ..,many,read,
    left,right,paid,first,second,F,sub,size,distinct,used,?_,off⟩
  rw [count,Finset.card_product,size,Finset.card_univ,Fintype.card_bool]
  omega

end
end APulso.CutFlow
