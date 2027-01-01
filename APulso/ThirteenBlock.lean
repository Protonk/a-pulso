import APulso.ThirteenInputs
import APulso.HistoryWindow

/-! Choose the allowance for a single attained window. After the band
passes the two bills on that window, sample both signs at the dates
of the same company reading. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Finset Real Set
noncomputable section

/-- The company S pays the rates at z. The sample F consists of one
representative of each of j classes in S. Only the choices of orders
need to depend on the list H of forbidden inputs. -/
def ThirteenReading (u g : ℝ → State) (s r b₀ a t b A l μ δ κ χ M : ℝ)
    (V B C E : Lattice → ℝ) (k : ℕ) (G : Finset Lattice) (j : ℕ) : Prop :=
  ∃ L, 1 ≤ L ∧ ∃ z, ∃ S ⊆ G, j < (S.image fun p => ({p,-p} : Finset Lattice)).card ∧
    CompanyReading u g r a t b L δ M E (fun i x => historyCost C A k (u x) i) l z S ∧
    μ < √(t-a) * (∑ i ∈ G, receiving u g r z.1 i) ∧
    μ < √(b-t) * (∑ i ∈ G, matched u g r z.2 i) ∧
    κ*(L*√(b-t)) ≤ score u t b ∧
    χ*(∑ i ∈ G, receiving u g r z.1 i) ≤ L^3*(∑ i ∈ S, receiving u g r z.1 i) ∧
    χ*(∑ i ∈ G, matched u g r z.2 i) ≤ L^3*(∑ i ∈ S, matched u g r z.2 i) ∧
    ∃ F ⊆ S, F.card = j ∧ (F.image fun p => ({p,-p} : Finset Lattice)).card = j ∧
      ∀ H : Finset Lattice, 4*(H.card + 53*j) ≤ k →
        ∃ D, ThirteenUsing u g s b₀ A V B C (F ×ˢ (Finset.univ : Finset Bool)) (H ∪ F) Prod.fst
          (fun m => if m.2 then z.1 else z.2) Prod.snd D ∧
          (D.image fun p => ({p,-p} : Finset Lattice)).card = 52 * j ∧
          Disjoint (D.image fun p => ({p,-p} : Finset Lattice))
            ((H ∪ F).image fun p => ({p,-p} : Finset Lattice))

variable {u g : ℝ → State} {s r b₀ a t b T A l ε η μ δ κ χ M σ Q K α P : ℝ}
    {V B C E : Lattice → ℝ} {k j : ℕ} {G : Finset Lattice}

theorem CompanyBlock.thirteen
    (block : CompanyBlock u g r a t b T η μ δ κ χ M E (fun i x => historyCost C A k (u x) i) l G j)
    (orders : Orders u g s b₀ T V B A l ε k) (top : Orders u g s b₀ T V C A l ε k)
    (prior : ∀ {i x}, x ∈ Ioo a b → Above C A (u x) i → EarlierOrder u g s b₀ x B A l ε k i)
    (stop : b ≤ T) :
    ThirteenReading u g s r b₀ a t b A l μ δ κ χ M V B C E k G j := by
  obtain ⟨_,L,_,_,_,lo,_,_,_,_,_,_,z,_,read,many,receipt,giving,score,left,right⟩ := block.paid
  obtain ⟨F,fs,size,classes⟩ := sample_classes many
  refine ⟨L,lo,z,_,Finset.filter_subset ..,many,read,receipt,giving,score,left,right,F,fs,size,classes,?_⟩
  intro H budget
  obtain ⟨D,used,count,free⟩ := read.thirteen orders top prior stop H F fs (by rwa [size])
  exact ⟨D,used,by rwa [size] at count,free⟩

/-- Choose the deadline before the inventory, allowance and window.
The window (c,d] can contain many candidate bands. Fix the allowance
C on that window before testing the bills of a particular band. -/
theorem thirteen_of_guarded_band (run : Run u g s T) (hr : r ∈ Ico s T)
    (co : 1 ≤ Q) (kk : 0 < K) (sp : 0 < σ) (ap : 0 < α) (kp : 0 < κ) (pp : 0 < P) :
    ∃ η μ δ χ : ℝ, 0 < η ∧ 0 < μ ∧ 0 < δ ∧ 0 < χ ∧
      ∀ (j : ℕ) (M : ℝ), ∃ w < T, ∀ {b₀ A l ε : ℝ} {k : ℕ} {V B : Lattice → ℝ},
        Orders u g s b₀ T V B A l ε k →
        (∀ i ≠ 0, 2*k/(l^2*length i^2) * (∫ x in b₀..T, Brocot.inputSquares (u x) i) ≤ B i^2) →
        ∀ c d, b₀ ≤ c → c ≤ d → d < T →
        ∃ C, Orders u g s b₀ T V C A l ε k ∧ (∀ i, B i ≤ C i) ∧
          (∀ i, ε*C i^2 ≤ windowCost u B c d l i) ∧
          (∀ {i x}, x ∈ Ioc c d → Above C A (u x) i → EarlierOrder u g s b₀ x B A l ε k i) ∧
          ∀ {a t b L N Z D : ℝ} {G : Finset Lattice}, w < a → Ioo a b ⊆ Ioc c d →
            GuardedBand u g r a t b T σ L Q K α N Z D (fun i x => historyCost C A k (u x) i) l G →
            κ*(L*√(b-t)) ≤ score u t b → P ≤ N*Z →
            CompanyBlock u g r a t b T η μ δ κ χ M 0 (fun i x => historyCost C A k (u x) i) l G j ∧
            ThirteenReading u g s r b₀ a t b A l μ δ κ χ M V B C 0 k G j := by
  obtain ⟨η,μ,δ,χ,ep,mp,dp,xp,next⟩ := companies_of_guarded_band run hr co kk sp ap kp pp
  refine ⟨η,μ,δ,χ,ep,mp,dp,xp,?_⟩
  intro j M
  obtain ⟨w,wt,close⟩ := next j M
  refine ⟨w,wt,?_⟩
  intro b₀ A l ε k V B orders list c d start cd stop
  obtain ⟨C,top,big,cap,prior⟩ := orders.window list start cd stop
  refine ⟨C,top,big,cap,prior,?_⟩
  intro a t b L N Z D G late cover band score floor
  have block := close (E := 0) late band top.bandError orders.fraction score floor
    (fun i _ => div_nonneg (mul_nonneg sp.le (sq_nonneg _)) (by norm_num))
  exact ⟨block,block.thirteen orders top (fun hx => prior (cover hx)) band.attained.le⟩

end
end APulso.CutFlow
