import APulso.ContactWitness
import APulso.ComplexCoastJoint
import APulso.StockCompact
import APulso.UniformZeros

/-! One finite list of derivatives and one bound on the number of
distinct zero dates. At launch the argument uses the half-plane test,
not a Taylor expansion of the initial data. -/

namespace APulso.Interference.Cosine.ComplexCoast
open APulso.Slice Contact Set Real
noncomputable section

variable {B δ T : ℝ}

/-- On any compact family within a common row bound, excluding a
permanently silent record suffices on every compact time interval. -/
theorem window {K : Set (ℤ → ℂ)} (compact : IsCompact K)
    (cap : ∀ c ∈ K, ∀ j, ‖c j‖ ≤ B)
    (heard : ∀ c ∈ K, ∃ t : ℝ, 0 < t ∧ order (path c) 0 t ≠ 0) (ht : 0 ≤ T) :
    (∃ N : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ c ∈ K, ∀ a ∈ Icc 0 T,
      ∃ n ≤ N, ε ≤ |order (path c) n a|) ∧
    (∃ L : ℕ, ∀ c ∈ K, ∀ S : Finset ℝ,
      (∀ a ∈ S, a ∈ Icc 0 T ∧ order (path c) 0 a = 0) → S.card ≤ L) := by
  have cont (n : ℕ) : ContinuousOn
      (fun q : (ℤ → ℂ) × ℝ => order (path q.1) n q.2) (K ×ˢ Icc 0 T) :=
    (order_joint B T n).mono (fun q hq => ⟨cap q.1 hq.1,hq.2⟩)
  have live (c) (hc : c ∈ K) (a) (ha : a ∈ Icc 0 T) : ∃ n, order (path c) n a ≠ 0 := by
    by_contra! flat
    obtain ⟨t,pos,ne⟩ := heard c hc
    exact ne (silence (cap c hc) ha.1 flat pos)
  constructor
  · rcases compact_alternative (compact.prod isCompact_Icc)
      (fun n q => order (path q.1) n q.2) cont with ⟨N,ε,pos,p⟩ | ⟨⟨c,a⟩,mem,flat⟩
    · exact ⟨N,ε,pos,fun c hc a ha => p (c,a) ⟨hc,ha⟩⟩
    obtain ⟨n,ne⟩ := live c mem.1 a mem.2
    exact (ne (flat n)).elim
  exact uniform_zero_count compact (fun n c => order (path c) n) cont
    (fun n c hc => order_rate (chain (cap c hc) T ht) n) live

def family (B δ : ℝ) := {c : ℤ → ℂ | (∀ j, ‖c j‖ ≤ B) ∧ visible c B δ}

theorem compact_family (B δ : ℝ) : IsCompact (family B δ) := by
  let K := {c : ℤ → ℂ | ∀ j, ‖c j‖ ≤ B}
  have disk : IsCompact K := by
    have disks := isCompact_pi_infinite (fun _ : ℤ => isCompact_closedBall (0 : ℂ) B)
    simpa [K,Set.pi,Metric.mem_closedBall] using disks
  have eq : family B δ = ⋂ t : ℝ, ⋂ (_ : 0 ≤ t),
      {c ∈ K | δ ≤ ‖scaled (path c) 0 t‖^2 + 4*(ceiling B)^2*exp (-t)} := by
    ext c
    simp only [family,visible,mem_ofPred_eq,mem_iInter]
    exact ⟨fun h t ht => ⟨h.1,h.2 t ht⟩,fun h => ⟨(h 0 le_rfl).1,fun t ht => (h t ht).2⟩⟩
  apply disk.of_isClosed_subset _ (fun _ h => h.1)
  rw [eq]
  refine isClosed_iInter fun t => isClosed_iInter fun ht =>
    disk.isClosed.isClosed_le continuousOn_const ?_
  have c : ContinuousOn (fun z => path z 0 t) K :=
    (row_joint B t 0).comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ h => ⟨h,ht,le_rfl⟩)
  simp only [scaled_eq]
  exact ((c.const_mul _).norm.pow 2).add continuousOn_const

theorem decisions (B : ℝ) (pos : 0 < δ) :
    (∃ N : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ c ∈ family B δ, ∀ a ∈ Icc 0 (deadline B δ),
      ∃ n ≤ N, ε ≤ |order (path c) n a|) ∧
    (∃ L : ℕ, ∀ c ∈ family B δ, ∀ S : Finset ℝ,
      (∀ a ∈ S, 0 ≤ a ∧ order (path c) 0 a = 0) → S.card ≤ L) := by
  have nn : 0 ≤ deadline B δ := by unfold deadline; positivity
  have live (c) (hc : c ∈ family B δ) : ∃ t : ℝ, 0 < t ∧ order (path c) 0 t ≠ 0 :=
    ⟨_,lt_of_le_of_lt nn (lt_add_one _),(after_deadline hc.1 pos hc.2 (lt_add_one _)).ne⟩
  obtain ⟨p,L,bound⟩ := window (compact_family B δ) (fun _ h => h.1) live nn
  refine ⟨p,L,fun c hc S roots => bound c hc S ?_⟩
  intro a ha
  obtain ⟨nonneg,zero⟩ := roots a ha
  exact ⟨⟨nonneg,le_of_not_gt fun late => (after_deadline hc.1 pos hc.2 late).ne zero⟩,zero⟩

end
end APulso.Interference.Cosine.ComplexCoast
