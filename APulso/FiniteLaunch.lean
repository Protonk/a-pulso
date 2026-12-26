import APulso.CarryReflection
import APulso.ClusterPacket
import APulso.FiniteField
import APulso.StripCoast

/-! Both launch families are trigonometric polynomials. The support
bound is needed at preparation only. -/

namespace APulso.Slice
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
noncomputable section

theorem FiniteField.harmonic (p : Wave.Mode) (c : ℂ) : FiniteField (Wave.harmonic p c) :=
  ⟨{p.k,-p.k}, fun _ h => Wave.rows_off _ _ h⟩

theorem FiniteField.sum {ι : Type*} (f : ι → State) (s : Finset ι)
    (h : ∀ i, FiniteField (f i)) : FiniteField (sumState f s) := by
  unfold FiniteField at h
  choose support off using h
  refine ⟨s.biUnion support, fun k hk => ?_⟩
  rw [sumState_val,Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => off i k fun hki =>
    hk (Finset.mem_biUnion.mpr ⟨i,hi,hki⟩)

theorem FiniteField.mirror {x w : State} (hx : FiniteField x) (hw : FiniteField w) :
    FiniteField (Vertical.mirror x w) := by
  obtain ⟨S,off⟩ := hx
  obtain ⟨T,away⟩ := hw
  refine ⟨S ∪ T,fun k hk => ?_⟩
  simp only [Finset.mem_union,not_or] at hk
  simp [Vertical.mirror,Lifetime.stateDifference,off k hk.1,away k hk.2]

variable {K N m : ℕ} {ι : Type} [Fintype ι] {q : ι → ℕ}

theorem start_finite (hk : 0 < K) (hn : 0 < N) (m : ℕ) (b c : ℝ) :
    FiniteField (start hk hn m b c) :=
  (FiniteField.harmonic _ _).add ((FiniteField.harmonic _ _).add (FiniteField.harmonic _ _))

theorem stream_finite (hq : ∀ i, 0 < q i) (b t : ℝ) :
    FiniteField (stream hq b t) :=
  FiniteField.sum _ _ (fun _ => FiniteField.harmonic _ _)

theorem basePacket_finite (c : ℂ) : FiniteField (basePacket c) :=
  FiniteField.harmonic _ _

theorem packet_finite (L : ℕ) (a : Option (Fin m) → ℂ) :
    FiniteField (packet L a) :=
  FiniteField.sum _ _ (fun _ => FiniteField.harmonic _ _)

theorem launch_finite (hq : ∀ i, 0 < q i) (b : ℝ) (L : ℕ) (a : Option (Fin m) → ℂ) :
    FiniteField (addKick (stream hq b 0) (packet L a)) :=
  (stream_finite hq b 0).add (packet_finite L a)

end
end APulso.Slice
