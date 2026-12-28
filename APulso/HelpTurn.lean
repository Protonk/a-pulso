import APulso.HelpPhase

/-! Turn one pair to give a new earliest sign. Keep the previous
observations, the initial spectrum and the entire central velocity. -/

namespace APulso.Interference.Cosine.Profile
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open APulso.Brocot Set Filter Topology
noncomputable section

variable {p : Profile} {m l : ℕ} {T : ℝ}

def adjust (p : Profile) (m : ℕ) (s : ℝ) := turn (p.point m) s / pivot m

theorem Ready.adjust_limit (h : p.Ready (m+1)) (hm : 2 ≤ m) :
    Tendsto (p.adjust m) (𝓝 0) (𝓝 0) := by
  unfold adjust
  simpa only [zero_div] using
    (turn_cont _ (h.free m hm (by omega)).2).div_const (pivot m)

theorem Ready.adjust_order (h : p.Ready (m+1)) (s : ℝ) :
    (p.edit (m+1) (p.adjust m s)).order m 0 = s := by
  rw [next_order,h.quiet m (by omega),h.core.occupied,zero_add,adjust]
  simp only [Complex.ofReal_one,star_one,one_mul,pivot,
    mul_div_cancel₀ _ (show (-Complex.I)^(m+1) ≠ 0 from pivot_ne m)]
  simp [turn]

theorem Ready.adjust_norm (h : p.Ready (m+1)) (hm : 2 ≤ m) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ k,
      ‖(p.edit (m+1) (p.adjust m s)).state.val k‖ = ‖p.state.val k‖ := by
  obtain ⟨opp,pos⟩ := h.free m hm (by omega)
  filter_upwards [turn_length _ pos] with s eq k
  have same : ‖p.c (-((m+1:ℕ):ℤ)) + p.adjust m s‖ = ‖p.c (-((m+1:ℕ):ℤ))‖ := by
    have e (a : ℂ) : ‖pivot m * a‖ = ‖a‖ := by rw [norm_mul,pivot_norm,one_mul]
    rw [← e, mul_add,adjust,mul_div_cancel₀ _ (pivot_ne m)]
    exact eq.trans (e _)
  apply norm_at _ k
  intro j
  unfold edit
  dsimp only
  split_ifs with a _ b
  · omega
  · rw [a,sub_zero]; exact same
  · rw [b,opp,add_zero,show -p.c (-((m+1:ℕ):ℤ)) - p.adjust m s =
        -(p.c (-((m+1:ℕ):ℤ)) + p.adjust m s) by ring,norm_neg,same,norm_neg]
  · simp

/-- A strict coefficient tolerance can always be retained. Only two
indices change, so only two positive margins are needed. -/
def Close (ref p : Profile) (η : ℝ) := ∀ j, ‖p.c j - ref.c j‖ < η

theorem Close.keep {ref : Profile} {η : ℝ} (h : ref.Close p η) (r : ℕ) :
    ∀ᶠ w in 𝓝 (0:ℂ), ref.Close (p.edit r w) η := by
  have each (j : ℤ) : ∀ᶠ w in 𝓝 (0:ℂ), ‖(p.edit r w).c j - ref.c j‖ < η := by
    have c : Continuous (fun w => ‖(p.edit r w).c j - ref.c j‖) := by
      unfold edit
      dsimp only
      split_ifs <;> fun_prop
    apply (c.tendsto 0).eventually_lt_const
    simpa [edit] using h j
  filter_upwards [each (-(r:ℤ)),each r] with w l b j
  by_cases a : j = -(r:ℤ)
  · exact a.symm ▸ l
  by_cases e : j = (r:ℤ)
  · exact e.symm ▸ b
  simpa [edit,a,e] using h j

/-- A record includes the work signs between the observation dates. -/
structure Record (ref p : Profile) (T : ℝ) (times : Fin l → ℝ) (bits : Fin l → Bool) : Prop where
  film : ∀ t, 0 ≤ t → (p.coast t).val (V 0) = (ref.coast t).val (V 0)
  norm : ∀ k, ‖p.state.val k‖ = ‖ref.state.val k‖
  growing : ∀ t ∈ Ioc 0 T, 0 < gain (p.coast t) (V 0)
  giving : p.Opposite T
  seen : ∀ i, p.Sees (times i) (bits i)

variable {ref : Profile} {η : ℝ} {times : Fin l → ℝ} {bits : Fin l → Bool}

theorem Ready.turn_one (h : p.Ready (m+1)) (hm : 2 ≤ m)
    (hT : T ≤ 1) (dates : ∀ i, 0 < times i) (record : Record ref p T times bits)
    (close : ref.Close p η) (bit : Bool) :
    ∃ q : Profile, q.Ready m ∧ Record ref q T times bits ∧ ref.Close q η ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), q.Sees t bit := by
  have keep : ∀ᶠ s in 𝓝 (0:ℝ),
      Record ref (p.edit (m+1) (p.adjust m s)) T times bits ∧
      ref.Close (p.edit (m+1) (p.adjust m s)) η := by
    have lim := h.adjust_limit hm
    have seen : ∀ᶠ w in 𝓝 (0:ℂ), ∀ i, (p.edit (m+1) w).Sees (times i) (bits i) :=
      eventually_all.mpr fun i => p.keep_seen _ (dates i).le (record.seen i)
    filter_upwards [h.adjust_norm hm,lim.eventually (p.keep_opposite _ hT record.giving),
      lim.eventually seen,lim.eventually (close.keep _)] with s norm giving tested near
    refine ⟨?_,near⟩
    refine ⟨fun t ht => (p.edit_film _ _ _ ht).trans (record.film t ht),
      fun k => (norm k).trans (record.norm k),?_,giving,tested⟩
    intro t ht
    rw [p.edit_gain _ _ _ ht.1.le]
    exact record.growing t ht
  have at_zero (s : ℝ) := h.keep hm (Nat.le_succ _) (p.adjust m s)
  cases bit
  · obtain ⟨s,hs,ok⟩ := ((show ∀ᶠ s in 𝓝[<] (0:ℝ), s < 0 from self_mem_nhdsWithin).and
      (keep.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨_,at_zero s,ok.1,ok.2,negative _ (at_zero s).quiet ((h.adjust_order s).trans_lt hs)⟩
  · obtain ⟨s,hs,ok⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
      (keep.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨_,at_zero s,ok.1,ok.2,positive _ (at_zero s).quiet ((show 0 < s from hs).trans_eq
      (h.adjust_order s).symm)⟩

end
end APulso.Interference.Cosine.Profile
