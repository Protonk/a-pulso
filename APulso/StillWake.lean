import APulso.StillJet

/-! A nonzero right derivative of finite order gives a surviving
signal at every sufficiently short positive delay. -/

namespace APulso.Slice
open Set Filter
open scoped Topology
noncomputable section

variable {z : ℤ → ℝ → ℂ} {K N b H : ℝ} {m : ℕ}

/-- If the first nonzero right derivative is positive, the lower
derivatives are all positive on a common right neighbourhood. -/
theorem positive_ladder {g : ℕ → ℝ → ℝ} (live : 0 < H)
    (cg : ∀ l, ContinuousOn (g l) (Ico 0 H))
    (dg : ∀ l, ∀ t ∈ Ico 0 H, HasDerivWithinAt (g l) (g (l+1) t) (Ioi t) t)
    (quiet : ∀ l < m, g l 0 = 0) (hit : 0 < g m 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ l ≤ m, 0 < g l t := by
  have top : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < g m t := by
    have localCont : ContinuousWithinAt (g m) (Ioi 0) 0 :=
      (cg m 0 ⟨le_rfl,live⟩).mono_of_mem_nhdsWithin (by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds live)]
          with t ht htH using ⟨le_of_lt ht,htH⟩)
    exact localCont.eventually (lt_mem_nhds hit)
  obtain ⟨δ,hδ,good⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp top
  have descend (k l : ℕ) (hl : l + k = m) :
      ∀ t ∈ Ioo 0 δ, t < H → 0 < g l t := by
    induction k generalizing l with
    | zero =>
      intro t ht _
      rw [show l = m by omega]
      exact good ht
    | succ k ih =>
      intro t ht lt
      have sub : Icc 0 t ⊆ Ico 0 H := fun _ hx => ⟨hx.1,hx.2.trans_lt lt⟩
      have upper := (cg (l+1)).mono sub
      have deriv := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1.le
        ((cg l).mono sub) (f' := g (l+1)) (fun x hx => dg l x (sub ⟨hx.1.le,hx.2.le⟩))
        (upper.intervalIntegrable_of_Icc ht.1.le)
      have low : g l 0 = 0 := quiet l (by omega)
      rw [low,sub_zero] at deriv
      rw [← deriv]
      have pos := ih (l+1) (by omega)
      exact intervalIntegral.integral_pos ht.1 upper
        (fun _ hx => (pos _ ⟨hx.1,hx.2.trans_lt ht.2⟩ (hx.2.trans_lt lt)).le)
        ⟨t,⟨ht.1.le,le_rfl⟩,pos t ht lt⟩
  filter_upwards [Ioo_mem_nhdsGT hδ, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds live)]
    with t ht htH l hl using descend (m-l) l (by omega) t ht htH

/-- Project onto the first nonzero derivative. On a common small
interval the projected derivatives of every lower order are positive. -/
theorem jet_positive {f : ℝ → ℂ} (live : 0 < H)
    (cont : ∀ n, ContinuousOn (jet n f) (Ico 0 H))
    (law : ∀ n, ∀ t ∈ Ico 0 H,
      HasDerivWithinAt (jet n f) (jet (n+1) f t) (Ici t) t)
    (quiet : ∀ l < m, jet l f 0 = 0) (hit : jet m f 0 ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ l ≤ m, 0 < (jet l f t / jet m f 0).re := by
  let g (l : ℕ) (t : ℝ) := (jet l f t / jet m f 0).re
  have cg (l : ℕ) : ContinuousOn (g l) (Ico 0 H) :=
    Complex.continuous_re.comp_continuousOn ((cont l).div_const _)
  have dg (l : ℕ) (t : ℝ) (ht : t ∈ Ico 0 H) :
      HasDerivWithinAt (g l) (g (l+1) t) (Ioi t) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t
      ((law l t ht).Ioi_of_Ici.div_const _)
  exact positive_ladder live cg dg (fun l hl => by simp [quiet l hl]) (by simp [hit])

/-- The exposed derivative is detectable at all sufficiently short
positive delays. This does not require a power series solution. -/
theorem Chain.awake (hz : Chain z K N b H) (live : 0 < H) (pos : 0 < m)
    (quiet : ∀ j : ℤ, j.natAbs < m → pair z j 0 = 0)
    (ne : factor K N b 0 ≠ 0) (hit : pair z m 0 ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), z 0 t ≠ 0 := by
  have nonzero : jet m (z 0) 0 ≠ 0 := by
    rw [hz.jet_formula live pos quiet]
    exact mul_ne_zero (pow_ne_zero _ ne) hit
  have reveal := jet_positive live (fun n => hz.jet_cont n 0) (fun n => hz.jet_rate n 0)
    ((hz.quiet_iff live ne m).mpr quiet) nonzero
  filter_upwards [reveal] with t ht eq
  simpa [jet,eq] using ht 0 (Nat.zero_le m)

end
end APulso.Slice
