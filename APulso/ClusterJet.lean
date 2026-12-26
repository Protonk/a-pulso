import APulso.Cluster
import APulso.StillJet

/-! Right derivatives in a wind with several frequencies. The
observation is linear in the initial vertical rows. Each matrix
entry below includes every path, with no restriction on resonances. -/

namespace APulso.Slice.Cluster
open Set Filter
open scoped Topology
noncomputable section

variable {m L : ℕ} {z : ℤ → ℝ → ℂ} {b H : ℝ}

/-- The weight exp(μ t) absorbs one heat factor at each transfer. -/
private def layer (m L : ℕ) (b : ℝ) (z : ℤ → ℝ → ℂ) : ℕ → ℝ → ℤ → ℝ → ℂ
  | 0, μ, k => fun t => (Real.exp (μ*t) : ℂ) * z k t
  | n+1, μ, k => fun t =>
    ((μ - (1+(k:ℝ)^2) : ℝ) : ℂ) * layer m L b z n μ k t +
    (-Complex.I * (b : ℂ)) * ∑ i : Option (Fin m),
      (layer m L b z n (μ-(tone L i : ℝ)^2) (k-tone L i) t +
       layer m L b z n (μ-(tone L i : ℝ)^2) (k+tone L i) t)

private theorem layer_rate (hz : Cluster z m L b H) (n : ℕ) (μ : ℝ) (k : ℤ)
    (t : ℝ) (ht : t ∈ Ico 0 H) :
    HasDerivWithinAt (layer m L b z n μ k) (layer m L b z (n+1) μ k t) (Ici t) t := by
  induction n generalizing μ k with
  | zero =>
    apply (((((hasDerivAt_id' t).const_mul μ).exp.ofReal_comp).hasDerivWithinAt).mul
      (hz.law k t ht)).congr_deriv
    simp only [layer, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sub,
      Complex.ofReal_one]
    rw [mul_add (Real.exp (μ*t) : ℂ), ← add_assoc]
    congr 1
    · ring
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (μ - (tone L i : ℝ)^2)*t = μ*t + -((tone L i : ℝ)^2*t) by ring,
      Real.exp_add, Complex.ofReal_mul]
    ring
  | succ n ih =>
    let A (i : Option (Fin m)) (x : ℝ) :=
      layer m L b z n (μ-(tone L i : ℝ)^2) (k-tone L i) x +
      layer m L b z n (μ-(tone L i : ℝ)^2) (k+tone L i) x
    let D (i : Option (Fin m)) :=
      layer m L b z (n+1) (μ-(tone L i : ℝ)^2) (k-tone L i) t +
      layer m L b z (n+1) (μ-(tone L i : ℝ)^2) (k+tone L i) t
    have ders (i : Option (Fin m)) : HasDerivWithinAt (A i) (D i) (Ici t) t :=
      (ih _ _).add (ih _ _)
    exact ((ih μ k).const_mul _).add ((HasDerivWithinAt.fun_sum (u := Finset.univ)
      (A := A) (A' := D) (fun i _ => ders i)).const_mul _)

private theorem jet_eq (hz : Cluster z m L b H) (n : ℕ) (k : ℤ) :
    EqOn (jet n (z k)) (layer m L b z n 0 k) (Ico 0 H) := by
  induction n with
  | zero => intro t _; simp [jet,layer]
  | succ n ih =>
    intro t ht
    have eq : jet n (z k) =ᶠ[𝓝[≥] t] layer m L b z n 0 k := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)]
        with x hx hxH using ih ⟨ht.1.trans hx,hxH⟩
    exact ((hz.layer_rate n 0 k t ht).congr_of_eventuallyEq_of_mem eq self_mem_Ici).derivWithin
      (uniqueDiffWithinAt_Ici _)

theorem jet_cont (hz : Cluster z m L b H) (n : ℕ) (k : ℤ) :
    ContinuousOn (jet n (z k)) (Ico 0 H) := by
  have layers (l : ℕ) (μ : ℝ) (r : ℤ) : ContinuousOn (layer m L b z l μ r) (Icc 0 H) := by
    induction l generalizing μ r with
    | zero =>
      rw [layer]
      exact ContinuousOn.mul (by fun_prop) (hz.cont _)
    | succ l ih =>
      rw [layer]
      apply ((ih _ _).const_mul _).add
      apply ContinuousOn.const_mul
      exact continuousOn_finsetSum _ (fun _ _ => (ih _ _).add (ih _ _))
  exact ((layers n 0 k).mono Ico_subset_Icc_self).congr (hz.jet_eq n k)

/-- Genuine right differentiability of each observed order. -/
theorem jet_rate (hz : Cluster z m L b H) (n : ℕ) (k : ℤ) (t : ℝ) (ht : t ∈ Ico 0 H) :
    HasDerivWithinAt (jet n (z k)) (jet (n+1) (z k) t) (Ici t) t := by
  rw [hz.jet_eq (n+1) k ht]
  apply (hz.layer_rate n 0 k t ht).congr_of_eventuallyEq_of_mem _ self_mem_Ici
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)]
    with x hx hxH using hz.jet_eq n k ⟨ht.1.trans hx,hxH⟩

/-- Order n of the weighted k-th row from a unit at tone j. -/
def signal (b : ℝ) (L : ℕ) (j : Option (Fin m)) (n : ℕ) (μ : ℝ) (k : ℤ) : ℂ :=
  layer m L b (fun i _ => if i = tone L j then 1 else 0) n μ k 0

theorem signal_zero (b : ℝ) (L : ℕ) (j : Option (Fin m)) (μ : ℝ) (k : ℤ) :
    signal b L j 0 μ k = if k = tone L j then 1 else 0 := by
  simp [signal,layer]

theorem signal_succ (b : ℝ) (L : ℕ) (j : Option (Fin m)) (n : ℕ) (μ : ℝ) (k : ℤ) :
    signal b L j (n+1) μ k =
      ((μ - (1+(k:ℝ)^2) : ℝ) : ℂ) * signal b L j n μ k +
      (-Complex.I * (b : ℂ)) * ∑ i : Option (Fin m),
        (signal b L j n (μ-(tone L i : ℝ)^2) (k-tone L i) +
         signal b L j n (μ-(tone L i : ℝ)^2) (k+tone L i)) := rfl

/-- Row i contains the derivatives of order i+1, measured in units
of L^(2i). Normalization lets us keep the first transfer in the limit. -/
def entry (b : ℝ) (L : ℕ) (i : Fin m) (j : Option (Fin m)) : ℂ :=
  signal b L j (i.val+1) 0 0 / (L : ℂ)^(2*i.val)

private theorem expand {a : Option (Fin m) → ℂ}
    (init : ∀ k : ℤ, z k 0 = ∑ j : Option (Fin m), if k = tone L j then a j else 0)
    (b : ℝ) (n : ℕ) (μ : ℝ) (k : ℤ) :
    layer m L b z n μ k 0 = ∑ j : Option (Fin m), signal b L j n μ k * a j := by
  induction n generalizing μ k with
  | zero => simp [layer,init,signal_zero,ite_mul]
  | succ n ih =>
    simp only [layer, ih, signal_succ, add_mul, mul_assoc, Finset.sum_add_distrib,
      Finset.sum_mul, ← Finset.mul_sum]
    congr 4 <;> rw [Finset.sum_comm]

/-- The measured jet of the actual evolution is the corresponding
matrix row applied to the initial vertical amplitudes. -/
theorem jet_entry {a : Option (Fin m) → ℂ}
    (hz : Cluster z m L b H) (live : 0 < H)
    (init : ∀ k : ℤ, z k 0 = ∑ j : Option (Fin m), if k = tone L j then a j else 0)
    (i : Fin m) :
    jet (i.val+1) (z 0) 0 / (L : ℂ)^(2*i.val) =
      ∑ j : Option (Fin m), entry b L i j * a j := by
  rw [hz.jet_eq _ _ ⟨le_rfl,live⟩, expand init, Finset.sum_div]
  simp only [entry,div_mul_eq_mul_div]

end
end APulso.Slice.Cluster
