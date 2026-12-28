import APulso.ProductRecovery

/-! One common table fixes products at two independently chosen dates.
Project on a fixed real direction after turning each row. This projection,
turned back, follows the original chain. Use uniqueness twice. -/

namespace APulso.Interference.Cosine.Profile.Products
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure APulso.Slice APulso.Brocot
open ThreeRows Set Toromi.GlobalControl Toromi.PeriodicStability
open Complex (I)
noncomputable section

private theorem turn_norm (j : ℤ) : ‖turn j‖ = 1 := by simp [turn]

private theorem nz (j : ℤ) : turn j ≠ 0 := norm_ne_zero_iff.mp (by simp [turn_norm])

private def project (e : ℂ) (j : ℤ) : ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => (bracket e (turn j * u) : ℂ) / turn j
    map_add' := by intros; simp [bracket,mul_add,add_div]
    map_smul' := by
      intros
      simp [bracket,Complex.real_smul,Complex.mul_re,Complex.mul_im]
      ring
  }

private theorem read (e : ℂ) (j : ℤ) (u : ℂ) :
    turn j * project e j u = (bracket e (turn j * u) : ℂ) :=
  mul_div_cancel₀ _ (nz j)

private theorem edge {j k : ℤ} {c : ℝ} (sign : turn j * -I = (c:ℂ) * turn k)
    (e u : ℂ) (t : ℝ) :
    project e j (factor 1 1 2 t * u) = factor 1 1 2 t * project e k u := by
  have id (z : ℂ) : turn j * (factor 1 1 2 t * z) =
      ((c * Real.exp (-t) : ℝ) : ℂ) * (turn k * z) := by
    have eq : factor 1 1 2 t = -I * (Real.exp (-t) : ℂ) := by
      norm_num [factor]
      ring
    rw [eq,Complex.ofReal_mul]
    linear_combination ((Real.exp (-t) : ℂ)*z) * sign
  apply mul_left_cancel₀ (nz j)
  rw [read,id,id,read]
  have linear (r : ℝ) (v : ℂ) : bracket e (r*v) = r * bracket e v := by
    rw [bracket,bracket,mul_left_comm,Complex.re_ofReal_mul]
  rw [linear,Complex.ofReal_mul]

private theorem law (p : Profile) (e : ℂ) {T : ℝ} (hT : 0 ≤ T) :
    Chain (fun i t => project e i (p.z i t)) 1 1 2 T := by
  have h := p.gap.law (p.live hT)
  refine ⟨fun i => (project e i).continuous.comp_continuousOn (h.cont i),?_⟩
  intro i t ht
  apply ((project e i).hasFDerivAt.comp_hasDerivWithinAt t (h.law i t ht)).congr_deriv
  have right := side (-i)
  rw [show -i - 1 = -(i+1) by ring] at right
  simp only [turn,Int.natAbs_neg] at right
  rw [map_add,map_smul,mul_add,map_add,edge (side i),edge (j := i) (k := i+1) right,mul_add]

private theorem cap (p : Profile) (e : ℂ) (j : ℤ) {t T : ℝ} (ht : t ∈ Icc 0 T) :
    ‖project e j (p.z j t)‖ ≤ ‖e‖ * (wiener p.state.val * Real.exp (2*T)) := by
  rw [← one_mul ‖_‖,← turn_norm j,← norm_mul,read,Complex.norm_real,Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,norm_star,norm_mul,turn_norm,one_mul]
  unfold z
  rw [p.gap.trace_path (p.live ht.1)]
  exact mul_le_mul_of_nonneg_left (ComplexCoast.box (initial_bound p.state) j ht) (norm_nonneg _)

private theorem subtract {u v : ℤ → ℝ → ℂ} {T : ℝ}
    (a : Chain u 1 1 2 T) (b : Chain v 1 1 2 T) :
    Chain (fun i t => u i t - v i t) 1 1 2 T := by
  refine ⟨fun i => (a.cont i).sub (b.cont i),?_⟩
  intro i t ht
  apply ((a.law i t ht).sub (b.law i t ht)).congr_deriv
  simp only [smul_sub,mul_sub,mul_add]
  ring

private theorem carry {p q x y : Profile} {e f a b : ℂ} {T : ℝ} (hT : 0 ≤ T) (j : ℤ)
    (start :
      (∀ i, bracket e (raw p i) - bracket f (raw q i) =
        bracket a (raw x i) - bracket b (raw y i)) ∨
      (j = 0 ∧ ∀ i, bracket e (raw p i + raw p (-i)) - bracket f (raw q i + raw q (-i)) =
        bracket a (raw x i + raw x (-i)) - bracket b (raw y i + raw y (-i)))) :
    bracket e (turn j * p.z j T) - bracket f (turn j * q.z j T) =
      bracket a (turn j * x.z j T) - bracket b (turn j * y.z j T) := by
  let u (i : ℤ) (t : ℝ) := (project e i (p.z i t) - project f i (q.z i t)) -
    (project a i (x.z i t) - project b i (y.z i t))
  have diff : Chain u 1 1 2 T :=
    subtract (subtract (law p e hT) (law q f hT)) (subtract (law x a hT) (law y b hT))
  let B := (‖e‖ * (wiener p.state.val * Real.exp (2*T)) +
    ‖f‖ * (wiener q.state.val * Real.exp (2*T))) +
    (‖a‖ * (wiener x.state.val * Real.exp (2*T)) + ‖b‖ * (wiener y.state.val * Real.exp (2*T)))
  have bd (i : ℤ) (t : ℝ) (ht : t ∈ Icc 0 T) : ‖u i t‖ ≤ B :=
    (norm_sub_le ..).trans (add_le_add
      ((norm_sub_le ..).trans (add_le_add (cap p e i ht) (cap q f i ht)))
      ((norm_sub_le ..).trans (add_le_add (cap x a i ht) (cap y b i ht))))
  have nn := (norm_nonneg _).trans (bd 0 T (right_mem_Icc.mpr hT))
  have wind (t : ℝ) (ht : t ∈ Icc 0 T) : |2 * Real.exp (-((1:ℝ)^2*t))| ≤ 2+B := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [nn,Real.exp_le_one_iff.mpr (show -((1:ℝ)^2*t) ≤ 0 by linarith [ht.1])]
  have atStart (i : ℤ) : turn i * u i 0 =
      (((bracket e (raw p i) - bracket f (raw q i)) -
        (bracket a (raw x i) - bracket b (raw y i)) : ℝ) : ℂ) := by
    simp only [u,mul_sub,read,p.start,q.start,x.start,y.start,Complex.ofReal_sub]
    rfl
  have silent : u j T = 0 := by
    rcases start with full|⟨rfl,even⟩
    · apply diff.zero_rows hT (M := fun _ => 2+B) continuousOn_const wind
        (fun i t ht => (bd i t ht).trans (by linarith only [nn])) _ j
      intro i
      apply mul_left_cancel₀ (nz i)
      rw [atStart,full,sub_self,Complex.ofReal_zero,mul_zero]
    apply diff.zero_centre hT (M := fun _ => 2+B) continuousOn_const wind
      (fun i t ht => (bd i t ht).trans (by linarith only [nn]))
    intro i
    have turn_neg : turn (-i) = turn i := by simp [turn]
    apply mul_left_cancel₀ (nz i)
    rw [Slice.pair,mul_add,atStart,← turn_neg,atStart,mul_zero,← Complex.ofReal_add,
      Complex.ofReal_eq_zero]
    have h := even i
    simp only [bracket,mul_add,Complex.add_re] at h ⊢
    linear_combination h
  apply Complex.ofReal_injective
  have h := congrArg (fun v => turn j * v) silent
  simp only [u,mul_sub,read,mul_zero,sub_eq_zero] at h
  simpa only [Complex.ofReal_sub] using h

private theorem symm (v w : ℂ) : bracket v w = bracket w v := by
  simp [bracket,Complex.mul_re]
  ring

variable {m N : ℕ} {p q : Profile}

/-- Keeping all table differences keeps all comparisons of products, even
with two clocks and without knowing any one of the four absolute tables. -/
theorem history_difference {x y : Profile} (hp : p.width ≤ m) (hq : q.width ≤ m)
    (hx : x.width ≤ m) (hy : y.width ≤ m)
    (same : table m p - table m q = table m x - table m y)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (j : ℤ) :
    bracket (p.z 0 s) (turn j * p.z j t) - bracket (q.z 0 s) (turn j * q.z j t) =
      bracket (x.z 0 s) (turn j * x.z j t) - bracket (y.z 0 s) (turn j * y.z j t) := by
  apply carry ht j
  left
  intro k
  rw [symm (p.z 0 s),symm (q.z 0 s),symm (x.z 0 s),symm (y.z 0 s)]
  have initial (i : ℤ) : bracket (raw p k) (raw p i + raw p (-i)) -
      bracket (raw q k) (raw q i + raw q (-i)) =
      bracket (raw x k) (raw x i + raw x (-i)) - bracket (raw y k) (raw y i + raw y (-i)) := by
    rw [symm (raw p k),symm (raw q k),symm (raw x k),symm (raw y k),← cell_eq p hp,
      ← cell_eq q hq,← cell_eq x hx,← cell_eq y hy,← map_sub,← map_sub,same]
  simpa [turn] using carry (p := p) (q := q) (x := x) (y := y) hs 0 (Or.inr ⟨rfl,initial⟩)

/-- All products with the centre, even with the two clocks set separately. -/
theorem history (hp : p.width ≤ m) (hq : q.width ≤ m) (same : table m p = table m q)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (j : ℤ) :
    bracket (p.z 0 s) (turn j * p.z j t) = bracket (q.z 0 s) (turn j * q.z j t) := by
  simpa only [sub_self,sub_eq_zero] using history_difference hp hq hq hq (by rw [same]) hs ht j

private theorem contact_eq (r : Profile) (t : ℝ) :
    contact (r.coast t) t (-1) = Real.exp (-t) * bracket (r.z 0 t) (turn (-1) * r.z (-1) t) := by
  have speed : factor 1 1 2 t = (Real.exp (-t) : ℂ) * turn (-1) := by
    norm_num [factor,turn]
    ring
  rw [contact,speed,bracket,z,trace_eq,trace_eq,← Complex.re_ofReal_mul]
  unfold coast
  congr 1
  ring

/-- Continuous observation of pairwise effects alone cannot detect a
common translation of the launch tables. -/
theorem contact_difference {x y : Profile} (hp : p.width ≤ m) (hq : q.width ≤ m)
    (hx : x.width ≤ m) (hy : y.width ≤ m)
    (same : table m p - table m q = table m x - table m y) {t : ℝ} (ht : 0 ≤ t) :
    contact (p.coast t) t (-1) - contact (q.coast t) t (-1) =
      contact (x.coast t) t (-1) - contact (y.coast t) t (-1) := by
  rw [contact_eq,contact_eq q,contact_eq x,contact_eq y,← mul_sub,← mul_sub,
    history_difference hp hq hx hy same ht ht]

/-- A finite list determines the entire signed effect whenever the
measurement test passes. No selection of an absolute phase is needed. -/
theorem future (h : Separates m N) (hp : p.width ≤ m) (hq : q.width ≤ m)
    (agree : record N p = record N q) {t : ℝ} (ht : 0 ≤ t) :
    contact (p.coast t) t (-1) = contact (q.coast t) t (-1) := by
  have eq := history hp hq (recover h hp hq agree) ht ht (-1)
  rw [contact_eq p,contact_eq q,eq]

/-- Turn the five observations of the three-row launch into a statement
about two arbitrarily late and independently chosen dates. -/
theorem three_history {a b w x y z : ℂ}
    (agree : ∀ n ≤ 4, atZero a b w n = atZero x y z n)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (j : ℤ) :
    bracket ((triple a b w).z 0 s) (turn j * (triple a b w).z j t) =
    bracket ((triple x y z).z 0 s) (turn j * (triple x y z).z j t) := by
  have coord (a b w : ℂ) :
      coords (triple a b w) 1 = ![a,b,w] := by
    funext i
    fin_cases i <;> norm_num [coords,entry,seen,raw,turn,triple] <;>
      ring_nf <;> simp [Complex.I_sq]
  obtain ⟨e,f,g,h,u⟩ := ThreeRows.recover a b w agree
  have sq (v : ℂ) : bracket v v = ‖v‖^2 := by
    simp [bracket,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re]
  apply history (m := 1) le_rfl le_rfl _ hs ht j
  rw [← gram_coords,← gram_coords,coord,coord]
  funext i k
  fin_cases i <;> fin_cases k <;>
    simp [gram,front,sq,e,f,g,h,u,symm b a,symm y x]

end
end APulso.Interference.Cosine.Profile.Products
