import APulso.RowFit
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Order.Fin.Tuple

/-! A repeated date represents successive zero rows. Rolle's theorem
uses the open gaps. A collapsed gap consumes one of the zero rows
supplied at that same date. This counts both kinds of zeros in one
ordered list, without differentiating the fits twice. -/

namespace APulso.Slice.Exact
open Set Filter
open scoped Topology
noncomputable section

variable {f : Trace} {j m : ℕ}

/-- Every block of k+1 equal dates certifies zeros through row j+k.
Singleton blocks give ordinary zeros of row j. -/
structure RowZeros (f : Trace) (j : ℕ) {n : ℕ} (d : Fin n → ℝ) : Prop where
  mono : Monotone d
  block : ∀ i k, i ≤ k → d i = d k → f (j+(k.val-i.val)) (d i) = 0

namespace RowZeros
variable {d : Fin m → ℝ}

theorem here (h : RowZeros f j d) (i : Fin m) : f j (d i) = 0 := by
  simpa using h.block i i le_rfl rfl

private theorem prepend (h : RowZeros f j d) (pos : ∀ i, 0 < d i) (start : f j 0 = 0) :
    RowZeros f j (Fin.cons 0 d) := by
  constructor
  · intro i k ik
    cases i using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => exact le_rfl
      | succ k => simpa using (pos k).le
    | succ i =>
      cases k using Fin.cases with
      | zero => exact ((Fin.succ_pos i).not_ge ik).elim
      | succ k => simpa using h.mono (show i ≤ k by simpa using ik)
  intro i k ik eq
  cases i using Fin.cases with
  | zero =>
    cases k using Fin.cases with
    | zero => simpa using start
    | succ k => simp [ne_of_lt (pos k)] at eq
  | succ i =>
    cases k using Fin.cases with
    | zero => exact ((Fin.succ_pos i).not_ge ik).elim
    | succ k =>
      simp only [Fin.cons_succ] at eq
      simpa using h.block i k (by simpa using ik) eq

private theorem append (h : RowZeros f j d) {t : ℝ}
    (lt : ∀ i, d i < t) (zero : f j t = 0) :
    RowZeros f j (Fin.snoc d t) := by
  constructor
  · intro i k ik
    cases i using Fin.lastCases with
    | last =>
      have : k = Fin.last m := le_antisymm (Fin.le_last k) ik
      rw [this]
    | cast i =>
      cases k using Fin.lastCases with
      | last => simpa using (lt i).le
      | cast k => simpa using h.mono (show i ≤ k by simpa using ik)
  intro i k ik eq
  cases i using Fin.lastCases with
  | last =>
    have : k = Fin.last m := le_antisymm (Fin.le_last k) ik
    simpa [this] using zero
  | cast i =>
    cases k using Fin.lastCases with
    | last => simp [ne_of_lt (lt i)] at eq
    | cast k =>
      simp only [Fin.snoc_castSucc] at eq
      simpa using h.block i k (by simpa using ik) eq

/-- A root comes from strictly inside a genuine gap, or from both
endpoints of a collapsed gap. Thus two equal outputs must have come
from one longer block of equal inputs. -/
private theorem gaps {d : Fin (m+1) → ℝ} (h : RowZeros f j d) (law : Transfer f)
    (nn : 0 ≤ d 0) (pos : ∀ i : Fin m, 0 < d i.succ) :
    ∃ e : Fin m → ℝ, RowZeros f (j+1) e ∧
      ∀ i, 0 < e i ∧ e i ≤ d (Fin.last m) := by
  have next (i : Fin m) :
      ∃ t : ℝ, 0 < t ∧ f (j+1) t = 0 ∧
        ((d i.castSucc < t ∧ t < d i.succ) ∨ (d i.castSucc = t ∧ t = d i.succ)) := by
    have pair := Fin.castSucc_lt_succ (i := i)
    rcases (h.mono pair.le).eq_or_lt with eq|lt
    · refine ⟨d i.succ,pos i,?_,Or.inr ⟨eq,rfl⟩⟩
      simpa [eq] using h.block i.castSucc i.succ pair.le eq
    have lo := nn.trans (h.mono (Fin.zero_le i.castSucc))
    obtain ⟨t,ht,der⟩ := exists_deriv_eq_zero lt
      ((law.cont j).mono ((Icc_subset_Ici_iff lt.le).mpr lo))
      ((h.here i.castSucc).trans (h.here i.succ).symm)
    have tp := lo.trans_lt ht.1
    exact ⟨t,tp,law.step j t tp der,Or.inl ht⟩
  choose e ep zero mid using next
  have adjacent {i k : Fin m} (ik : i < k) : d i.succ ≤ d k.castSucc :=
    h.mono (Fin.succ_le_castSucc_iff.mpr ik)
  refine ⟨e,⟨?_,?_⟩,fun i => ⟨ep i,?_⟩⟩
  · intro i k ik
    rcases ik.eq_or_lt with rfl|lt
    · exact le_rfl
    rcases mid i with h|h <;> rcases mid k with g|g <;>
      linarith only [h.2,g.1,adjacent lt]
  · intro i k ik eq
    rcases ik.eq_or_lt with rfl|lt
    · simpa using zero i
    have ends : d i.castSucc = e i ∧ e k = d k.succ := by
      rcases mid i with a|a <;> rcases mid k with b|b
      · linarith only [a.2,b.1,adjacent lt,eq]
      · linarith only [a.2,b.1,adjacent lt,eq]
      · linarith only [a.2,b.1,adjacent lt,eq]
      exact ⟨a.1,b.2⟩
    have hit := h.block i.castSucc k.succ (by change i.val ≤ k.val + 1; omega)
      (ends.1.trans (eq.trans ends.2))
    rw [ends.1,show j+(k.succ.val-i.castSucc.val) = j+1+(k.val-i.val) by
      rw [Fin.val_succ,Fin.val_castSucc]; omega] at hit
    exact hit
  apply le_trans _ (h.mono (Fin.le_last i.succ))
  exact (mid i).elim (fun p => p.2.le) (fun p => p.2.le)

/-- A return to zero at infinity supplies the last gap. If the trace
is nonzero at b, it attains half that value on both sides of b. -/
private theorem terminal (law : Transfer f) {a : ℝ} (ha : 0 ≤ a) (hit : f 0 a = 0)
    (top : Tendsto (f 0) atTop (𝓝 0)) : ∃ t, a < t ∧ f 1 t = 0 := by
  obtain ⟨b,ab⟩ := exists_gt a
  have pair : ∃ x y : ℝ, a ≤ x ∧ x < y ∧ f 0 x = f 0 y := by
    by_cases hb : f 0 b = 0
    · exact ⟨a,b,le_rfl,ab,hit.trans hb.symm⟩
    let g := fun x => f 0 b * f 0 x
    have pos : 0 < g b := mul_self_pos.mpr hb
    have start : g a = 0 := by simp [g,hit]
    have lim : Tendsto g atTop (𝓝 0) := by simpa [g] using top.const_mul (f 0 b)
    obtain ⟨c,bc,hc⟩ := ((eventually_gt_atTop b).and
      (lim.eventually (gt_mem_nhds (half_pos pos)))).exists
    have cont : ContinuousOn g (Ici a) :=
      ((law.cont 0).mono (Ici_subset_Ici.mpr ha)).const_mul _
    obtain ⟨x,hx,xv⟩ := intermediate_value_Ioo ab.le (cont.mono Icc_subset_Ici_self)
      (show g b / 2 ∈ Ioo (g a) (g b) by rw [start]; exact ⟨half_pos pos,half_lt_self pos⟩)
    obtain ⟨y,hy,yv⟩ := intermediate_value_Ioo' bc.le
      (cont.mono ((Icc_subset_Ici_iff bc.le).mpr ab.le))
      (show g b / 2 ∈ Ioo (g c) (g b) from ⟨hc,half_lt_self pos⟩)
    exact ⟨x,y,hx.1.le,hx.2.trans hy.1,mul_left_cancel₀ hb (xv.trans yv.symm)⟩
  obtain ⟨x,y,ax,xy,eq⟩ := pair
  obtain ⟨t,ht,der⟩ := exists_deriv_eq_zero xy
    ((law.cont 0).mono ((Icc_subset_Ici_iff xy.le).mpr (ha.trans ax))) eq
  have later := ax.trans_lt ht.1
  exact ⟨t,later,law.step 0 t (ha.trans_lt later) der⟩

private def Count (f : Trace) (j n : ℕ) : Prop :=
  ∃ d : Fin n → ℝ, RowZeros f j d ∧ ∀ i, 0 < d i

private theorem first (h : RowZeros f 0 d) (pos : ∀ i, 0 < d i) (law : Transfer f)
    (start : f 0 0 = 0) (top : Tendsto (f 0) atTop (𝓝 0)) : Count f 1 (m+1) := by
  have origin := h.prepend pos start
  have nn : 0 ≤ (Fin.cons 0 d : Fin (m+1) → ℝ) 0 := by simp
  obtain ⟨e,g,inside⟩ := origin.gaps law nn (by simpa using pos)
  have last := nn.trans (origin.mono (Fin.zero_le (Fin.last m)))
  obtain ⟨t,lt,hit⟩ := terminal law last (origin.here _) top
  refine ⟨Fin.snoc e t,g.append (fun i => (inside i).2.trans_lt lt) hit,?_⟩
  rw [Fin.forall_fin_succ']
  simpa only [Fin.snoc_castSucc,Fin.snoc_last] using
    And.intro (fun i => (inside i).1) (last.trans_lt lt)

private theorem pair (law : Transfer f) (start : f (j+1) 0 = 0)
    (roots : Count f j (m+1)) : Count f (j+1+1) m := by
  obtain ⟨d,h,pos⟩ := roots
  obtain ⟨e,g,inside⟩ := h.gaps law (pos 0).le (fun i => pos i.succ)
  have ep (i : Fin m) := (inside i).1
  obtain ⟨s,w,whereis⟩ := (g.prepend ep start).gaps law (by simp) (by simpa using ep)
  exact ⟨s,w,fun i => (whereis i).1⟩

end RowZeros

private theorem odd_zero_from_first (h : Transfer f)
    (even : ∀ i : ℕ, f (2*i) 0 = 0) (first : RowZeros.Count f 1 (m+1))
    (k : ℕ) (hk : k ≤ m) : ∃ t : ℝ, 0 < t ∧ f (2*k+1) t = 0 := by
  have count (i : ℕ) (hi : i ≤ m) : RowZeros.Count f (2*i+1) (m-i+1) := by
    induction i with
    | zero => simpa using first
    | succ i ih =>
      have prev := ih (by omega)
      rw [show m-i+1 = (m-(i+1)+1)+1 by omega] at prev
      have origin : f (2*i+1+1) 0 = 0 := by
        rw [show 2*i+1+1 = 2*(i+1) by omega]
        exact even _
      rw [show 2*(i+1)+1 = 2*i+1+1+1 by omega]
      exact RowZeros.pair h origin prev
  obtain ⟨s,w,p⟩ := count k hk
  exact ⟨s 0,p 0,w.here 0⟩

/-- A nondecreasing list of positive dates counts with multiplicity
when each repetition supplies a zero of the next row at the same
date. The two endpoint conditions are imposed only on the first
step, then the even rows contribute their zeros at release. -/
theorem Transfer.odd_zero_with_repeats {d : Fin m → ℝ} (h : Transfer f)
    (even : ∀ i : ℕ, f (2*i) 0 = 0) (top : Tendsto (f 0) atTop (𝓝 0))
    (pos : ∀ i, 0 < d i) (zeros : RowZeros f 0 d)
    (k : ℕ) (hk : k ≤ m) : ∃ t : ℝ, 0 < t ∧ f (2*k+1) t = 0 := by
  exact odd_zero_from_first h even (zeros.first pos h (even 0) top) k hk

/-- One more positive observation replaces the return at infinity.
Prepending the release zero pays for the first application of Rolle. -/
theorem Transfer.odd_zero_finite {d : Fin (m+1) → ℝ} (h : Transfer f)
    (even : ∀ i : ℕ, f (2*i) 0 = 0)
    (pos : ∀ i, 0 < d i) (zeros : RowZeros f 0 d)
    (k : ℕ) (hk : k ≤ m) : ∃ t : ℝ, 0 < t ∧ f (2*k+1) t = 0 := by
  obtain ⟨e,g,inside⟩ := (zeros.prepend pos (even 0)).gaps h (by simp) (by simpa using pos)
  exact odd_zero_from_first h even ⟨e,g,fun i => (inside i).1⟩ k hk

/-- Even rows start at zero. If row zero also vanishes at m distinct
positive dates and tends to zero, each of the first m+1 odd rows has
at least one strictly positive zero. -/
theorem Transfer.odd_zero {d : Fin m → ℝ} (h : Transfer f)
    (even : ∀ i : ℕ, f (2*i) 0 = 0) (top : Tendsto (f 0) atTop (𝓝 0))
    (ord : StrictMono d) (pos : ∀ i, 0 < d i) (zeros : ∀ i, f 0 (d i) = 0)
    (k : ℕ) (hk : k ≤ m) : ∃ t : ℝ, 0 < t ∧ f (2*k+1) t = 0 := by
  apply h.odd_zero_with_repeats even top pos _ k hk
  refine ⟨ord.monotone,fun i l _ eq => ?_⟩
  obtain rfl := ord.injective eq
  simpa using zeros i

end
end APulso.Slice.Exact
