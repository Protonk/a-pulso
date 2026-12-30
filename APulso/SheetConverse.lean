import APulso.ParallelRows
import APulso.Wave

/-! Which symmetric sets of Fourier keys allow the residual identity
of (29) at every retained output and for every state? A line is exceptional
because two inputs on that line have zero transport. -/

namespace APulso.SheetConverse
open Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open ThinPlane CyclicSheets Brocot FourierProducts Diameters
open scoped InnerProductSpace Classical
noncomputable section

variable {H : Set Lattice} {p q k : Lattice}

/-- The only differences on which the mixed transport can test membership. -/
def Closed (H : Set Lattice) : Prop :=
  ∀ p ∈ H, ∀ q ∈ H, cross p q ≠ 0 → p - q ∈ H

/-- Containment in any one frequency line allows arbitrary gaps. -/
def OnLine (H : Set Lattice) : Prop :=
  ∃ j : Lattice, j ≠ 0 ∧ H ⊆ parallel j

private theorem reverse (p q : Lattice) : cross p q = -cross q p := by
  ext <;> simp [cross] <;> ring

private theorem self (p : Lattice) : cross p p = 0 := by
  simp [cross, mul_comm]

private theorem pos (hp : p ≠ 0) : 0 < dot p p := by
  have nz : p.1 ≠ 0 ∨ p.2.1 ≠ 0 ∨ p.2.2 ≠ 0 := by
    by_contra! h
    exact hp (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
  simp only [dot, ← sq]
  rcases nz with a | a | a <;>
    linarith only [sq_pos_of_ne_zero a, sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]

private theorem same_line {j : Lattice} (hj : j ≠ 0)
    (hp : cross j p = 0) (hq : cross j q = 0) : cross p q = 0 := by
  have scale (n : ℤ) (r : Lattice) : cross (n • r) q = n • cross r q := by
    ext <;> simp [cross, zsmul_eq_mul] <;> ring
  have triple : cross j (cross j p) = dot j p • j - dot j j • p := by
    ext <;> simp [cross, dot, zsmul_eq_mul] <;> ring
  rw [hp, show cross j 0 = 0 by simp [cross], eq_comm, sub_eq_zero] at triple
  have h : dot j j • cross p q = 0 := by
    rw [← scale, ← triple, scale, hq, smul_zero]
  exact (smul_eq_zero.mp h).resolve_left (pos hj).ne'

private theorem shift (p q r : Lattice) :
    cross (p-r) (q-r) = cross p q - cross (p-q) r := by
  ext <;> simp [cross] <;> ring

/-- A difference of two distinct parallel keys can be taken by first
subtracting a common key off their line. -/
theorem classification (zero : 0 ∈ H) (sym : ∀ k, -k ∈ H ↔ k ∈ H) :
    Closed H ↔ OnLine H ∨ ∃ G : AddSubgroup Lattice, H = ↑G := by
  constructor
  · intro closed
    by_cases line : OnLine H
    · exact Or.inl line
    have sub (p q : Lattice) (hp : p ∈ H) (hq : q ∈ H) : p-q ∈ H := by
      by_cases nz : cross p q ≠ 0
      · exact closed p hp q hq nz
      have pq : cross p q = 0 := not_not.mp nz
      by_cases hp0 : p = 0
      · simpa [hp0, sym] using hq
      by_cases hq0 : q = 0
      · simpa [hq0] using hp
      by_cases eq : p = q
      · simpa [eq] using zero
      obtain ⟨r,hr,off⟩ : ∃ r ∈ H, cross (p-q) r ≠ 0 := by
        by_contra! h
        exact line ⟨p-q,sub_ne_zero.mpr eq,h⟩
      have pr : p-r ∈ H := closed p hp r hr (fun h => off
        (same_line hp0 ((parallel p).sub_mem (self p) pq) h))
      have qr : q-r ∈ H := closed q hq r hr (fun h => off
        (same_line hq0 ((parallel q).sub_mem (by rw [mem_parallel, reverse, pq, neg_zero])
          (self q)) h))
      have diff := closed _ pr _ qr (by rw [shift, pq, zero_sub]; exact neg_ne_zero.mpr off)
      rwa [sub_sub_sub_cancel_right] at diff
    right
    exact ⟨{ carrier := H
             zero_mem' := zero
             neg_mem' := fun {x} => (sym x).mpr
             add_mem' := fun {x y} hx hy => by simpa using sub x (-y) hx ((sym y).mpr hy) },
           rfl⟩
  · rintro (⟨j,hj,line⟩ | ⟨G,rfl⟩) p hp q hq off
    · exact (off (same_line hj (line hp) (line hq))).elim
    · exact G.sub_mem hp hq

variable (sym : ∀ k, -k ∈ H ↔ k ∈ H)

/-- Extend the two choices of SheetReturn.part to any symmetric set. -/
def part (inside : Bool) (u : State) : State := by
  let keep (k : Lattice) := decide (k ∈ H) = inside
  refine ⟨fun k => if keep k then u.val k else 0, ?_, ?_⟩
  · let w := fun k => if keep k then (1:ℝ) else 0
    have even (k : Lattice) : w (-k) = w k := by simp [w, keep, sym]
    simpa [w, ite_smul] using Toromi.MildState.even_weight w even u.property.1
  · refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ u.property.2
    intro k
    by_cases h : keep k
    · simp [h, profile]
    · simp [h, profile, sq_nonneg]

@[simp] theorem kept_row (u : State) (k : Lattice) :
    (part sym true u).val k = if k ∈ H then u.val k else 0 := by
  simp [part]

@[simp] theorem omitted_row (u : State) (k : Lattice) :
    (part sym false u).val k = if k ∈ H then 0 else u.val k := by
  simp [part]

theorem subgroup_part (G : AddSubgroup Lattice) (b : Bool) (u : State) :
    part (H := ↑G) (fun _ => G.neg_mem_iff) b u = SheetReturn.part G b u := by
  apply Subtype.ext
  funext k
  cases b <;> simp [part, SheetReturn.part]

private theorem silent (h : cross k q = 0) (u : State) : incoming u k q = 0 := by
  by_cases e : k = 0
  · subst k
    have hz := u.property.1.2.2 (-q)
    rw [Wave.freq_neg, inner_neg_left, neg_eq_zero] at hz
    simp [incoming, advectTerm, hz, projection]
  have hz := ParallelRows.transverse e u
    (p := k-q) (q := q) ((parallel k).sub_mem (self k) h) h
  simp [incoming, advectTerm, hz, projection]

theorem split (closed : Closed H) (hk : k ∈ H) (u : State) (q : Lattice) :
    incoming u k q = incoming (part sym true u) k q + incoming (part sym false u) k q := by
  by_cases h : cross k q = 0
  · simp only [silent h, add_zero]
  have both : k-q ∈ H ↔ q ∈ H := by
    refine ⟨fun he => ?_, fun hq => closed k hk q hq h⟩
    have ne : cross k (k-q) ≠ 0 := by
      rw [show cross k (k-q) = -cross k q by ext <;> simp [cross] <;> ring]
      exact neg_ne_zero.mpr h
    simpa only [sub_sub_cancel] using closed k hk (k-q) he ne
  simp only [incoming_eq, kept_row, omitted_row, both]
  split <;> simp

theorem residual (closed : Closed H) (hk : k ∈ H) (u : State) :
    bilinear u.val u.val k - bilinear (part sym true u).val (part sym true u).val k =
      bilinear (part sym false u).val (part sym false u).val k := by
  rw [sub_eq_iff_eq_add']
  exact (incoming_sum u k).unique (by
    simpa only [← split sym closed hk] using
      (incoming_sum (part sym true u) k).add (incoming_sum (part sym false u) k))

theorem at_rate (closed : Closed H) (hk : k ∈ H) (u : State) (r : ℝ) :
    grouped u k r - grouped (part sym true u) k r = grouped (part sym false u) k r := by
  rw [sub_eq_iff_eq_add']
  simp only [grouped, ← Finset.sum_add_distrib, ← split sym closed hk]

private theorem real_freq (p : Lattice) : conjVec (freq p) = freq p := by
  ext i
  fin_cases i <;> simp [conjVec, freq]

private theorem inner_freq (p q : Lattice) : inner ℂ (freq p) (freq q) = (dot p q : ℂ) := by
  simp [freq, PiLp.inner_apply, Fin.sum_univ_three, dot, mul_comm]

/-- Put the normal n = p × q at q and n × p at p. Only the order
transporting q survives at p + q, including when the two lengths agree. -/
theorem two_waves (off : cross p q ≠ 0) :
    ∃ u : State, (∀ r, r ≠ p → r ≠ -p → r ≠ q → r ≠ -q → u.val r = 0) ∧
      incoming u (p+q) q ≠ 0 ∧ ∀ r, r ≠ q → incoming u (p+q) r = 0 := by
  have hp : p ≠ 0 := fun e => off (by simp [e, cross])
  have hq : q ≠ 0 := fun e => off (by simp [e, cross])
  have ne : p ≠ q := fun e => off (by rw [e, self])
  have nm : p ≠ -q := fun e => off (by simp [e, cross, mul_comm])
  let n := cross p q
  let a := cross n p
  have pn : inner ℂ (freq p) (freq n) = 0 := by
    rw [inner_freq, show dot p n = 0 by unfold n dot cross; dsimp; ring, Int.cast_zero]
  have qn : inner ℂ (freq q) (freq n) = 0 := by
    rw [inner_freq, show dot q n = 0 by unfold n dot cross; dsimp; ring, Int.cast_zero]
  have pa : inner ℂ (freq p) (freq a) = 0 := by
    rw [inner_freq, show dot p a = 0 by unfold a dot cross; dsimp; ring, Int.cast_zero]
  have kn : inner ℂ (freq (p+q)) (freq n) = 0 := by
    have add : freq (p+q) = freq p + freq q := by
      ext i
      fin_cases i <;> simp [freq]
    rw [add, inner_add_left, pn, qn, zero_add]
  have nz : (dot n n : ℂ) ≠ 0 := by exact_mod_cast (pos off).ne'
  have qa : inner ℂ (freq q) (freq a) ≠ 0 := by
    rw [inner_freq, show dot q a = dot n n by simp [a, n, dot, cross]; ring]
    exact nz
  have nv : freq n ≠ 0 := by
    intro zero
    apply nz
    rw [← inner_freq, zero, inner_zero_right]
  let x : Wave.Mode := ⟨p, hp, freq a, real_freq a, pa⟩
  let y : Wave.Mode := ⟨q, hq, freq n, real_freq n, qn⟩
  let u := addKick (Wave.harmonic x 1) (Wave.harmonic y 1)
  have row (r : Lattice) : u.val r =
      (if r = p ∨ r = -p then freq a else 0) + (if r = q ∨ r = -q then freq n else 0) := by
    simp [u, addKick, Wave.harmonic, Wave.rows, x, y, ite_or]
  have support (r : Lattice) (h₁ : r ≠ p) (h₂ : r ≠ -p) (h₃ : r ≠ q) (h₄ : r ≠ -q) :
      u.val r = 0 := by simp [row, h₁, h₂, h₃, h₄]
  refine ⟨u, support, ?_, ?_⟩
  · have up : u.val p = freq a := by simp [row, ne, nm]
    have uq : u.val q = freq n := by
      have mq : q ≠ -p := fun e => nm (by rw [e, neg_neg])
      simp [row, ne.symm, mq]
    simp only [incoming, advectTerm, add_sub_cancel_right, add_sub_cancel_left, up, uq,
      projection, inner_smul_right, kn, mul_zero, zero_div, zero_smul, sub_zero]
    exact smul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) qa) nv
  · intro r hr
    have perp (s : Lattice) : inner ℂ (freq p) (u.val s) = 0 := by
      rw [row]
      split_ifs <;> simp [inner_add_right, pa, pn]
    by_cases rp : r = p ∨ r = -p
    · rcases rp with rfl | rfl <;>
        simp [incoming, advectTerm, Wave.freq_neg, perp, projection]
    by_cases rq : r = -q
    · subst r
      have first : p+q - -q ≠ p := by
        intro e
        exact hq (self_eq_neg.mp (add_left_cancel (sub_eq_iff_eq_add.mp e)))
      have second : p+q - -q ≠ -p := by
        intro e
        have z : p+q = 0 := self_eq_neg.mp (by simpa [add_comm] using sub_eq_iff_eq_add.mp e)
        exact nm (eq_neg_of_add_eq_zero_left z)
      have perp' : inner ℂ (freq q) (u.val (p+q - -q)) = 0 := by
        rw [row, if_neg (not_or.mpr ⟨first,second⟩), zero_add]
        split <;> simp [qn]
      rw [incoming, advectTerm, sub_sub_cancel, Wave.freq_neg, inner_neg_left, perp']
      simp [projection]
    simp [incoming, advectTerm, projection, support r (not_or.mp rp).1 (not_or.mp rp).2 hr rq]

/-- A single mixed split with nonparallel inputs suffices to defeat both
the velocity residual and the identity at its own product rate. -/
theorem witness (hp : p ∈ H) (hq : q ∉ H) (off : cross p q ≠ 0) :
    ∃ u : State,
      (bilinear u.val u.val (p+q) -
        bilinear (part sym true u).val (part sym true u).val (p+q) ≠
          bilinear (part sym false u).val (part sym false u).val (p+q)) ∧
      (let r := length p ^ 2 + length q ^ 2
       grouped u (p+q) r - grouped (part sym true u) (p+q) r ≠
         grouped (part sym false u) (p+q) r) := by
  obtain ⟨u,_,nz,alone⟩ := two_waves off
  have van (b : Bool) (x : Lattice) : incoming (part sym b u) (p+q) x = 0 := by
    by_cases h : x = q
    · subst x
      cases b <;> simp [incoming_eq, hp, hq]
    have hz := alone x h
    rw [incoming_eq] at hz
    cases b <;> simp only [incoming_eq, kept_row, omitted_row] <;> split_ifs <;> simp [hz]
  have z (b : Bool) :
      bilinear (part sym b u).val (part sym b u).val (p+q) = 0 := by
    rw [← (incoming_sum _ _).tsum_eq]
    simp [van]
  refine ⟨u, ?_, ?_⟩
  · rw [z, z, sub_zero, ← (incoming_sum _ _).tsum_eq, tsum_eq_single q alone]
    exact nz
  · let r := length p ^ 2 + length q ^ 2
    have mem : q ∈ ends (p+q) r := mem_ends.mpr (by simp [r, incomingDecay])
    have nzg : grouped u (p+q) r ≠ 0 := by
      rw [grouped, Finset.sum_eq_single_of_mem q mem (fun x _ => alone x)]
      exact nz
    have zg (b : Bool) : grouped (part sym b u) (p+q) r = 0 := by simp [grouped, van]
    change grouped u (p+q) r - grouped (part sym true u) (p+q) r ≠ _
    rw [zg, zg, sub_zero]
    exact nzg

private theorem missing (h : ¬Closed H) :
    ∃ p q, p+q ∈ H ∧ p ∈ H ∧ q ∉ H ∧ cross p q ≠ 0 := by
  unfold Closed at h
  push Not at h
  obtain ⟨k,hk,p,hp,ne,out⟩ := h
  refine ⟨p,k-p,by rwa [add_sub_cancel],hp,out,?_⟩
  rw [show cross p (k-p) = -cross k p by ext <;> simp [cross] <;> ring]
  exact neg_ne_zero.mpr ne

/-- Universal validity of the retained-row identity (29). -/
theorem residual_iff (zero : 0 ∈ H) :
    (∀ k ∈ H, ∀ u : State,
      bilinear u.val u.val k - bilinear (part sym true u).val (part sym true u).val k =
        bilinear (part sym false u).val (part sym false u).val k) ↔
    OnLine H ∨ ∃ G : AddSubgroup Lattice, H = ↑G := by
  rw [← classification zero sym]
  refine ⟨fun valid => ?_, fun h _ hk => residual sym h hk⟩
  by_contra bad
  obtain ⟨p,q,hk,hp,hq,ne⟩ := missing bad
  obtain ⟨u,fail,_⟩ := witness sym hp hq ne
  exact fail (valid _ hk u)

/-- Asking separately at each rate gives exactly the same alternatives. -/
theorem at_rate_iff (zero : 0 ∈ H) :
    (∀ k ∈ H, ∀ u : State, ∀ r : ℝ,
      grouped u k r - grouped (part sym true u) k r = grouped (part sym false u) k r) ↔
    OnLine H ∨ ∃ G : AddSubgroup Lattice, H = ↑G := by
  rw [← classification zero sym]
  refine ⟨fun valid => ?_, fun h _ hk => at_rate sym h hk⟩
  by_contra bad
  obtain ⟨p,q,hk,hp,hq,ne⟩ := missing bad
  obtain ⟨u,_,fail⟩ := witness sym hp hq ne
  exact fail (valid _ hk u _)

/-- The retained equation on an actual forced arc, including the line case. -/
theorem equation (closed : Closed H) {v : ℝ → State} {f : ℝ → Coeffs} {l b t : ℝ}
    (hv : Arc v f l b) (ht : t ∈ Set.Ico l b) (hk : k ∈ H) :
    HasDerivWithinAt (fun s => (part sym true (v s)).val k)
      (vectorField 1 (part sym true (v t)).val k + f t k +
        bilinear (part sym false (v t)).val (part sym false (v t)).val k) (Set.Ici t) t := by
  simp only [kept_row, hk, if_true]
  refine (hv.equation t ht k).congr_deriv ?_
  rw [← residual sym closed hk]
  simp only [vectorField, laplacian, kept_row, hk, if_true]
  abel

/-- Testing just the right derivative at release on every unforced coast
already detects every obstruction to (29). -/
theorem coast_iff (zero : 0 ∈ H) :
    (∀ k ∈ H, ∀ u : State,
      HasDerivWithinAt (fun t => (part sym true (Toromi.PeriodicIVP.flow.value u t)).val k)
        (vectorField 1 (part sym true u).val k +
          bilinear (part sym false u).val (part sym false u).val k) (Set.Ici 0) 0) ↔
    OnLine H ∨ ∃ G : AddSubgroup Lattice, H = ↑G := by
  rw [← residual_iff sym zero]
  refine forall_congr' fun k => forall_congr' fun hk => forall_congr' fun u => ?_
  have d := Toromi.OpeningWeight.coefficient_right Toromi.PeriodicIVP.flow u k le_rfl
    (Toromi.PeriodicIVP.flow.positive _)
  rw [Toromi.PeriodicIVP.flow.initial] at d
  simp only [kept_row, hk, if_true, sub_eq_iff_eq_add']
  constructor
  · intro actual
    have eq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ d actual
    simpa only [vectorField, laplacian, kept_row, hk, if_true, add_assoc, add_right_inj] using eq
  · intro h
    apply d.congr_deriv
    simp only [vectorField, laplacian, kept_row, hk, if_true, add_assoc, h]

end
end APulso.SheetConverse
