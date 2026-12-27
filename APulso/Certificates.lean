import APulso.Terminal

/-! How many matching questions admit a narrow report? A report is allowed
to depend on the message and the question. Even when its radius is large,
it must cover all the answers consistent with what the reader knows. -/

namespace APulso
noncomputable section

/-- If two runs give one record, a radius computed only from that record
must cover at least half their separation. Applies to rounded records too. -/
theorem record_radius {Run Obs : Type*} (see : Run → Obs) (value : Run → ℝ)
    (guess budget : Obs → ℝ) (valid : ∀ x, |value x - guess (see x)| ≤ budget (see x))
    {x y : Run} (e : see x = see y) :
    |value x - value y| / 2 ≤ budget (see x) := by
  have hy := valid y
  rw [← e, abs_sub_comm] at hy
  linarith [abs_sub_le (value x) (guess (see x)) (value y), valid x]

variable {n m : ℕ} {ε : ℝ}

/-- The common public record is fixed, so it can be absorbed into both
reader functions. A narrow answer at (i,i) requires an exclusive word
for i. At least one word has to serve the remaining rows. -/
theorem narrow_lt (a : Fin n → Fin n → ℝ)
    (apart : ∀ i j, i ≠ j → 2 * ε < |a i i - a j i|) (few : m < n)
    (send : Fin n → Fin m) (guess radius : Fin m → Fin n → ℝ)
    (valid : ∀ i j, |a i j - guess (send i) j| ≤ radius (send i) j) :
    (Finset.univ.filter fun i => radius (send i) i ≤ ε).card < m := by
  let good := Finset.univ.filter fun i => radius (send i) i ≤ ε
  have alone {i j} (hi : i ∈ good) (e : send i = send j) : i = j := by
    have cost := record_radius send (fun x => a x i) (fun w => guess w i)
      (fun w => radius w i) (fun x => valid x i) e
    by_contra ne
    linarith only [apart i j ne, cost, (Finset.mem_filter.mp hi).2]
  have size : (good.image send).card = good.card :=
    Finset.card_image_iff.mpr (fun _ hi _ _ e => alone hi e)
  have missing : good.image send ⊂ Finset.univ := by
    refine ⟨Finset.subset_univ _, fun full => ?_⟩
    have all : Finset.univ ⊆ good := by
      intro i _
      obtain ⟨j, hj, e⟩ := Finset.mem_image.mp (full (Finset.mem_univ (send i)))
      exact (alone hj e) ▸ hj
    have h := Finset.card_le_card all
    have h' := Finset.card_le_univ (good.image send)
    rw [size] at h'
    simp only [Finset.card_univ, Fintype.card_fin] at h h'
    omega
  simpa only [size, Finset.card_univ, Fintype.card_fin] using
    Finset.card_lt_card missing

/-- Spend k words naming the first k rows and one word on all the rest.
On this finite table the reader can store the exact answers of a named
row. A known common bound suffices for the other word. -/
theorem name_rows (a : Fin n → Fin n → ℝ)
    (bounded : ∀ i j, a i j ∈ Set.Icc (0:ℝ) 1)
    {k : ℕ} (spare : k < m) :
    ∃ (send : Fin n → Fin m) (guess radius : Fin m → Fin n → ℝ),
      (∀ i j, |a i j - guess (send i) j| ≤ radius (send i) j) ∧
      ∀ i j, radius (send i) j = if i.val < k then 0 else 1/2 := by
  let send (i : Fin n) : Fin m := ⟨min i.val k, lt_of_le_of_lt (min_le_right _ _) spare⟩
  let guess (w : Fin m) (j : Fin n) :=
    if h : w.val < k ∧ w.val < n then a ⟨w.val,h.2⟩ j else 1/2
  let radius (w : Fin m) (_ : Fin n) := if w.val < k then (0:ℝ) else 1/2
  refine ⟨send, guess, radius, ?_, ?_⟩
  · intro i j
    by_cases hi : i.val < k
    · simp [send, guess, radius, min_eq_left hi.le, hi, i.isLt]
    · simp [send, guess, radius, min_eq_right (le_of_not_gt hi), abs_le]
      constructor <;> linarith only [(bounded i j).1, (bounded i j).2]
  · intro i j
    simp [send, radius]

namespace Modes
variable {T R η : ℝ}

/-- Use a stock of words before learning the test, or observe a single
threshold comparison on the edited flow after learning the test. Even a
noisy comparison at one wait predicts the answer at every other wait. -/
theorem terminal_certificates (ht : 0 < T) (hr : 0 < R) (small : R ≤ 1/24)
    (pos : 0 < η) (n : ℕ) :
    ∃ (w : Fin n → Returns T) (d : Fin n → Ball R),
      (∀ i j, publicRecord (w i).val = publicRecord (w j).val) ∧
      (∀ (s ε : ℝ), 0 ≤ s → 2*(η + ε) ≤ 1 - matched R s →
        ∀ (m : ℕ), m < n → ∀ (send : Fin n → Fin m) (guess radius : Fin m → Fin n → ℝ),
        (∀ i j, |terminal s (w i) (d j) - guess (send i) j| ≤ radius (send i) j) →
        (Finset.univ.filter fun i => radius (send i) i ≤ ε).card < m) ∧
      ∀ (i j : Fin n) (s δ z : ℝ), 0 ≤ s → 2*(η + δ) ≤ 1 - matched R s →
        |z - terminal s (w i) (d j)| ≤ δ →
        ∀ t, 0 ≤ t → |terminal t (w i) (d j) -
          (if z < (1 + matched R s)/2 then matched R t else 1)| < η := by
  obtain ⟨w,d,equal,table⟩ := terminal_table ht hr small pos n
  refine ⟨w,d,equal,?_,?_⟩
  · intro s ε hs gap m few send guess radius valid
    apply narrow_lt (fun i j => terminal s (w i) (d j)) _ few send guess radius valid
    intro i j ne
    have hit := table i i s hs
    have miss := table j i s hs
    rw [if_pos rfl, abs_lt] at hit
    rw [if_neg ne.symm, abs_lt] at miss
    refine lt_of_lt_of_le ?_ (neg_le_abs _)
    linarith only [hit.2, miss.1, gap]
  · intro i j s δ z hs gap meter t ht'
    have r := table i j s hs
    rw [abs_lt] at r
    rw [abs_le] at meter
    have bit : z < (1 + matched R s)/2 ↔ i = j := by
      split at r
      · exact iff_of_true (by linarith only [gap, r.2, meter.2]) ‹i = j›
      · exact iff_of_false (by linarith only [gap, r.1, meter.1]) ‹i ≠ j›
    simp only [bit]
    exact table i j t ht'

/-- A finite list of returns can always attain the advertised count.
Together with terminal_certificates this gives the exact maximum on
the separated tables. The common fallback is [0,1]. -/
theorem name_returns (w : Fin n → Returns T) (d : Fin n → Ball R) (s : ℝ)
    (stock : 0 < m) (few : m < n) (he : 0 ≤ ε) (small : ε < 1/2) :
    ∃ (send : Fin n → Fin m) (guess radius : Fin m → Fin n → ℝ),
      (∀ i j, |terminal s (w i) (d j) - guess (send i) j| ≤ radius (send i) j) ∧
      (Finset.univ.filter fun i => radius (send i) i ≤ ε).card = m - 1 := by
  let k := m - 1
  have spare : k < m := Nat.sub_lt stock Nat.one_pos
  obtain ⟨send, guess, radius, valid, sizes⟩ := name_rows
    (fun i j => terminal s (w i) (d j)) (fun _ _ => fresh_mem _ _) spare
  refine ⟨send, guess, radius, valid, ?_⟩
  let f := Fin.castLE (spare.trans few).le
  have same : (Finset.univ.filter fun i => radius (send i) i ≤ ε) =
      Finset.univ.image f := by
    ext i
    rw [Finset.mem_filter, Finset.mem_image, sizes]
    constructor
    · rintro ⟨_, h⟩
      split at h
      · exact ⟨⟨i.val, by assumption⟩, Finset.mem_univ _, rfl⟩
      · exact (small.not_ge h).elim
    · rintro ⟨j, _, rfl⟩
      exact ⟨Finset.mem_univ _, by rw [if_pos (show (f j).val < k from j.isLt)]; exact he⟩
  rw [same, Finset.card_image_of_injective _ (Fin.castLE_injective _),
    Finset.card_univ, Fintype.card_fin]

end Modes
end
end APulso
