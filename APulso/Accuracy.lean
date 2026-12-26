import APulso.Observation
import Mathlib.Data.Nat.Log

/-! One message is written while the history is available. A question is
selected only after erasure. We allow arbitrary real estimates and require
the error bound on every history and every question. Neither set need be
finite. For a public menu varying with the record, one may give unavailable
questions a common default answer. -/

namespace APulso
noncomputable section

variable {H R I : Type*} {B L K ε : ℝ}

/-- Both maps are fixed in advance. Only the reader learns the selected mark. -/
def ApproxWithBits (record : H → R) (answer : H → I → ℝ) (ε : ℝ) (b : ℕ) : Prop :=
  ∃ (send : H → Fin b → Bool) (read : R → (Fin b → Bool) → I → ℝ),
    ∀ h i, |read (record h) (send h) i - answer h i| ≤ ε

/-- The endpoints need not be attained. We use this only on nonempty,
bounded sets. The estimate itself need not be a possible answer. -/
def midrange (s : Set ℝ) : ℝ := (sInf s + sSup s) / 2

theorem abs_midrange_sub_le {s : Set ℝ} {x d : ℝ} (hx : x ∈ s)
    (span : ∀ y ∈ s, ∀ z ∈ s, |y - z| ≤ d) :
    |midrange s - x| ≤ d / 2 := by
  have ne : s.Nonempty := ⟨x, hx⟩
  have diff (y) (hy : y ∈ s) (z) (hz : z ∈ s) : y - z ≤ d :=
    (le_abs_self _).trans (span y hy z hz)
  have lo : BddBelow s := ⟨x - d, fun y hy => sub_le_comm.mp (diff x hx y hy)⟩
  have hi : BddAbove s := ⟨x + d, fun y hy => by linarith only [diff y hy x hx]⟩
  have width : sSup s ≤ sInf s + d := by
    refine csSup_le ne fun y hy => sub_le_iff_le_add.mp (le_csInf ne ?_)
    exact fun z hz => sub_le_comm.mp (diff y hy z hz)
  rw [midrange, abs_le]
  constructor <;> linarith only [csInf_le lo hx, le_csSup hi hx, width]

theorem abs_midrange_le {s : Set ℝ} (ne : s.Nonempty)
    (bound : ∀ x ∈ s, |x| ≤ B) : |midrange s| ≤ B := by
  have lo : ∀ x ∈ s, -B ≤ x := fun x hx => (abs_le.mp (bound x hx)).1
  have hi : ∀ x ∈ s, x ≤ B := fun x hx => (abs_le.mp (bound x hx)).2
  have order := csInf_le_csSup ne ⟨-B, lo⟩ ⟨B, hi⟩
  rw [midrange, abs_le]
  constructor <;> linarith only [le_csInf ne lo, csSup_le ne hi, order]

/-- A fixed record permits one estimate at each mark exactly when each
pair of histories sharing that record is within twice the tolerance there. -/
theorem approx_decoder_iff (record : H → R) (answer : H → I → ℝ) (ε : ℝ) :
    (∃ read : R → I → ℝ, ∀ h i, |read (record h) i - answer h i| ≤ ε) ↔
      ∀ h g, record h = record g → ∀ i, |answer h i - answer g i| ≤ 2 * ε := by
  constructor
  · rintro ⟨read, ok⟩ h g same i
    have left := ok h i
    rw [same, abs_sub_comm] at left
    rw [two_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add left (ok g i))
  · intro agree
    let values (r : R) (i : I) := {x : ℝ | ∃ h, record h = r ∧ answer h i = x}
    refine ⟨fun r i => midrange (values r i), fun h i => ?_⟩
    have mem : answer h i ∈ values (record h) i := ⟨h, rfl, rfl⟩
    have span : ∀ y ∈ values (record h) i, ∀ z ∈ values (record h) i, |y - z| ≤ 2 * ε := by
      rintro _ ⟨g, hg, rfl⟩ _ ⟨k, hk, rfl⟩
      exact agree g k (hg.trans hk.symm) i
    simpa using abs_midrange_sub_le mem span

/-- A message partitions each public record. Its cells must work for
every possible late question, including when the answers are exactly
two tolerances apart. -/
theorem approxWithBits_iff (record : H → R) (answer : H → I → ℝ) (ε : ℝ) (b : ℕ) :
    ApproxWithBits record answer ε b ↔
      ∃ send : H → Fin b → Bool, ∀ h g, record h = record g → send h = send g →
        ∀ i, |answer h i - answer g i| ≤ 2 * ε := by
  constructor
  · rintro ⟨send, read, ok⟩
    have agree := (approx_decoder_iff (fun h => (record h, send h)) answer ε).mp
      ⟨fun p => read p.1 p.2, ok⟩
    exact ⟨send, fun h g hr hm => agree h g (Prod.ext hr hm)⟩
  · rintro ⟨send, agree⟩
    obtain ⟨read, ok⟩ := (approx_decoder_iff (fun h => (record h, send h)) answer ε).mpr
      (fun h g eq => agree h g (congrArg Prod.fst eq) (congrArg Prod.snd eq))
    exact ⟨send, fun r m => read (r, m), ok⟩

variable {record : H → R} {answer : H → I → ℝ} {b : ℕ}

/-- The receiver can restore a known offset separately at each mark. -/
theorem ApproxWithBits.add_public (scheme : ApproxWithBits record answer ε b)
    (known : R → I → ℝ) :
    ApproxWithBits record (fun h i => answer h i + known (record h) i) ε b := by
  obtain ⟨send, read, ok⟩ := scheme
  refine ⟨send, fun r m i => read r m i + known r i, fun h i => ?_⟩
  simpa only [add_sub_add_right_eq_sub] using ok h i

/-- A single reader sees just the saved bits and the key of the chosen
question. The key can be as small as a time bin. -/
def ReadAt {J : Type*} (key : H → I → J) (target : H → I → ℝ) (ε : ℝ) (b : ℕ) : Prop :=
  ∃ (send : H → Fin b → Bool) (read : (Fin b → Bool) → J → ℝ),
    ∀ h i, |read (send h) (key h i) - target h i| ≤ ε

theorem ReadAt.of_visible {J : Type*} {key : H → I → J}
    (scheme : ReadAt key answer ε b)
    (visible : ∀ h g, record h = record g → key h = key g) :
    ApproxWithBits record answer ε b := by
  obtain ⟨send, read, ok⟩ := scheme
  apply (approxWithBits_iff _ _ _ _).mpr
  refine ⟨send, fun h g hr hs i => ?_⟩
  have left := ok h i
  rw [hs, visible h g hr, abs_sub_comm] at left
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add left (ok g i))

/-- Encode a finite message alphabet in binary. Unused words may return zero. -/
theorem readAt_of_finite {M J : Type*} [Fintype M] {key : H → I → J}
    (send : H → M) (read : M → J → ℝ)
    (ok : ∀ h i, |read (send h) (key h i) - answer h i| ≤ ε)
    (width : Fintype.card M ≤ 2 ^ b) : ReadAt key answer ε b := by
  obtain ⟨e⟩ : Nonempty (M ↪ (Fin b → Bool)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [Fintype.card_fun] using width
  refine ⟨e ∘ send, Function.extend e read (fun _ _ => 0), ?_⟩
  intro h i
  simp only [Function.comp_apply, e.injective.extend_apply]
  exact ok h i

/-- Equal-width bins on [0,L]. Clipping defines the index on arbitrary
inputs too, including unused public records. -/
def floorBin (L ε x : ℝ) : Fin (⌊L / ε⌋₊ + 1) :=
  ⟨min ⌊x / ε⌋₊ ⌊L / ε⌋₊, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem floorBin_bounds {x : ℝ} (he : 0 < ε) (hx : 0 ≤ x ∧ x ≤ L) :
    (floorBin L ε x).val * ε ≤ x ∧ x < ((floorBin L ε x).val + 1 : ℝ) * ε := by
  have le := Nat.floor_mono (div_le_div_of_nonneg_right hx.2 he.le)
  simp only [floorBin, min_eq_left le]
  exact ⟨(le_div_iff₀ he).mp (Nat.floor_le (div_nonneg hx.1 he.le)),
    (div_lt_iff₀ he).mp (Nat.lt_floor_add_one _)⟩

theorem abs_sub_le_of_floorBin_eq {x y : ℝ} (he : 0 < ε)
    (hx : 0 ≤ x ∧ x ≤ L) (hy : 0 ≤ y ∧ y ≤ L)
    (same : floorBin L ε x = floorBin L ε y) : |x - y| ≤ ε := by
  have xbin := floorBin_bounds he hx
  rw [same] at xbin
  have ybin := floorBin_bounds he hy
  rw [abs_le]
  constructor <;> linarith only [xbin.1, xbin.2, ybin.1, ybin.2]

/-- A scalar in [-B,B] is stored by the index of a bin of width ε. -/
def scalarCode (B ε x : ℝ) := floorBin (2 * B) ε (x + B)

def scalarRead (B ε : ℝ) (j : Fin (⌊2 * B / ε⌋₊ + 1)) : ℝ :=
  (j.val + 1/2 : ℝ) * ε - B

theorem scalarRead_code {x : ℝ} (he : 0 < ε) (hx : |x| ≤ B) :
    |scalarRead B ε (scalarCode B ε x) - x| ≤ ε / 2 := by
  have pos : 0 ≤ x + B ∧ x + B ≤ 2 * B := by
    rw [abs_le] at hx
    constructor <;> linarith
  obtain ⟨lo, hi⟩ := floorBin_bounds he pos
  rw [scalarRead, scalarCode, abs_le]
  constructor <;> linarith only [lo, hi]

/-- One binary field per public bin, each storing one quantized midrange. -/
def binBits (bins : ℕ) (B ε : ℝ) : ℕ :=
  Nat.clog 2 (⌊2 * B / ε⌋₊ + 1) * bins

/-- The sender groups questions by key. On a single
history, answers in one group vary by at most ε. The midrange costs
at most ε/2 in error and the finite encoding costs at most another ε/2. -/
theorem readAt_of_bins {J : Type*} [Fintype J] (bin : H → I → J)
    (he : 0 < ε) (bounded : ∀ h i, |answer h i| ≤ B)
    (osc : ∀ h i j, bin h i = bin h j → |answer h i - answer h j| ≤ ε) :
    ReadAt bin answer ε (binBits (Fintype.card J) B ε) := by
  classical
  let values (h : H) (k : J) := {x : ℝ | ∃ i, bin h i = k ∧ answer h i = x}
  let send (h : H) (k : J) := scalarCode B ε (midrange (values h k))
  apply readAt_of_finite send (fun m k => scalarRead B ε (m k))
  · intro h i
    let s := values h (bin h i)
    have mem : answer h i ∈ s := ⟨i, rfl, rfl⟩
    have bound : |midrange s| ≤ B := by
      apply abs_midrange_le ⟨_, mem⟩
      rintro _ ⟨j, _, rfl⟩
      exact bounded h j
    have span : ∀ y ∈ s, ∀ z ∈ s, |y - z| ≤ ε := by
      rintro _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩
      exact osc h j k (hj.trans hk.symm)
    refine (abs_sub_le _ (midrange s) _).trans ?_
    exact (add_le_add (scalarRead_code he bound) (abs_midrange_sub_le mem span)).trans
      (le_of_eq (add_halves ε))
  · rw [Fintype.card_fun, Fintype.card_fin, binBits, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

/-- Whenever the public record supplies the bin, it suffices for decoding. -/
theorem approxWithBits_of_bins {J : Type*} [Fintype J] (bin : R → I → J)
    (he : 0 < ε) (bounded : ∀ h i, |answer h i| ≤ B)
    (osc : ∀ h i j, bin (record h) i = bin (record h) j → |answer h i - answer h j| ≤ ε) :
    ApproxWithBits record answer ε (binBits (Fintype.card J) B ε) := by
  exact (readAt_of_bins (fun h => bin (record h)) he bounded osc).of_visible
    (fun _ _ eq => congrArg bin eq)

/-- Uniform width for a profile controlled by one public coordinate in
[0,L], with Lipschitz constant K and answer bound B. -/
def coordinateBits (L K B ε : ℝ) : ℕ :=
  binBits (⌊|K| * L / ε⌋₊ + 1) B ε

/-- Bucket the scaled coordinate. No ordering or lower bound on the
spacing of the marks is required. Visibility allows the receiver to
locate each bin without a separately transmitted position. -/
theorem approxWithBits_of_coordinate (coord : H → I → ℝ)
    (visible : ∀ h g, record h = record g → coord h = coord g) (he : 0 < ε)
    (bounded : ∀ h i, |answer h i| ≤ B)
    (range : ∀ h i, 0 ≤ coord h i ∧ coord h i ≤ L)
    (lip : ∀ h i j, |answer h i - answer h j| ≤ K * |coord h i - coord h j|) :
    ApproxWithBits record answer ε (coordinateBits L K B ε) := by
  obtain ⟨locate, ok⟩ := (decoder_iff record coord).mpr (fun ⦃h g⦄ => visible h g)
  let bin (r : R) (i : I) := floorBin (|K| * L) ε (|K| * locate r i)
  have scaled (h : H) (i : I) : 0 ≤ |K| * coord h i ∧ |K| * coord h i ≤ |K| * L :=
    ⟨mul_nonneg (abs_nonneg _) (range h i).1,
      mul_le_mul_of_nonneg_left (range h i).2 (abs_nonneg _)⟩
  unfold coordinateBits
  rw [← Fintype.card_fin (⌊|K| * L / ε⌋₊ + 1)]
  apply approxWithBits_of_bins bin he bounded
  intro h i j same
  simp only [bin, ok h] at same
  have close := abs_sub_le_of_floorBin_eq he (scaled h i) (scaled h j) same
  rw [← mul_sub, abs_mul, abs_abs] at close
  exact (lip h i j).trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _)).trans close)

end
end APulso
