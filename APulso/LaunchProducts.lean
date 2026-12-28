import APulso.ThreeRows

/-! The derivatives of the marked effect are linear measurements of
a rectangular table. The support restriction applies only at launch. -/

namespace APulso.Interference.Cosine.Profile.Products
open Complex (I)
open ThreeRows
noncomputable section

def turn (j : ℤ) : ℂ := (-I)^j.natAbs

def raw (p : Profile) (j : ℤ) : ℂ := turn j * p.c j

def seen (p : Profile) (k : ℕ) : ℂ :=
  if k = 0 then raw p 0 else raw p k + raw p (-(k:ℤ))

def entry (p : Profile) (m j : ℕ) : ℂ :=
  if j ≤ m then seen p j else raw p (-(↑(j-m):ℤ))

abbrev Table (m : ℕ) := Fin (m+1) → Fin (2*m+1) → ℝ

def table (m : ℕ) (p : Profile) : Table m :=
  fun i j => bracket (seen p i) (entry p m j)

variable {m : ℕ}

def front (i : Fin (m+1)) : Fin (2*m+1) := ⟨i,by omega⟩

def Symmetric (g : Table m) : Prop :=
  ∀ i k, g i (front k) = g k (front i)

theorem symmetric (p : Profile) (m : ℕ) : Symmetric (table m p) := by
  intro i k
  simp [table,front,entry,show i.val ≤ m by omega,show k.val ≤ m by omega,
    bracket,Complex.mul_re]
  ring


/-- Read the first and second group of coordinates as a single list.
The second group has no entry for zero. -/
def coords (p : Profile) (m : ℕ) := fun j : Fin (2*m+1) => entry p m j

def gram (v : Fin (2*m+1) → ℂ) : Table m := fun i j => bracket (v (front i)) (v j)

theorem gram_coords (p : Profile) (m : ℕ) : gram (coords p m) = table m p := by
  funext i j
  simp [gram,coords,front,entry,table,show i.val ≤ m by omega]

/-- Every assignment of these complex coordinates comes from a launch.
The right row supplies the remainder of its reflected sum. -/
theorem realize (v : Fin (2*m+1) → ℂ) : ∃ p : Profile, p.width = m ∧ coords p m = v := by
  let a (k : ℕ) := if h : k ≤ m then v ⟨k, by omega⟩ else 0
  let b (k : ℕ) := if h : k ≤ m then v ⟨m+k,by omega⟩ else 0
  let u (j : ℤ) := if j = 0 then a 0 else if j < 0 then b j.natAbs
    else a j.natAbs - b j.natAbs
  let p : Profile := ⟨fun j => u j / turn j,m,by
    intro j outside
    simp [u,a,b,show j ≠ 0 by omega,show ¬ j.natAbs ≤ m by omega]⟩
  refine ⟨p,rfl,?_⟩
  have launch (j : ℤ) : raw p j = u j := by
    have ne : turn j ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
    exact mul_div_cancel₀ _ ne
  have sum (k : ℕ) : seen p k = a k := by
    by_cases zero : k = 0
    · simp [seen,zero,launch,u]
    simp [seen,zero,launch,u,show 0 < k by omega,show ¬(k:ℤ)<0 by omega]
  funext j
  unfold coords entry
  split
  · rename_i hj
    rw [sum]
    simp [a,hj]
  rename_i hi
  have pos : 0 < j.val - m := by omega
  rw [launch]
  simp [u,pos.ne',pos,b,show j.val-m ≤ m by omega, Nat.add_sub_of_le (by omega : m ≤ j.val)]

/- Rotate both neighbours as well as the target. The neighbour farther
from zero enters with a plus sign on each side of the centre. -/
def row : ℕ → ℝ → ℤ → (ℤ → ℝ) →ₗ[ℝ] ℝ
  | 0, _, j => LinearMap.proj j
  | n+1, μ, j =>
      (μ - (1 + (j:ℝ)^2)) • row n μ j +
      (if j ≤ 0 then (1:ℝ) else -1) • row n (μ-1) (j-1) +
      (if 0 ≤ j then (1:ℝ) else -1) • row n (μ-1) (j+1)

private theorem side (j : ℤ) :
    turn j * -I = Complex.ofReal (if j ≤ 0 then 1 else -1) * turn (j-1) := by
  unfold turn
  split
  · rw [show (j-1).natAbs = j.natAbs+1 by omega,pow_succ]
    simp
  rw [show j.natAbs = (j-1).natAbs+1 by omega,pow_succ]
  simp [mul_assoc]

theorem layer (p : Profile) (f : ℂ →ₗ[ℝ] ℝ) (n : ℕ) (μ : ℝ) (j : ℤ) :
    row n μ j (fun k => f (raw p k)) = f (turn j * Contact.layer p.z n μ j 0) := by
  induction n generalizing μ j with
  | zero => simp [row,raw,Contact.layer_zero,start]
  | succ n ih =>
    simp only [row,LinearMap.add_apply,LinearMap.smul_apply,ih,Contact.layer_step,
      ← map_smul,← map_add]
    apply congrArg f
    have other := side (-j)
    rw [show -j - 1 = -(j+1) by ring] at other
    simp only [turn,Int.natAbs_neg,neg_nonpos] at other
    have right : turn j * -I =
        Complex.ofReal (if 0 ≤ j then 1 else -1) * turn (j+1) := other
    simp only [Complex.real_smul,← mul_assoc]
    rw [← side j,← right]
    ring

private theorem reflect (n : ℕ) (μ : ℝ) (j : ℤ) (f : ℤ → ℝ) :
    row n μ j (fun k => f (-k)) = row n μ (-j) f := by
  induction n generalizing μ j with
  | zero => simp [row]
  | succ n ih =>
    simp only [row, LinearMap.add_apply, LinearMap.smul_apply, ih,
      neg_nonpos,neg_nonneg,Int.cast_neg,neg_sq,show -(j-1) = -j+1 by ring,
      show -(j+1) = -j-1 by ring]
    abel

/-- Unfold a table back into pairs of reflected and individual rows.
The reflected row at zero has been counted twice. -/
def cell (m : ℕ) (i j : ℤ) : Table m →ₗ[ℝ] ℝ :=
  if hi : i.natAbs ≤ m then
    if hj : j.natAbs ≤ m then
      let get (b : Fin (2*m+1)) : Table m →ₗ[ℝ] ℝ :=
        { toFun := fun g => g ⟨i.natAbs, by omega⟩ b
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      let both := get ⟨j.natAbs,by omega⟩
      let left := get ⟨m+j.natAbs,by omega⟩
      (if i = 0 then (2:ℝ) else 1) •
        (if j = 0 then both else if j < 0 then left else both - left)
    else 0
  else 0

private theorem scale (x y : ℂ) (r : ℝ) : bracket (r • x) y = r • bracket x y := by
  simp [bracket,Complex.mul_re,Complex.real_smul]
  ring

private theorem cell_eq (p : Profile) (hp : p.width ≤ m) (i j : ℤ) :
    cell m i j (table m p) = bracket (raw p i + raw p (-i)) (raw p j) := by
  have fold : (if i = 0 then (2:ℝ) else 1) • seen p i.natAbs =
      raw p i + raw p (-i) := by
    rcases lt_trichotomy i 0 with hi | hi | hi
    · simp [seen,hi.ne,show i.natAbs ≠ 0 by omega,
        show (i.natAbs:ℤ) = -i by omega,add_comm]
    · simp [hi,seen,two_smul]
    simp [seen,hi.ne',show i.natAbs ≠ 0 by omega,
      show (i.natAbs:ℤ) = i by omega]
  unfold cell
  by_cases hi : i.natAbs ≤ m
  case neg => simp [hi,bracket,raw,p.off i (by omega),p.off (-i) (by omega)]
  by_cases hj : j.natAbs ≤ m
  case neg => simp [hi,hj,bracket,raw,p.off j (by omega)]
  rw [dif_pos hi,dif_pos hj]
  dsimp only
  rw [LinearMap.smul_apply,← fold,scale]
  congr 1
  by_cases hz : j = 0
  · subst j
    rfl
  rw [if_neg hz]
  by_cases hn : j < 0
  · rw [if_pos hn]
    change bracket _ (entry p m (m+j.natAbs)) = _
    simp [entry,show ¬ m+j.natAbs ≤ m by omega,show (j.natAbs:ℤ) = -j by omega]
  rw [if_neg hn,LinearMap.sub_apply]
  change bracket (seen p i.natAbs) (entry p m j.natAbs) -
    bracket (seen p i.natAbs) (entry p m (m+j.natAbs)) = _
  rw [entry,entry,if_pos hj,if_neg (show ¬ m+j.natAbs ≤ m by omega),Nat.add_sub_cancel_left]
  have s : seen p j.natAbs = raw p j + raw p (-j) := by
    rw [seen,if_neg (by omega),show (j.natAbs:ℤ) = j by omega]
  rw [s,show (j.natAbs:ℤ) = j by omega]
  simp [bracket,mul_add]

def pair (m i j : ℕ) : Table m →ₗ[ℝ] ℝ :=
  (1/2 : ℝ) • (row i (-1) 0).comp
    (LinearMap.pi fun a => (row j 0 (-1)).comp (LinearMap.pi (cell m a)))

private def against (y : ℂ) : ℂ →ₗ[ℝ] ℝ where
  toFun x := bracket x y
  map_add' := by intros; simp [bracket,add_mul]
  map_smul' := by intros; apply scale

private def withFirst (x : ℂ) : ℂ →ₗ[ℝ] ℝ where
  toFun y := bracket x y
  map_add' := by intros; simp [bracket,mul_add]
  map_smul' := by intros; simp [bracket,Complex.real_smul,Complex.mul_re]; ring

theorem pair_eq (p : Profile) (hp : p.width ≤ m) (i j : ℕ) :
    pair m i j (table m p) = Contact.terms p.z 0 i j 0 := by
  let y := turn (-1) * Contact.layer p.z j 0 (-1) 0
  let f := fun k => against y (raw p k)
  have inner (k : ℤ) : row j 0 (-1) (fun l => cell m k l (table m p)) = f k + f (-k) := by
    simp_rw [cell_eq p hp]
    change row j 0 (-1) (fun l => withFirst (raw p k + raw p (-k)) (raw p l)) = _
    rw [layer]
    change against y (raw p k + raw p (-k)) = _
    rw [map_add]
  change (1/2:ℝ) • row i (-1) 0 (fun k => row j 0 (-1) (fun l => cell m k l (table m p))) = _
  simp_rw [inner]
  rw [show (fun k => f k + f (-k)) = f + (fun k => f (-k)) from rfl,
    map_add,reflect,neg_zero,smul_eq_mul]
  unfold f
  rw [layer]
  change 1/2 * (bracket _ y + bracket _ y) = _
  norm_num [y,turn,Contact.terms,bracket]
  ring

def test (m : ℕ) : ℕ → ℕ → ℕ → Table m →ₗ[ℝ] ℝ
  | 0, i, j => pair m i j
  | n+1, i, j => test m n (i+1) j + test m n i (j+1)

theorem test_eq (p : Profile) (hp : p.width ≤ m) (n i j : ℕ) :
    test m n i j (table m p) = Contact.terms p.z n i j 0 := by
  induction n generalizing i j with
  | zero => exact pair_eq p hp i j
  | succ n ih => rw [test,LinearMap.add_apply,ih,ih,Contact.terms]

def measure (m N : ℕ) : Table m →ₗ[ℝ] (Fin N → ℝ) :=
  LinearMap.pi fun n => test m n 0 0

def record (N : ℕ) (p : Profile) := fun n : Fin N => Contact.order p.z n 0

theorem measure_table (p : Profile) (hp : p.width ≤ m) (N : ℕ) :
    measure m N (table m p) = record N p := by
  funext n
  exact test_eq p hp n 0 0

end
end APulso.Interference.Cosine.Profile.Products
