import APulso.BrocotLattice
import APulso.CyclicSheets

/-! Common columns at a bounded alternating difference of heat rates.
The integer normal to a plane need not be primitive. We first divide
out its common factor, then count the multiples of each direction. -/

namespace APulso.SquarePlane
open Toromi.Sobolev Finset CyclicSheets

/-- The diagonal of the row Gram matrix counts just one row. -/
theorem cube_count {r : ℕ} (hr : 0 < r) :
    ((cube (2*r)).card : ℝ) ≤ 125 * (r:ℝ)^3 := by
  rw [card_cube]
  have h : 2*(2*r)+1 ≤ 5*r := by omega
  calc
    _ ≤ ((5*r : ℕ) : ℝ)^3 := by exact_mod_cast Nat.pow_le_pow_left h 3
    _ = _ := by push_cast; ring

/-- An integer displacement written as a multiple of its normal. -/
def scale (t : ℕ) (n : Lattice) : Lattice :=
  (t*n.1, t*n.2.1, t*n.2.2)

private theorem scale_dot (t : ℕ) (n k : Lattice) :
    dot (scale t n) k = t * dot n k := by
  simp only [scale, dot]
  ring

private theorem scale_radius (t : ℕ) (n : Lattice) :
    radius (scale t n) = t * radius n := by
  simp only [scale, radius, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]

/-- A Bézout vector certifies the primitive normal. -/
private theorem normal (d : Lattice) (hd : d ≠ 0) :
    ∃ (t : ℕ) (n : Lattice), 0 < t ∧ d = scale t n ∧ ∃ e, dot n e = 1 := by
  let g : ℤ := Int.gcd d.2.1 d.2.2
  let t := Int.gcd d.1 g
  have hg : (t : ℤ) ∣ g := Int.gcd_dvd_right ..
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left d.1 g
  obtain ⟨b,hb⟩ := hg.trans (Int.gcd_dvd_left d.2.1 d.2.2)
  obtain ⟨c,hc⟩ := hg.trans (Int.gcd_dvd_right d.2.1 d.2.2)
  let n : Lattice := (a,b,c)
  have eq : d = scale t n := Prod.ext ha (Prod.ext hb hc)
  have pos : 0 < t := Nat.pos_of_ne_zero fun h => hd (by rw [eq,h]; ext <;> simp [scale])
  let e : Lattice := (Int.gcdA d.1 g,
    Int.gcdB d.1 g * Int.gcdA d.2.1 d.2.2, Int.gcdB d.1 g * Int.gcdB d.2.1 d.2.2)
  refine ⟨t,n,pos,eq,e,?_⟩
  apply mul_left_cancel₀ (show (t:ℤ) ≠ 0 by positivity)
  rw [← scale_dot, ← eq, mul_one]
  have h : g = d.2.1 * Int.gcdA d.2.1 d.2.2 + d.2.2 * Int.gcdB d.2.1 d.2.2 :=
    Int.gcd_eq_gcd_ab ..
  simp only [e,dot,t]
  rw [Int.gcd_eq_gcd_ab d.1 g, h]
  ring

/-- Translate the two free coordinates by a residue of the Bézout
vector. The missing coordinate has coefficient ±m. -/
private def code (m : ℕ) (e : Lattice) (x : Lattice × ℕ) : ℤ × ℤ :=
  (x.1.2.1 + (x.2*e.2.1) % m, x.1.2.2 + (x.2*e.2.2) % m)

private theorem read (n e k : Lattice) (m j : ℕ)
    (he : dot n e = 1) (hm : n.1.natAbs = m) :
    n.2.1 * (code m e (k,j)).1 + n.2.2 * (code m e (k,j)).2 ≡
      dot n k + j [ZMOD (m : ℤ)] := by
  have dv : (m : ℤ) ∣ n.1 := hm ▸ Int.natAbs_dvd_self
  calc
    _ ≡ n.2.1 * (k.2.1 + j*e.2.1) + n.2.2 * (k.2.2 + j*e.2.2) [ZMOD (m : ℤ)] :=
      (((Int.ModEq.refl _).add (Int.mod_modEq _ _)).mul_left _).add
        (((Int.ModEq.refl _).add (Int.mod_modEq _ _)).mul_left _)
    _ ≡ n.1 * (k.1 + j*e.1) + (n.2.1 * (k.2.1 + j*e.2.1) +
        n.2.2 * (k.2.2 + j*e.2.2)) [ZMOD (m : ℤ)] :=
      Int.right_modEq_add_iff.mpr (dvd_mul_of_dvd_left dv _)
    _ = dot n k + j * dot n e := by simp only [dot]; ring
    _ = _ := by rw [he,mul_one]

private theorem first_plane {r m : ℕ} (hr : 0 < r) (mp : 0 < m) (mr : m ≤ 4*r)
    (n e : Lattice) (he : dot n e = 1) (hm : n.1.natAbs = m)
    (S : Finset Lattice) (hs : S ⊆ cube (2*r))
    (flat : ∀ k ∈ S, ∀ l ∈ S, dot n k = dot n l) :
    S.card * m ≤ 81*r^2 := by
  let s := Icc (-(2*r : ℤ)) (6*r : ℤ)
  have bound (k a : ℤ) (hk : k.natAbs ≤ 2*r) : k + a % m ∈ s := by
    have lo := Int.emod_nonneg a (show (m:ℤ) ≠ 0 by positivity)
    have hi := Int.emod_lt_of_pos a (show (0:ℤ) < m by positivity)
    rw [mem_Icc]
    omega
  have size : #(S ×ˢ range m) ≤ #(s ×ˢ s) := by
    apply card_le_card_of_injOn (code m e)
    · rintro ⟨k,j⟩ hx
      have hk := (mem_cube _ _).mp (hs (mem_product.mp hx).1)
      simp only [radius,max_le_iff] at hk
      exact mem_product.mpr ⟨bound _ _ hk.2.1,bound _ _ hk.2.2⟩
    · rintro ⟨k,i⟩ hk ⟨l,j⟩ hl eq
      obtain ⟨kS,im⟩ := mem_product.mp hk
      obtain ⟨lS,jm⟩ := mem_product.mp hl
      rw [mem_range] at im jm
      have h := read n e k m i he hm
      rw [eq,flat k kS l lS] at h
      have z := Int.ModEq.add_left_cancel' _ (h.symm.trans (read n e l m j he hm))
      have ij : i = j := by
        change (i : ℤ) % m = (j : ℤ) % m at z
        rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at z
        omega
      subst j
      simp only [code,Prod.mk.injEq,add_left_inj] at eq
      have hn : n.1 ≠ 0 := by omega
      have f := flat k kS l lS
      rw [dot,dot,eq.1,eq.2] at f
      have ha := mul_left_cancel₀ hn (add_right_cancel (add_right_cancel f))
      exact Prod.ext (Prod.ext ha (Prod.ext eq.1 eq.2)) rfl
  rw [card_product,card_range,card_product,show s.card = 8*r+1 by
    rw [Int.card_Icc]; omega] at size
  exact size.trans ((Nat.mul_le_mul (show 8*r+1 ≤ 9*r by omega) (by omega : 8*r+1 ≤ 9*r)).trans_eq
    (by ring))

private theorem orient (n : Lattice) :
    ∃ f : Lattice → Lattice, Function.Injective f ∧ (∀ k, radius (f k) = radius k) ∧
      (∀ k, dot (f n) (f k) = dot n k) ∧ (f n).1.natAbs = radius n := by
  let rot : Lattice → Lattice := fun k => (k.2.1,k.2.2,k.1)
  have inj : Function.Injective rot := fun _ _ h => congrArg rot (congrArg rot h)
  have size (k) : radius (rot k) = radius k := by simp only [rot,radius]; omega
  have keep (a b) : dot (rot a) (rot b) = dot a b := by simp only [rot,dot]; ring
  by_cases first : n.1.natAbs = radius n
  · exact ⟨id,Function.injective_id,fun _ => rfl,fun _ => rfl,first⟩
  by_cases second : n.2.1.natAbs = radius n
  · exact ⟨rot,inj,size,keep n,second⟩
  have third : n.2.2.natAbs = radius n := by unfold radius at *; omega
  exact ⟨rot ∘ rot,inj.comp inj,fun k => (size _).trans (size k),
    fun k => (keep _ _).trans (keep n k),third⟩

private theorem normal_pos {n e : Lattice} (he : dot n e = 1) : 0 < radius n := by
  by_contra! h
  unfold radius at h
  have a : n.1 = 0 := by omega
  have b : n.2.1 = 0 := by omega
  have c : n.2.2 = 0 := by omega
  simp [dot,a,b,c] at he

/-- The plane can have any integer offset. Translate its projection
once for every residue modulo the largest coordinate of the normal. -/
theorem plane_count {r : ℕ} (hr : 0 < r) (n e : Lattice) (he : dot n e = 1)
    (nr : radius n ≤ 4*r) (S : Finset Lattice) (hs : S ⊆ cube (2*r))
    (flat : ∀ k ∈ S, ∀ l ∈ S, dot n k = dot n l) :
    S.card * radius n ≤ 81*r^2 := by
  obtain ⟨f,inj,size,keep,first⟩ := orient n
  rw [← card_image_of_injective S inj]
  apply first_plane hr (normal_pos he) nr (f n) (f e) ((keep e).trans he) first
  · intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    rw [mem_cube,size]
    exact (mem_cube _ _).mp (hs hx)
  · intro k hk l hl
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hl
    rw [keep,keep,flat x hx y hy]

/-- Use one common column as origin. A bounded mark puts the rest
on at most 2D+1 parallel planes, with the same primitive normal. -/
theorem parallel_count {r D t : ℕ} (hr : 0 < r) (ht : 0 < t)
    {p p' n e : Lattice} (hd : p-p' = scale t n) (he : dot n e = 1)
    (nr : radius n ≤ 4*r) (S : Finset Lattice) (hs : S ⊆ cube (2*r))
    (mark : ∀ k ∈ S, ∀ l ∈ S, |-2 * dot (p-p') (k-l)| ≤ (D:ℤ)) :
    S.card * radius n ≤ (2*D+1) * (81*r^2) := by
  obtain h | ⟨l,hl⟩ := S.eq_empty_or_nonempty
  · simp [h]
  let d (k : Lattice) := -2 * dot (p-p') (k-l)
  let levels := Icc (-(D:ℤ)) D
  have cover : ∀ k ∈ S, d k ∈ levels :=
    fun k hk => mem_Icc.mpr (abs_le.mp (mark k hk l hl))
  have same (k j) (h : d k = d j) : dot n k = dot n j := by
    have e := mul_left_cancel₀ (by norm_num : (-2 : ℤ) ≠ 0) h
    rw [hd,scale_dot,scale_dot] at e
    have g := mul_left_cancel₀ (show (t:ℤ) ≠ 0 by positivity) e
    have sub (a : Lattice) : dot n (a-l) = dot n a - dot n l := by
      simp only [dot,Prod.fst_sub,Prod.snd_sub]
      ring
    rwa [sub,sub,sub_left_inj] at g
  rw [card_eq_sum_ones,← sum_fiberwise_of_maps_to cover,sum_mul]
  calc
    _ ≤ ∑ _ ∈ levels, 81*r^2 := by
      apply sum_le_sum
      intro b _
      rw [← card_eq_sum_ones]
      exact plane_count hr n e he nr _ ((filter_subset _ _).trans hs)
        (fun k hk j hj => same k j ((mem_filter.mp hk).2.trans (mem_filter.mp hj).2.symm))
    _ = _ := by
      rw [sum_const,smul_eq_mul,show levels.card = 2*D+1 by rw [Int.card_Icc]; omega]

private theorem radial (m : ℕ) : (∑ n ∈ cube m, 1 / (radius n:ℝ)^2) ≤ 26*(m:ℝ) := by
  induction m with
  | zero => simp [cube,radius]
  | succ m ih =>
    have h := Brocot.shell_bound m (fun n => 1 / (radius n:ℝ)^2)
      (1/((m:ℝ)+1)^2) (by positivity) (fun n hn => by simp [hn])
    rw [show 26*((m:ℝ)+1)^2*(1/((m:ℝ)+1)^2) = 26 by field_simp] at h
    push_cast
    linarith

/-- Along one primitive direction distinct rows give distinct positive
multipliers. Their number costs a second reciprocal radius. -/
private theorem one_direction {P r D : ℕ} (p n : Lattice) (T : Finset Lattice)
    (t : Lattice → ℕ) (cols : Lattice → Finset Lattice)
    (dir : ∀ q ∈ T, p-q = scale (t q) n)
    (pos : ∀ q ∈ T, 0 < t q ∧ 0 < radius n)
    (far : ∀ q ∈ T, t q * radius n ≤ 4*P)
    (many : ∀ q ∈ T, (cols q).card * radius n ≤ (2*D+1)*(81*r^2)) :
    (∑ q ∈ T, ((cols q).card:ℝ)) ≤
      4*(P:ℝ)*((2*(D:ℝ)+1)*(81*(r:ℝ)^2)) * (1/(radius n:ℝ)^2) := by
  obtain h | ⟨q,hq⟩ := T.eq_empty_or_nonempty
  · rw [h,sum_empty]
    positivity
  have hn := (pos q hq).2
  have count : T.card * radius n ≤ 4*P := by
    apply (Nat.le_div_iff_mul_le hn).mp
    have eq : #(Icc 1 (4*P/radius n)) = 4*P/radius n := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    conv_rhs => rw [← eq]
    apply card_le_card_of_injOn t
    · exact fun a ha => mem_Icc.mpr ⟨(pos a ha).1,(Nat.le_div_iff_mul_le hn).mpr (far a ha)⟩
    · intro a ha b hb ab
      exact sub_right_inj.mp (show p-a = p-b by rw [dir a ha,dir b hb,ab])
  have out : (∑ q ∈ T, (cols q).card) * radius n ^ 2 ≤ 4*P*((2*D+1)*(81*r^2)) := by
    rw [sq,← mul_assoc,sum_mul]
    apply (Nat.mul_le_mul_right _ (sum_le_sum many)).trans
    rw [sum_const,smul_eq_mul,mul_right_comm]
    exact Nat.mul_le_mul_right _ count
  rw [← mul_div_assoc,mul_one]
  exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast out)

/-- Sum of common-column counts away from the diagonal of one row.
Each pair of common columns must have alternating heat-rate mark at
most D in absolute value. No degrees or disjointness are assumed. -/
theorem common_bound {P r D : ℕ} (hr : 0 < r) (hPr : P ≤ r)
    {p : Lattice} (hp : p ∈ cube (2*P)) (rows : Finset Lattice)
    (hrows : rows ⊆ cube (2*P)) (cols : Lattice → Finset Lattice)
    (hcols : ∀ p' ∈ rows, cols p' ⊆ cube (2*r))
    (hmark : ∀ p' ∈ rows, p' ≠ p → ∀ k ∈ cols p', ∀ k' ∈ cols p',
      |-2 * dot (p-p') (k-k')| ≤ (D:ℤ)) :
    (∑ p' ∈ rows.erase p, ((cols p').card : ℝ)) ≤
      33696 * (2*(D:ℝ)+1) * (r:ℝ)^2 * (P:ℝ)^2 := by
  have decomp (q) (hq : q ∈ rows.erase p) := normal (p-q)
    (sub_ne_zero.mpr (mem_erase.mp hq).1.symm)
  choose! t n ht hd he using decomp
  have far (q) (hq : q ∈ rows.erase p) : t q * radius (n q) ≤ 4*P := by
    rw [← scale_radius,← hd q hq]
    have a := (mem_cube _ _).mp hp
    have b := (mem_cube _ _).mp (hrows (mem_erase.mp hq).2)
    have sub {x y : ℤ} (hx : x.natAbs ≤ 2*P) (hy : y.natAbs ≤ 2*P) :
        (x-y).natAbs ≤ 4*P := by omega
    simp only [radius,Prod.fst_sub,Prod.snd_sub,max_le_iff] at a b ⊢
    exact ⟨sub a.1 b.1,sub a.2.1 b.2.1,sub a.2.2 b.2.2⟩
  have cover (q) (hq : q ∈ rows.erase p) : n q ∈ cube (4*P) :=
    (mem_cube _ _).mpr ((Nat.le_mul_of_pos_left _ (ht q hq)).trans (far q hq))
  let C := 4*(P:ℝ)*((2*(D:ℝ)+1)*(81*(r:ℝ)^2))
  rw [← sum_fiberwise_of_maps_to cover]
  calc
    _ ≤ ∑ m ∈ cube (4*P), C * (1/(radius m:ℝ)^2) := by
      apply sum_le_sum
      intro m hm
      apply one_direction p m _ t cols
      · intro q hq
        obtain ⟨h,e⟩ := mem_filter.mp hq
        exact e ▸ hd q h
      · intro q hq
        obtain ⟨h,e⟩ := mem_filter.mp hq
        obtain ⟨v,hv⟩ := he q h
        exact ⟨ht q h,e ▸ normal_pos hv⟩
      · intro q hq
        obtain ⟨h,e⟩ := mem_filter.mp hq
        exact e ▸ far q h
      · intro q hq
        obtain ⟨h,e⟩ := mem_filter.mp hq
        obtain ⟨ne,mem⟩ := mem_erase.mp h
        obtain ⟨v,hv⟩ := he q h
        subst m
        exact parallel_count hr (ht q h) (hd q h) hv
          (((mem_cube _ _).mp hm).trans (Nat.mul_le_mul_left _ hPr)) _ (hcols q mem)
          (hmark q mem ne)
    _ = C * (∑ m ∈ cube (4*P), 1/(radius m:ℝ)^2) := (mul_sum ..).symm
    _ ≤ C * (26*((4*P:ℕ):ℝ)) := mul_le_mul_of_nonneg_left (radial _) (by unfold C; positivity)
    _ = _ := by unfold C; push_cast; ring

end APulso.SquarePlane
