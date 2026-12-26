import APulso.Arc

/-! Vertical velocities supported on the horizontal frequency plane. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open scoped InnerProductSpace

structure Vertical (u : Coeffs) : Prop where
  plane : ∀ k : Sobolev.Lattice, k.2.2 ≠ 0 → u k = 0
  first : ∀ k, u k 0 = 0
  second : ∀ k, u k 1 = 0

namespace Vertical
variable {u v : Coeffs}

theorem zero : Vertical 0 := ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem add (hu : Vertical u) (hv : Vertical v) : Vertical (u + v) := by
  constructor
  · intro k hk; simp [hu.plane k hk, hv.plane k hk]
  · intro k; simp [hu.first, hv.first]
  · intro k; simp [hu.second, hv.second]

theorem sub (hu : Vertical u) (hv : Vertical v) : Vertical (u - v) := by
  constructor
  · intro k hk; simp [hu.plane k hk, hv.plane k hk]
  · intro k; simp [hu.first, hv.first]
  · intro k; simp [hu.second, hv.second]

theorem neg (hu : Vertical u) : Vertical (-u) := by
  simpa only [zero_sub] using zero.sub hu

theorem scale (hu : Vertical u) (r : Sobolev.Lattice → ℝ) :
    Vertical (fun k => r k • u k) := by
  constructor
  · intro k hk; simp [hu.plane k hk]
  · intro k; simp [hu.first]
  · intro k; simp [hu.second]

theorem smul (hu : Vertical u) (r : ℝ) : Vertical (r • u) :=
  hu.scale (fun _ => r)

theorem laplacian (hu : Vertical u) : Vertical (PeriodicStability.laplacian u) :=
  hu.scale (fun k => -(length k)^2)

/-- Every horizontal frequency is perpendicular to a vertical velocity,
even when the frequency and velocity come from different rows. -/
theorem transverse (hu : Vertical u) (k p : Sobolev.Lattice) (hk : k.2.2 = 0) :
    inner ℂ (freq k) (u p) = 0 := by
  simp [freq, PiLp.inner_apply, Fin.sum_univ_three, hu.first, hu.second, hk]

theorem project (hu : Vertical u) (k : Sobolev.Lattice) : projection k (u k) = u k := by
  by_cases hk : k.2.2 = 0
  · simp [projection, hu.transverse k k hk]
  · simp [projection, hu.plane k hk]

/-- A vertical field advects no field supported on the plane. -/
theorem advects_zero (hu : Vertical u)
    (plane : ∀ k : Sobolev.Lattice, k.2.2 ≠ 0 → v k = 0) (k p : Sobolev.Lattice) :
    advectTerm u v k p = 0 := by
  by_cases h : (k-p).2.2 = 0
  · simp [advectTerm, hu.transverse _ _ h]
  · simp [advectTerm, plane _ h]

theorem bilinear_zero (hu : Vertical u)
    (plane : ∀ k : Sobolev.Lattice, k.2.2 ≠ 0 → v k = 0) : bilinear u v = 0 := by
  funext k
  simp [bilinear, hu.advects_zero plane, projection]

private theorem sum_component {A : Coeffs} (sum : Summable A) (j : Fin 3)
    (hz : ∀ p, A p j = 0) : (∑' p, A p) j = 0 := by
  let read := PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => ℂ) j
  change read (∑' p, A p) = 0
  rw [read.map_tsum sum]
  change (∑' p, A p j) = 0
  simp only [hz, tsum_zero]

/-- A plane-supported field transports a vertical field within the
same class. The pressure projection fixes the entire convolution. -/
theorem advected (hv : Vertical v)
    (plane : ∀ k : Sobolev.Lattice, k.2.2 ≠ 0 → u k = 0) (conv : converges u v) :
    Vertical (bilinear u v) := by
  let A (k) := ∑' p, advectTerm u v k p
  have raw : Vertical A := by
    constructor
    · intro k hk
      have vanish (p : Sobolev.Lattice) : advectTerm u v k p = 0 := by
        by_cases hp : p.2.2 = 0
        · have h : (k-p).2.2 ≠ 0 := by simpa [hp] using hk
          simp [advectTerm, hv.plane _ h]
        · simp [advectTerm, plane _ hp]
      simp only [A, vanish, tsum_zero]
    · intro k
      exact sum_component (conv k) 0 (fun _ => by simp [advectTerm, hv.first])
    · intro k
      exact sum_component (conv k) 1 (fun _ => by simp [advectTerm, hv.second])
  have eq : bilinear u v = A := funext raw.project
  exact eq.symm ▸ raw

private theorem conv (x y : State) : converges x.val y.val :=
  convolution_converges (lower_order x.property.1.1 (by decide) x.property.2)
    (lower_order y.property.1.1 (by decide) y.property.2)

private theorem project_sub (k : Sobolev.Lattice) (x y : CVec) :
    projection k (x-y) = projection k x - projection k y := by
  simp only [projection, inner_sub_right, sub_div, sub_smul]
  abel

/-- Adding a vertical velocity to a plane-supported field leaves only
the transport of the increment by the original field. -/
theorem nonlinear_eq {u h : State} (vd : Vertical (u.val - h.val))
    (plane : ∀ k : Sobolev.Lattice, k.2.2 ≠ 0 → h.val k = 0) :
    bilinear u.val u.val - bilinear h.val h.val = bilinear h.val (u.val - h.val) := by
  have up (k : Sobolev.Lattice) (hk : k.2.2 ≠ 0) : u.val k = 0 := by
    simpa only [Pi.sub_apply, plane _ hk, sub_zero] using vd.plane k hk
  funext k
  rw [Pi.sub_apply, bilinear, bilinear, bilinear, ← project_sub,
    ← (conv u u k).tsum_sub (conv h h k)]
  apply congrArg (projection k)
  apply tsum_congr
  intro p
  have cancel := vd.advects_zero up k p
  simp only [advectTerm, Pi.sub_apply, inner_sub_right, mul_sub, sub_smul] at cancel
  simp only [advectTerm, Pi.sub_apply, smul_sub, sub_eq_zero.mp cancel]

theorem nonlinear {u h : State} (vd : Vertical (u.val - h.val))
    (plane : ∀ k : Sobolev.Lattice, k.2.2 ≠ 0 → h.val k = 0) :
    Vertical (bilinear u.val u.val - bilinear h.val h.val) := by
  rw [vd.nonlinear_eq plane]
  exact vd.advected plane (conv h (Toromi.Lifetime.stateDifference u h))

end Vertical
end APulso
