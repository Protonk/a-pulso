import APulso.RapidStrip

/-! Two motions in separate strips. In Fourier coordinates, multiplication
by a derivative of one profile annihilates the other. -/

namespace APulso.Slice
open Polynomial
noncomputable section

/-- Every polynomial in the transverse frequency can be inserted on
the left of this convolution. -/
def Apart (a b : ℤ → ℂ) : Prop :=
  ∀ (j : ℤ) (P : ℂ[X]), HasSum (fun p : ℤ => P.eval (p:ℂ) * a p * b (j-p)) 0

variable {a b : ℤ → ℂ}

theorem Apart.scale (h : Apart a b) (u v : ℂ) :
    Apart (fun p => u * a p) (fun p => v * b p) := by
  intro j P
  have s := (h j P).mul_left (u*v)
  rw [mul_zero] at s
  exact s.congr_fun (fun p => by ring)

/-- The Fourier derivative in the angle of period 2π. -/
def grad (a : ℤ → ℂ) (p : ℤ) : ℂ := Complex.I * p * a p

theorem Rapid.grad (ha : Rapid a) : Rapid (Slice.grad a) := by
  intro n
  apply Summable.of_norm_bounded (ha (n+1))
  intro p
  rw [Real.norm_of_nonneg (by positivity),Slice.grad,norm_mul,norm_mul,Complex.norm_I,
    one_mul,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,pow_succ]
  nlinarith only [show 0 ≤ ‖a p‖ * (1+|(p:ℝ)|)^n by positivity]

theorem Apart.grad (h : Apart a b) : Apart (Slice.grad a) (Slice.grad b) := by
  intro j P
  apply (h j (P * (C Complex.I * X) * (C Complex.I * (C (j:ℂ) - X)))).congr_fun
  intro p
  simp only [eval_mul,eval_C,eval_X,eval_sub,Slice.grad,Int.cast_sub]
  ring

theorem Apart.zero (h : Apart a b) : (∑' p : ℤ, a p * b (-p)) = 0 := by
  simpa using (h 0 1).tsum_eq

/-- A pressure-free current with separated data has exactly the heat
derivatives in *every* row at release. -/
theorem Current.heat_jet {z : ℤ → ℝ → ℂ} {c : ℝ}
    (hz : Current z a c) (sep : Apart a (fun p => z p 0)) (n : ℕ) (j : ℤ) :
    jet n (z j) 0 = (-((c:ℂ)+(j:ℂ)^2))^n * z j 0 := by
  have all (k : ℕ) (v : ℝ) (i : ℤ) :
      Current.layer z a c k v i 0 = (-((v:ℂ)+c+(i:ℂ)^2))^k * z i 0 := by
    induction k generalizing v i with
    | zero => simp [Current.layer]
    | succ k ih =>
      rw [Current.layer]
      dsimp only
      rw [ih,pow_succ' _ k]
      have s := sep i ((-(C (v:ℂ) + X^2 + C (c:ℂ) + (C (i:ℂ)-X)^2))^k)
      have e : (∑' p : ℤ, a p * Current.layer z a c k (v+(p:ℝ)^2) (i-p) 0) = 0 := by
        refine (s.congr_fun ?_).tsum_eq
        intro p
        simp only [ih,eval_pow,eval_neg,eval_add,eval_sub,eval_C,eval_X,Complex.ofReal_add,
          Complex.ofReal_pow,Complex.ofReal_intCast,Int.cast_sub]
        ring
      rw [e,add_zero,mul_assoc]
  rw [hz.jet_eq n j (show 0 ∈ Set.Ici (0:ℝ) from Set.self_mem_Ici),all]
  simp

end
end APulso.Slice
