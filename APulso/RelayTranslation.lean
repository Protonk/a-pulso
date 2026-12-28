import APulso.RelayFamily
import APulso.FrameCovariance
import APulso.Heat

namespace APulso.Crosswind.Relay
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.H5Translation Toromi.Lifetime Toromi.GlobalControl
open APulso.Interference APulso.Interference.Cosine Complex
noncomputable section

def phase (h : ℝ) := Complex.exp (I * (h : ℂ))

private theorem shift_state (h : ℝ) (u : State) :
    ∃ v : State, v.val = translateCoeffs 0 h u.val := by
  refine ⟨⟨translateCoeffs 0 h u.val,?_,?_⟩,rfl⟩
  · refine ⟨by simp [translateCoeffs,u.property.1.1],?_,?_⟩
    · intro k
      have neg : character 0 h (-k) = star (character 0 h k) := by
        change Complex.exp _ = (starRingEnd ℂ) (Complex.exp _)
        rw [←Complex.exp_conj]
        simp [coordinate,vector]
      rw [translateCoeffs,translateCoeffs,neg,u.property.1.2.1]
      ext i
      simp [conjVec]
    · intro k
      simp [translateCoeffs,inner_smul_right,u.property.1.2.2]
  · simpa only [regular,Sobolev.profile,translateCoeffs,norm_smul,character_norm,one_mul] using u.property.2

theorem coast_translate {u v : State} (h : ℝ) (init : v.val = translateCoeffs 0 h u.val)
    {t : ℝ} (live : t ∈ (flowPrefix u).attained) :
    (PeriodicIVP.flow.value v t).val = translateCoeffs 0 h (PeriodicIVP.flow.value u t).val := by
  choose w hw using fun r => shift_state h (PeriodicIVP.flow.value u r)
  have start : w 0 = v := by apply Subtype.ext; rw [hw,PeriodicIVP.flow.initial,init]
  have path : ForcedOn w (fun _ _ => 0) (fun _ => 0) t := by
    refine ⟨?_,continuousOn_const,fun _ _ => le_rfl,?_,fun _ _ _ => by simp [negativeRow]⟩
    · apply ((translateH 0 h).continuous.comp_continuousOn
        (PeriodicIVP.flow.continuous3 u t live.1 live.2)).congr
      intro r _
      apply lp.ext
      funext k
      change length k ^ 3 • (w r).val k =
        character 0 h k • (length k ^ 3 • (PeriodicIVP.flow.value u r).val k)
      rw [hw,translateCoeffs,smul_comm]
    · intro r hr k
      have d := OpeningWeight.coefficient_right PeriodicIVP.flow u k hr.1
        (fun n hn => hr.2.trans (live.2 n hn))
      simp only [hw,add_zero,vectorField,product_covariant,one_smul,
        PeriodicStability.laplacian,translateCoeffs]
      rw [smul_comm,← smul_add]
      simp only [vectorField,one_smul,PeriodicStability.laplacian] at d
      exact d.const_smul (character 0 h k)
  rw [← start,(path.identify live.1).2.1,hw]

theorem marked_translate {u v : State} (h : ℝ) (init : v.val = translateCoeffs 0 h u.val)
    {t : ℝ} (live : t ∈ (flowPrefix u).attained) : marked v t = marked u t := by
  have norm : star (phase h) * phase h = 1 := by
    change (starRingEnd ℂ) (Complex.exp _) * Complex.exp _ = _
    rw [← Complex.exp_conj,← Complex.exp_add]
    simp
  unfold marked
  rw [coast_translate h init live]
  have q : character 0 h (V 0) = phase h := by simp [character,coordinate,vector,V,phase]
  have p : character 0 h target = phase h := by simp [character,coordinate,vector,target,phase]
  have wind : character 0 h (H 1) = 1 := by simp [character,coordinate,vector,H]
  simp only [translateCoeffs,q,p,wind,one_smul,PiLp.smul_apply,smul_eq_mul,star_mul]
  apply congrArg Complex.re
  generalize (PeriodicIVP.flow.value u t).val = x
  linear_combination (star (x (V 0) 2) * (-I * x (H 1) 0 * x target 2)) * norm


theorem launch_translate (α b : ℂ) (h : ℝ) :
    (launch (phase h * α) (phase h ^ 2 * b)).val = translateCoeffs 0 h (launch α b).val := by
  have z (x y : ℂ) : Z (x*y) = x • Z y := by
    ext j; fin_cases j <;> simp [Z,Matrix.cons_val_two]
  have sq (x : ℂ) : Complex.exp x ^ 2 = Complex.exp (x*2) := by
    rw [pow_two,←Complex.exp_add]; congr 1; ring
  funext k
  by_cases hk : k ∈ support
  · simp only [support,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [at_key,seed,nextRow,V,H,Launch.raw,Profile.launch,profile,Wave.rows,
        translateCoeffs,character,coordinate,vector,phase,smul_smul,← Complex.exp_conj,map_ofNat,sq,mul_assoc] <;>
      first | exact z _ _ | rw [←z]; congr 1; ring
  · rw [outside _ _ k hk,translateCoeffs,outside _ _ k hk,smul_zero]

theorem translated (α b : ℂ) (h : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    marked (launch (phase h * α) (phase h ^ 2 * b)) t = marked (launch α b) t :=
  marked_translate h (launch_translate α b h) ((family b).live α ht)

end
end APulso.Crosswind.Relay
