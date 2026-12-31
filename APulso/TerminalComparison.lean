import APulso.TerminalPartner
import APulso.TerminalFirst

/-! A criterion for joining using comparisons made out of the given
motion. One fixed sum suffices to witness a failure of interchange.
Neither a missed horizon nor a regular trace at a miss is asserted. -/

namespace APulso.TerminalComparison
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Set Filter TerminalLaplacian
open TerminalRows TerminalJoin TerminalDigit TerminalDates TerminalList TerminalHead
open scoped Topology InnerProductSpace TerminalPartner
noncomputable section

def path (u : ℝ → State) (t : ℝ) := lap (u t)

/-- The two dates are attained and the second multiplier costs at most one. -/
def Allowed (s T : ℝ) (t p c : ℕ → ℝ) : Prop :=
  ∀ n, t n ∈ Ioo s T ∧ p n ∈ Ioo s T ∧ t n ≠ p n ∧ |c n| ≤ 1

def Interchange (u : ℝ → State) (s T : ℝ) : Prop :=
  ∀ t p c, Allowed s T t p c →
    (∀ n, Vanishes (path u) T (letters (path u) t p c n)) →
    Vanishes (path u) T (value (letters (path u) t p c))

variable {u g : ℝ → State} {s T : ℝ} {t p c : ℕ → ℝ}

theorem joined (h : Run u g s T) (join : Joins u g s T) : Interchange u s T := by
  obtain ⟨v,agree,arc⟩ := join
  intro t p c ok zero
  have eq := TerminalPartner.candidate h (h.trace_eq agree arc)
    (fun n => (ok n).2.2.2) zero
  let y := value (letters (path u) t p c)
  have cont := (lowerOperator 1).continuous.comp_continuousOn arc.regular
  have incl : 𝓝[<] T ≤ 𝓝[Icc s T] T := nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT h.lt)
  have ht : Tendsto (path u) (𝓝[<] T) (𝓝 (lap (v T))) := by
    refine ((cont T (right_mem_Icc.mpr h.lt.le)).tendsto.mono_left incl).congr' ?_
    filter_upwards [Ico_mem_nhdsLT h.lt] with r hr using congrArg lap (agree hr)
  have lim := ht.inner (𝕜 := ℝ) (tendsto_const_nhds (x := y))
  change inner ℝ (lap (v T)) y = 0 at eq
  rw [eq] at lim
  exact lim

/-- At a failed join the same single value gives both signs at
arbitrarily late dates. Every finite head has limiting response zero. -/
structure Witness (u : ℝ → State) (s T : ℝ) (t p c : ℕ → ℝ) : Prop where
  allowed : Allowed s T t p c
  increasing : StrictMono t
  towards : Tendsto t atTop (𝓝[<] T)
  zero : ∀ n, Vanishes (path u) T (letters (path u) t p c n)
  stable : ∀ n (y : Hilbert),
    ‖y - head (letters (path u) t p c) (n+1)‖ ≤ (2/3 : ℝ) * TerminalHead.weight (n+1) →
      (n:ℝ) < (-1 : ℝ)^n * inner ℝ (path u (t n)) y

theorem witness (h : Run u g s T) (miss : ¬ Joins u g s T) :
    ∃ t p c, Witness u s T t p c := by
  obtain ⟨a,b,K,d⟩ := TerminalPartner.list h miss
  obtain ⟨t,p,c,order,zero⟩ := TerminalList.cancel d (TerminalPartner.settles h)
  obtain ⟨inc,lim⟩ := dates d order
  refine ⟨t,p,c,?_,inc,lim,zero,TerminalList.stable d order⟩
  intro n
  have hb : b n ∈ Ioo s T := ⟨(d.start n).1.trans (d.next n).1,(d.next n).2⟩
  rcases order n with ⟨⟨e,f⟩|⟨e,f⟩,hc⟩
  · rw [e,f]; exact ⟨d.start n,hb,(d.next n).1.ne,hc⟩
  · rw [e,f]; exact ⟨hb,d.start n,(d.next n).1.ne',hc⟩

namespace Witness

theorem heads (w : Witness u s T t p c) (n : ℕ) :
    Vanishes (path u) T (head (letters (path u) t p c) n) :=
  TerminalHead.finite w.zero n

theorem alternates (w : Witness u s T t p c) (n : ℕ) :
    (n:ℝ) < (-1 : ℝ)^n * inner ℝ (path u (t n)) (value (letters (path u) t p c)) :=
  w.stable n _ (tail (fun i => mix_le _ _ (w.allowed i).2.2.2) _)

theorem at_candidate (w : Witness u s T t p c) (h : Run u g s T) {b : State}
    (eq : trace u T = b.val) :
    inner ℝ (lap b) (value (letters (path u) t p c)) = 0 :=
  TerminalPartner.candidate h eq (fun n => (w.allowed n).2.2.2) w.zero

theorem unbounded (w : Witness u s T t p c) (B : ℝ) :
    ∃ᶠ r in 𝓝[<] T, B < |inner ℝ (path u r) (value (letters (path u) t p c))| := by
  apply w.towards.frequently
  apply Eventually.frequently
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop B)] with n hn
  have large := (show B < (n:ℝ) from hn).trans (w.alternates n)
  apply large.trans_le
  apply (le_abs_self _).trans
  simp [abs_mul]

theorem rough (w : Witness u s T t p c) (h : Run u g s T) :
    ¬ regular 2 ⇑(value (letters (path u) t p c) : Hilbert) := by
  intro reg
  obtain ⟨B,bound⟩ := (TerminalPartner.tendsto_lap_pairing_h2 h
    (y := value (letters (path u) t p c)) reg).abs.isBoundedUnder_le
  obtain ⟨_,hi,lo⟩ := ((w.unbounded B).and_eventually bound).exists
  exact hi.not_ge lo

end Witness

theorem criterion (h : Run u g s T) : Joins u g s T ↔ Interchange u s T := by
  refine ⟨joined h,fun pass => ?_⟩
  by_contra miss
  obtain ⟨t,p,c,w⟩ := witness h miss
  have limit := (pass _ _ _ w.allowed w.zero).abs
  obtain ⟨_,hi,lo⟩ := ((w.unbounded 1).and_eventually
    (limit.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1)))).exists
  exact hi.not_ge (le_of_lt lo)

theorem first {a : State} {H : ℝ} (hH : 0 ≤ H)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H))
    (miss : forcedEndpoint g 0 H a = none) :
    ∃ T ∈ Ioc 0 H, forcedEndpoint g 0 T a = none ∧
      ∃ u : ℝ → State, u 0 = a ∧ Run u g 0 T ∧ ∃ t p c, Witness u 0 T t p c := by
  obtain ⟨T,hT,out,u,init,h,no⟩ := TerminalFirst.first hH cg miss
  exact ⟨T,hT,out,u,init,h,witness h no⟩

end
end APulso.TerminalComparison
