module

public import NonLocalLib.Application.H5PathMarkLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · The age transition after observing a mark

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1710 and 1720–1721.
DOI 10.1214/13-AOP905.
For one crossing mark the future reward is calculated at the
absolute restart time. The conditional mean is exactly (3.3),
including the equality and zero-age cases.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {c t s r a v : ℝ} {x : X}
    {z : X × ℝ} {u w : ℝ≥0}

variable {P Q : Measure (Path X)} {A : Action (Phase X)} {L : Family X}
    {I : Finset ℝ≥0} {D : ℝ≥0 → Set (X × ℝ)}

variable {f : Payoff X} {C : ℝ}

variable {F : Flow X} {T : Path X → ℝ} {B : Set (Path X)}
    {p : Path X} {d : ℝ}

open Classical
variable {Z : Indicator X} {g : Probe X} {K : JumpLaw X} {du : Measure ℝ≥0}

def jumpPay (L : Family X) (t : ℝ) (f : Payoff X) : Probe X :=
  fun y => if y.1.2 + y.2.2 < t then
    start L true (y.1.2+y.2.2) t f (y.1.1 + y.2.1)
  else f y.1.1 (t-y.1.2)

def advance (K : JumpLaw X) (L : Family X) (s t : ℝ) (f : Payoff X) (y : X) (r : ℝ) :=
  age (fun y a => K (y,a)) (start L true) s t f y r

theorem Canonical.jumpPay_meas (h : Canonical A L) (hm : Measurable L)
    (hf : Measurable (Function.uncurry f)) (t : ℝ) : Measurable (jumpPay L t f) := by
  have hy : Measurable (fun y : (X × ℝ) × (X × ℝ) => y.1.2 + y.2.2) :=
    measurable_fst.snd.add measurable_snd.snd
  apply Measurable.ite (measurableSet_lt hy measurable_const)
  · exact (h.measurable_start hm hf true).comp
      (((measurable_fst.fst.add measurable_snd.fst).prodMk hy).prodMk measurable_const)
  exact hf.comp (measurable_fst.fst.prodMk (measurable_const.sub measurable_fst.snd))

omit [ProperSpace X] [BorelSpace X] in
theorem Canonical.jumpPay_bound (h : Canonical A L)
    (hb : ∀ z, |Function.uncurry f z| ≤ C) (t : ℝ) (y : (X × ℝ) × (X × ℝ)) :
    |jumpPay L t f y| ≤ C := by
  rw [jumpPay]
  split
  · exact h.bound hb _ _ _ _
  exact hb (y.1.1,t-y.1.2)

omit [ProperSpace X] [BorelSpace X] in
theorem Canonical.fresh_age (h : Canonical A L) (s : ℝ) (x : X) (f : Payoff X) :
    start L true s s f x = f x 0 := by
  have := (h.laws (x,s)).prob
  have he : (fun p => lags true s f p) =ᵐ[L (x,s)] (fun _ => f x 0) := by
    filter_upwards [h.regular (x,s),(h.laws (x,s)).initial] with p hp hz
    have ht : s ≤ (p 0).2 := (congrArg Prod.snd hz).ge
    simp only [lags,pair,hp.tip_zero _ ht,hz,Function.uncurry_apply_pair,ite_true,sub_self]
  change (∫ p, lags true s f p ∂L (x,s)) = _
  rw [integral_congr_ae he]
  simp

omit [ProperSpace X] [BorelSpace X] in
theorem Canonical.zero_mark (h : Canonical A L) (hst : s ≤ t) (f : Payoff X) (x : X) :
    jumpPay L t f ((x,s),0) = start L true s t f x := by
  simp only [jumpPay,Prod.snd_zero,Prod.fst_zero,add_zero]
  rcases hst.eq_or_lt with he|he
  · rw [he,ite_eq_right (lt_irrefl _),sub_self,h.fresh_age]
  rw [ite_eq_left he]

omit [ProperSpace X] [BorelSpace X] in
theorem Canonical.mark_agrees (h : Canonical A L) (hst : s ≤ t)
    (hz : z.2 ≤ s) (K : JumpLaw X) (f : Payoff X) :
    inferMark K s (jumpPay L t f) z = advance K L s t f z.1 (s-z.2) := by
  rcases hz.eq_or_lt with he|he
  · rw [inferMark,ite_eq_right he.not_lt,advance,age,lagging,ite_eq_left (sub_eq_zero.mpr he.symm)]
    have hz' : z = (z.1,s) := Prod.ext rfl he
    rw [endpoint,sub_sub_cancel]
    exact (congrArg (fun z => jumpPay L t f (z,0)) hz').trans (h.zero_mark hst _ _)
  rw [inferMark,ite_eq_left he,mean,weight,sumAt,advance,age,lagging,
    ite_eq_right (sub_pos.mpr he).ne',sub_sub_cancel]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro q
  change jumpPay L t f (z,q) = reward (endpoint (start L true) t) f z.1
    (s-z.2+(t-s)) q
  rw [jumpPay,reward,endpoint]
  have hu : s-z.2+(t-s) = t-z.2 := by linarith
  simp only [hu,show t-(t-z.2-q.2) = z.2+q.2 by linarith]
  exact if_congr (by constructor <;> intro <;> linarith : z.2+q.2 < t ↔ q.2 < t-z.2) rfl rfl

#print axioms Canonical.mark_agrees

end NonLocalLib.Application.H5Path
