module

public import NonLocalLib.Application.H5PathStartAge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · The conditional expectation in Theorem 3.2

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1709–1710 and 1717–1721.
DOI 10.1214/13-AOP905.
The final predictor is measurable before the stopping time by
using left samples only. Both calculations concern arbitrary bounded
measurable functions of the two actual coordinates.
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
variable {J : X × ℝ → Flow X}
variable {Z : Indicator X} {g : Probe X} {K : JumpLaw X} {du : Measure ℝ≥0}

def estimate (K : JumpLaw X) (L : Family X) (s t : ℝ) (f : Payoff X) (p : Path X) :=
  inferMark K s (jumpPay L t f) (tip true s p)

structure JumpStarts (L : Family X) (J : X × ℝ → Flow X) (du : Measure ℝ≥0) (K : JumpLaw X) :
    Prop extends Startwise L J where
  marks : Marks K
  jumps : ∀ z, RawJumps (J z) (L z) du K

theorem JumpStarts.integral (h : JumpStarts L J du K) (hc : Canonical A L)
    (hz : z.2 ≤ s) (hst : s ≤ t) (hf : Measurable (Function.uncurry f))
    (hb : ∀ z, |Function.uncurry f z| ≤ C)
    (hB : MeasurableSet[early (J z) (epoch s)] B) :
    (∫ p in B, lags true t f p ∂L z) =
      ∫ p in B, estimate K L s t f p ∂L z := by
  have := (hc.laws z).prob
  have hr : ∀ᵐ p ∂L z, Regular p ∧ (p 0).2 ≤ s :=
    (hc.regular _).and ((hc.laws _).initial.mono fun _ h => (congrArg Prod.snd h).le.trans hz)
  exact (h.first_age hc hst hf hb hB).trans
    ((h.jumps z).law h.marks (h.quasi z) (h.usual z) (h.adapted z) hr
      (hc.jumpPay_meas h.meas hf t) (hc.jumpPay_bound hb t) hB)

theorem JumpStarts.condition (h : JumpStarts L J du K) (hc : Canonical A L)
    (hz : z.2 ≤ s) (hst : s ≤ t) (hf : Measurable (Function.uncurry f))
    (hb : ∀ z, |Function.uncurry f z| ≤ C) :
    (L z)[lags true t f | early (J z) (epoch s)] =ᵐ[L z]
      fun p => Function.uncurry (advance K L s t f) (pair true s p) := by
  have := (hc.laws z).prob
  have hs := (h.usual z).epoch_stops (h.adapted z) (hc.regular z) s
  have hm : early (J z) (epoch s) ≤ (Subtype.instMeasurableSpace : Info X) :=
    fun B hB => ((h.usual z).before_stop hs B hB).1
  have he : Measurable[early (J z) (epoch s)] (estimate K L s t f) :=
    (h.marks.meas_infer _ (hc.jumpPay_meas h.meas hf _)).comp
      ((h.adapted z).before_meas (epoch s))
  have hi : Integrable (lags true t f) (L z) :=
    lags_integrable (T:=fun _ => t) hf hb measurable_const true
  have h₀ := conditional_eq hm hi he
    (fun _ => h.marks.infer_bound (hc.jumpPay_bound hb t) _ _)
    (fun _ => h.integral hc hz hst hf hb)
  refine h₀.trans ?_
  filter_upwards [hc.regular z,(hc.laws z).initial] with p hp h₁
  have hv := hp.last_le ((congrArg Prod.snd h₁).le.trans hz)
  exact hc.mark_agrees hst hv _ _

theorem JumpStarts.restart (h : JumpStarts L J du K) (hc : Canonical A L)
    (hst : s ≤ t) (hf : Measurable (Function.uncurry f))
    (hb : ∀ z, |Function.uncurry f z| ≤ C) (ha : a ≤ s) (x : X) :
    start L true a s (advance K L s t f) x = start L true a t f x := by
  have he := h.integral hc (z:=(x,a)) ha hst hf hb MeasurableSet.univ
  rw [Measure.restrict_univ] at he
  refine Eq.trans ?_ he.symm
  apply integral_congr_ae
  filter_upwards [hc.regular (x,a),(hc.laws (x,a)).initial] with p hp h₁
  have hv := hp.last_le ((congrArg Prod.snd h₁).le.trans ha)
  exact (hc.mark_agrees hst hv _ _).symm

#print axioms JumpStarts.condition

end NonLocalLib.Application.H5Path
