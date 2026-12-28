module

public import NonLocalLib.Application.H5PathCompleteEarly
public import NonLocalLib.Application.H5PathCompletionTest
public import NonLocalLib.Application.H5PathStartLagging
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · The lagging identity on completed pre-passage information

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1709–1710 and 1717–1721.
DOI 10.1214/13-AOP905.
Complete the conditional expectation against the measurable mark
predictor and use the pointwise transition formula on paths with
the prescribed initial state.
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


variable {J : X × ℝ → Flow X}

open Classical
variable {Z : Indicator X} {g : Probe X} {K : JumpLaw X} {du : Measure ℝ≥0}

@[instance_reducible]
def completeEarly (P : Measure (Path X)) (F : Flow X) (s : ℝ) :
    MeasurableSpace (NullMeasurableSpace (Path X) P) :=
  early (completedFlow P F) (epoch s)

theorem JumpStarts.completed (h : JumpStarts L J du K) (hc : Canonical A L)
    (hz : z.2 ≤ s) (hst : s ≤ t) (hf : Measurable (Function.uncurry f))
    (hb : ∀ y, |Function.uncurry f y| ≤ C) :
    (L z).completion[lags true t f ∘ rawMap (L z) | completeEarly (L z) (J z) s]
      =ᵐ[(L z).completion] (fun q => Function.uncurry (advance K L s t f)
        (pair true s (rawMap (L z) q))) := by
  have := (hc.laws z).prob
  have hs := (h.usual z).epoch_stops (h.adapted z) (hc.regular z) s
  have hm : early (J z) (epoch s) ≤ (Subtype.instMeasurableSpace : Info X) :=
    fun B hB => ((h.usual z).before_stop hs B hB).1
  have he : Measurable[early (J z) (epoch s)] (estimate K L s t f) :=
    (h.marks.meas_infer _ (hc.jumpPay_meas h.meas hf _)).comp
      ((h.adapted z).before_meas (epoch s))
  have hi : Measurable (lags true t f) := hf.comp (pair_at true t)
  have h₀ := complete_condition hm hi he (fun _ => hb _)
    (fun _ => h.marks.infer_bound (hc.jumpPay_bound hb t) _ _)
    (fun _ => h.integral hc hz hst hf hb)
  have hfield : completeEarly (L z) (J z) s =
      completedInfo (L z) (early (J z) (epoch s)) := early_complete _ _ _
  rw [hfield]
  refine h₀.trans ?_
  change estimate K L s t f =ᵐ[L z]
    fun p => Function.uncurry (advance K L s t f) (pair true s p)
  filter_upwards [hc.regular z,(hc.laws z).initial] with p hp h₁
  have hv := hp.last_le ((congrArg Prod.snd h₁).le.trans hz)
  exact hc.mark_agrees hst hv _ _

#print axioms JumpStarts.completed

end NonLocalLib.Application.H5Path
