module

public import NonLocalLib.Application.H5PathTailLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Removing the absolute observation time

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1710–1711.
DOI 10.1214/13-AOP905.
Apply the equality of translated path laws at every required restart,
including the random endpoint of the current waiting interval.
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

theorem Canonical.residual (h : Canonical A L) (hA : Additive A)
    (hf : Measurable (Function.uncurry f)) (s t : ℝ) (x : X) (r : ℝ) :
    H5RoundTwo.residual (start L false) s t f x r =
      leading (fresh L false) (t-s) f x r := by
  rw [H5RoundTwo.residual,leading,h.reduce hA hf,show t-(s+r) = t-s-r by linarith]

theorem Canonical.lag (h : Canonical A L) (hA : Additive A)
    (hf : Measurable (Function.uncurry f)) (K : X → Measure (X × ℝ))
    (s t : ℝ) (x : X) (v : ℝ) :
    age (fun y _ => K y) (start L true) s t f x v =
      lagging K (fresh L true) (t-s) f x v := by
  have he (u : ℝ) (y : X) :
      endpoint (start L true) t u f y = fresh L true u f y := by
    rw [endpoint,h.reduce hA hf,sub_sub_cancel]
  simp only [age,lagging,reward,he]

theorem Canonical.age_formula (h : Canonical A L) (hA : Additive A)
    (hm : Measurable L) (hf : Measurable (Function.uncurry f))
    (hb : ∀ z, |Function.uncurry f z| ≤ C) (K : X → Measure (X × ℝ))
    (hst : s ≤ t) (hv : 0 < v) (hk : K x (tail v) ≠ ∞) :
    age (fun y _ => K y) (start L true) s t f x v =
      f x (v+(t-s)) * (atAge (K x) v).real (tail (v+(t-s))) +
      ∫ q in tail v \ tail (v+(t-s)),
        fresh L true (v+(t-s)-q.2) f (x+q.1) ∂atAge (K x) v := by
  rw [h.lag hA hf]
  apply conditioned_formula hv (sub_nonneg.mpr hst)
  exact reward_integrable (K:=K) (h.measurable_fresh hm hf true)
    (fun u _ y => h.bound hb true 0 u y) hk _

end NonLocalLib.Application.H5Path
