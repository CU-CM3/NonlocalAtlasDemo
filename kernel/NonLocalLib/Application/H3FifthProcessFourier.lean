module

public import NonLocalLib.Application.H3FifthProcessDensity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Characteristic law of the independent spatial time change
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Real
namespace Kinetic
variable {g : ℝ → ℝ} {κ a y : ℝ} {z : ℂ}

open Function
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {A : Ω → ℝ → E} {k : E →+ ℝ} {μ : Measure E}
    {p : ℝ → E → ℝ}
open NonLocalLib.Kernel.InverseClock NonLocalLib.Kernel.RandomTime Orbit
variable {U : W → ℝ → ℝ}
variable {V : Type*} {χ : V → (E →+ ℝ)} {ψ : V → ℂ}

theorem Stable.amplitude_mixture (h : Stable g β κ) (ht : 0 < t) (z : ℂ) :
    amplitude g β z t = ∫ x in Ioi (0:ℝ),
      Complex.exp (-(clock t β x : ℂ)*z)*(g x:ℂ) := by
  refine (h.substitution ht (fun y => Complex.exp (-z*y))).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_comm,neg_mul,neg_mul,mul_comm z]

def processFourier (P : Measure Ω) (Q : Measure W) (A : Ω → ℝ → E)
    (U : W → ℝ → ℝ) (χ : V → (E →+ ℝ)) (t : ℝ) (v : V) :=
  ∫ a, wave (χ v) (process A U t a) ∂P.prod Q

omit [SecondCountableTopology E] in
-- claim: H3-t4-3@1
/-- Journal pp. 633–634. Obtain the full complex characteristic
representation (4.9) of A(E(t)) by conditioning on the inverse time.
Its distribution is determined from first passage and one-time
subordinator scaling. No symmetry of the spatial process is used. -/
theorem Increments.characteristic (h : Increments P A) (c : ClockLaw Q U g β)
    (hg : Stable g β κ) (ht : 0 < t) (hc : ∀ v, Continuous (χ v))
    (hs : ∀ v, ∀ y > 0, fourierTime P A (χ v) y = Complex.exp (-ψ v*y)) :
    Mixture g β t ψ (processFourier P Q A U χ t) := by
  intro v
  have hk := hc v
  have hm : Continuous (wave (χ v)) := by unfold wave; fun_prop
  rw [processFourier,h.condition c hg ht hm.measurable (fun x => (wave_norm _ x).le),
    ← hg.amplitude_mixture ht]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have he := hs v y hy
  rw [fourierTime,max_eq_left (show 0 ≤ y from le_of_lt hy)] at he
  rw [he]

namespace Increments
#print axioms characteristic
end Increments

end Kinetic

end NonLocalLib.Application.H3Fifth
