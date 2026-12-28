module

public import NonLocalLib.Application.H3FifthModulus

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Passing from the modulus identity to the real homogeneous exponent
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
namespace Orbit
variable {z : ℂ} {g d : ℝ → ℝ} {a b h L R p : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → ℝ} {T : V ≃L[ℝ] V} {B q : ℝ}
open Kinetic
variable [ProperSpace V] [Nontrivial V] {ψ φ : V → ℂ} {κ : ℝ}

theorem ModulusLaw.form (hm : ModulusLaw φ) (hc : Continuous φ)
    (h₀ : φ 0 = 1) (hs : ∀ v ≠ 0, ‖φ v‖ < 1) : OperatorForm φ := by
  have hp := hm.positive hc h₀ hs
  refine ⟨fun v => -Real.log ‖φ v‖,⟨(hc.norm.log (fun x => (hp x).ne')).neg,?_,?_⟩,?_⟩
  · intro v hv
    exact neg_pos.mpr (Real.log_neg (hp v) (hs v hv))
  · intro r hr
    obtain ⟨T,he⟩ := hm r hr
    refine ⟨T,fun v => ?_⟩
    rw [he,Real.log_rpow (hp v),mul_neg]
  intro v
  rw [neg_neg,Real.exp_log (hp v)]

#print axioms ModulusLaw.form

end Orbit

end NonLocalLib.Application.H3Fifth
