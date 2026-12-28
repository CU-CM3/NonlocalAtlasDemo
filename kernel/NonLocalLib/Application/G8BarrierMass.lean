module

public import NonLocalLib.Application.G8BarrierConcentration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The deterministic lower mass constant for a half-bandwidth ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Barrier
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Voids Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {ρ : E → ℝ≥0∞}
    {D : Set E} {x : E} {b r : ℝ}

def mass (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (b : ℝ) :=
  b * volume.real (ball (0:E) 1) / (4*2^finrank ℝ E)

theorem mass_pos (hb : 0 < b) : 0 < mass E b := by
  have h : 0 < volume.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num : (0:ℝ)<1)).ne'
      measure_ball_lt_top.ne
  unfold mass
  positivity

theorem mass_lower [Nontrivial E] (hm : μ = volume.withDensity ρ) (hb : 0 < b)
    (hl : ∀ᵐ y ∂volume.restrict D, ENNReal.ofReal b ≤ ρ y)
    (hr : 0 < r) (hd : ball x (r/2) ⊆ D) :
    4 * mass E b * r^finrank ℝ E ≤ μ.real (ball x (r/2)) := by
  have h : ENNReal.ofReal b * volume (ball x (r/2)) ≤ μ (ball x (r/2)) := by
    rw [hm,withDensity_apply ρ measurableSet_ball,← setLIntegral_const]
    exact lintegral_mono_ae (ae_mono (Measure.restrict_mono hd le_rfl) hl)
  have ha := ENNReal.toReal_mono (measure_ne_top _ _) h
  rw [← Measure.real_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal hb.le,
    volume.addHaar_ball x (by positivity),ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (by positivity),← Measure.real_def] at ha
  apply le_trans _ ha
  rw [mass,div_pow]
  exact le_of_eq (by field_simp)

end NonLocalLib.Application.G8.Barrier
