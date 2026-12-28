module

public import NonLocalLib.Application.G8VoidsAllSizes
public import NonLocalLib.Application.G8VoidsMaps
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The local mass bound for a density extended by zero
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Voids
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {ρ : E → ℝ≥0∞} {B : ℝ}

open Module

theorem density_growth (he : μ = volume.withDensity ρ)
    (hp : 0 < B) (hb : ∀ᵐ x ∂volume, ρ x ≤ ENNReal.ofReal B) :
    ∃ K > 0, Growth μ (finrank ℝ E) K := by
  refine ⟨B * volume.real (ball (0:E) 1) + 1,
    add_pos_of_nonneg_of_pos (mul_nonneg hp.le measureReal_nonneg) one_pos,?_⟩
  intro x r hr
  have h : μ (ball x r) ≤ ENNReal.ofReal B * volume (ball x r) := by
    rw [he,withDensity_apply ρ measurableSet_ball,← setLIntegral_const]
    exact lintegral_mono_ae (ae_restrict_of_ae hb)
  have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    measure_ball_lt_top.ne) h
  rw [← Measure.real_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.le,
    volume.addHaar_ball x hr.le,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ← Measure.real_def] at hl
  apply hl.trans
  exact le_trans (le_of_eq (by ring :
    B * (r ^ finrank ℝ E * volume.real (ball (0:E) 1)) =
      B * volume.real (ball (0:E) 1) * r ^ finrank ℝ E))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

end NonLocalLib.Application.G8.Voids
