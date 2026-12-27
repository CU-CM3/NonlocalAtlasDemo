module

public import NonLocalLib.Application.F1EndpointTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A scale difference costs only one minus the fractional order
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {X Y : E}
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
open Module
namespace Region
variable {D : Region E}

def kernel (s p : ℝ) (f : E → ℝ) (u : E × E) :=
  raw (weight (finrank ℝ E) s p) p f u.1 u.2

def energy (D : Region E) (s p : ℝ) (f : E → ℝ) := ∫ u, kernel s p f u ∂D.pairs

structure FiniteEnergy (D : Region E) (s p : ℝ) (f : E → ℝ) : Prop where
  measurable : Measurable f
  finite : Integrable (kernel s p f) D.pairs

def layer (s p t : ℝ) (f : E → ℝ) (u : E × E) :=
  cut (weight (finrank ℝ E) s p) p t f u.1 u.2

omit [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ E] in
theorem kernel_nn (s p : ℝ) (f : E → ℝ) (u : E × E) : 0 ≤ kernel s p f u := by
  unfold kernel raw
  positivity

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem energy_nn (D : Region E) (s p : ℝ) (f : E → ℝ) : 0 ≤ D.energy s p f :=
  integral_nonneg (kernel_nn s p f)

theorem FiniteEnergy.layer (h : D.FiniteEnergy s p f) (ht : 0 ≤ t) :
    Integrable (Region.layer s p t f) D.pairs := by
  refine h.finite.mono_nonneg ?_ (.of_forall fun _ => cut_nn) (.of_forall fun _ => cut_le ht)
  have hf := h.measurable
  unfold Region.layer cut
  exact Measurable.aestronglyMeasurable (by fun_prop)

theorem FiniteEnergy.decrease (h : D.FiniteEnergy s p f) (g : Orders (finrank ℝ E) s p)
    (ht : 0 ≤ t) :
    (∫ u, Region.layer s p (t/2^weight (finrank ℝ E) s p) f u ∂D.pairs) ≤
      (2:ℝ)^(p*(1-s))*(∫ u, Region.layer s p t f u ∂D.pairs) := by
  rw [← total_factor p s (finrank ℝ E)]
  exact D.contraction (h.layer ht) (h.layer (by positivity)) (fun _ => cut_nn)
    (by unfold factor;positivity) (fun u => bisect g.one _ _ f u.1 u.2)

theorem FiniteEnergy.budget (h : D.FiniteEnergy s p f) (g : Orders (finrank ℝ E) s p)
    (ht : 0 ≤ t) :
    (∫ u, Region.layer s p (t/2^weight (finrank ℝ E) s p) f u -
      Region.layer s p t f u ∂D.pairs) ≤ 8*(1-s)*D.energy s p f := by
  have q := h.layer ht
  have e := integral_mono q h.finite (fun _ => cut_le ht)
  have j := integral_nonneg (μ := D.pairs) (f := Region.layer s p t f)
    (fun _ => cut_nn)
  rw [integral_sub (h.layer (by positivity)) q]
  unfold energy
  linarith [h.decrease g ht,mul_le_mul_of_nonneg_right g.dilation j,
    mul_le_mul_of_nonneg_left e (show 0 ≤ 8*(1-s) by linarith [g.high])]
end Region

end NonLocalLib.Application.F1.Endpoint
