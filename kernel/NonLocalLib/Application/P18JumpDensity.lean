module
public import NonLocalLib.Application.P18EvolutionBound
public import NonLocalLib.Kernel.ZeroDensities
public import NonLocalLib.Kernel.CarrierNull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · The absolute jump measure has zero planar density almost everywhere
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {D J U : Set (Body 2)} {u w : Body 2 → ℝ} {q e x : Body 2}
variable {M K a β : ℝ} {W f : ℝ → ℝ}

variable {p : Body 2} {r t : ℝ} {φ : Body 2 → ℝ}

def jumpCharge (s : Variation D J u) :=
  ((surface 1 (Body 2)).restrict J).withDensity (fun x => ENNReal.ofReal ‖s.amplitude x‖)

theorem jump_density_zero (s : Variation D J u) :
    ∀ᵐ x ∂volume, zeroDensity x (jumpCharge s).real := by
  have hd : finrank ℝ (Body 2) = 1 + 1 := by simp [Body]
  have he := (NonLocalLib.Application.P19.BoundedDeformation.axes 2).norm_eq_one 0
  have h0 := zero_volume_of_countable_sections he s.cover.borel
    (s.cover.covered.countable_lines hd he)
  have : IsFiniteMeasure (jumpCharge s) := isFiniteMeasure_withDensity
    ((hasFiniteIntegral_iff_norm _).mp s.finite.2).ne
  apply zeroDensity.singular
  exact ⟨Jᶜ,s.cover.borel.compl,withDensity_absolutelyContinuous _ _
    (by rw [Measure.restrict_apply s.cover.borel.compl,compl_inter_self,measure_empty]),
    by rwa [compl_compl]⟩

theorem jump_integral (s : Variation D J u) (x : Body 2) (r : ℝ) :
    (∫ z in J, (closedBall x r).indicator (fun y => ‖s.amplitude y‖) z ∂surface 1 (Body 2)) =
      (jumpCharge s).real (closedBall x r) := by
  rw [Measure.real,jumpCharge,withDensity_apply _ measurableSet_closedBall,
    integral_indicator measurableSet_closedBall]
  exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
    s.finite.norm.aestronglyMeasurable.restrict

#print axioms jump_density_zero
#print axioms jump_integral

end NonLocalLib.Application.P18.ScalarSections
