module
public import NonLocalLib.Kernel.ScaleMeasures
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Special bounded variation in local primitive form
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {μ ν : Measure ℝ} {w f g : ℝ → ℝ} {a b t : ℝ}

variable {U S : Set ℝ} {r : ℝ}

/-- A local primitive of an L¹ density and an absolutely summable atomic
part. Components of the open set can have different integration constants.
The density is extended by zero off the open set. -/
structure SpecialLine (U S : Set ℝ) (w f g : ℝ → ℝ) : Prop where
  domain : IsOpen U
  integrable : IntegrableOn w U
  countable : S.Countable
  inside : S ⊆ U
  volume : Integrable f MeasureTheory.volume
  supported : ∀ x ∉ U, f x = 0
  surface : Integrable g (Measure.count.restrict S)
  primitive : ∀ x ∈ U, ∃ c : ℝ, ∀ᶠ t in 𝓝 x ⊓ ae (MeasureTheory.volume : Measure ℝ),
    w t = cumulative MeasureTheory.volume f t + cumulative (Measure.count.restrict S) g t + c

def lineVariation (S : Set ℝ) (f g : ℝ → ℝ) :=
  (∫ t, ‖f t‖) + ∫ t in S, ‖g t‖ ∂Measure.count

def stretchSet (r : ℝ) (U : Set ℝ) := (fun t => r*t) ⁻¹' U

def stretchDensity (r : ℝ) (f : ℝ → ℝ) := fun t => r^2 * f (r*t)

theorem scale_int (hr : 0 < r) (hU : MeasurableSet U) (hw : IntegrableOn w U) :
    IntegrableOn (rescale r w) (stretchSet r U) := by
  have h : Integrable (U.indicator w) volume := by
    exact hw.integrable_indicator hU
  have hh : Integrable ((U.indicator w) ∘ fun t => r*t) volume :=
    ((scale_measure hr).integrable_comp_of_integrable (h.smul_measure ENNReal.ofReal_ne_top))
  refine (hh.const_mul r).integrableOn.congr_fun ?_ ?_
  · intro x hx
    simp [rescale,show r*x ∈ U from hx]
  exact hU.preimage (measurable_const.mul measurable_id)

#print axioms scale_int

end NonLocalLib.Kernel.Slicing
