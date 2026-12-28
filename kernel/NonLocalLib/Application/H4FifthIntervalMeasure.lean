module

public import NonLocalLib.Application.H4FifthIntervalInput
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Lebesgue measure on the closed interval and integration against tests
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real Modes NonLocalLib.Application.H4.Fifth.Unique
namespace Interval
variable {a b : ℝ} {ν : Measure (Icc a b)}

/-- The restriction to the interior, viewed on the compact closure. -/
def domain (hab : a < b) : Measure (Icc a b) :=
  (volume.restrict (Ioo a b)).map (projIcc a b hab.le)

theorem domain_ae (hab : a < b) :
    ∀ᵐ z : Icc a b ∂domain hab, z.val ∈ Ioo a b := by
  rw [domain,ae_map_iff continuous_projIcc.measurable.aemeasurable
    (measurableSet_Ioo.preimage measurable_subtypeVal)]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  rw [projIcc_of_mem _ (Ioo_subset_Icc_self hz)]
  exact hz

theorem domain_integral (hab : a < b) {g : Icc a b → ℝ} (hg : Continuous g) :
    (∫ z, g z ∂domain hab) = ∫ r in a..b, g (projIcc a b hab.le r) := by
  rw [domain,integral_map continuous_projIcc.measurable.aemeasurable hg.aestronglyMeasurable,
    intervalIntegral.integral_of_le hab.le,integral_Ioc_eq_integral_Ioo]

theorem domain_support (hab : a < b) : (domain hab).IsOpenPosMeasure := by
  constructor
  intro A ho hn
  have he : IsOpen ((projIcc a b hab.le) ⁻¹' A) :=
    ho.preimage continuous_projIcc
  obtain ⟨z,hz⟩ := hn
  have hm : z.val ∈ (projIcc a b hab.le) ⁻¹' A := by
    rw [mem_preimage,projIcc_of_mem _ z.property]
    exact hz
  have hc : z.val ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact z.property
  obtain ⟨x,hx,hy⟩ := (_root_.mem_closure_iff.mp hc) _ he hm
  rw [domain,Measure.map_apply continuous_projIcc.measurable ho.measurableSet,
    Measure.restrict_apply (he.measurableSet)]
  exact (he.inter isOpen_Ioo).measure_ne_zero volume ⟨x,hx,hy⟩

#print axioms domain_support

end Interval

end NonLocalLib.Application.H4.Fifth
