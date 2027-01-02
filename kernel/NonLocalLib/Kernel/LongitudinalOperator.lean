module

public import NonLocalLib.Kernel.LongitudinalLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Strong H¹ to H⁻¹ convergence of one projected bond entry

Both the argument and the value are expressed in isometric L² Fourier
coordinates. The input is allowed to vary strongly with the horizon.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Longitudinal

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Module Real FourierTransform NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel.RadialDerivative NonLocalLib.Kernel.L2Multiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℝ → ℝ} {e g : E}

def budget (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  (finrank ℝ E : ℝ) * (2*π)^2

theorem symbol_bound (hk : Profile E k) (he : ‖e‖ = 1) (hg : ‖g‖ = 1) :
    Bound (budget E) (fun ξ => (symbol k e g ξ : ℂ)) := by
  refine ⟨by unfold budget; positivity,?_,fun ξ => ?_⟩
  · have hm : Measurable (symbol k e g) :=
      (joint hk.measurable e g).stronglyMeasurable.integral_prod_left'.measurable
    exact Complex.continuous_ofReal.measurable.comp hm
  rw [Complex.norm_real,symbol]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ z : E, k ‖z‖ * ‖z‖ ^ 2 * (2*π)^2 :=
      integral_mono (summand_integrable hk he hg ξ).norm (hk.finite.mul_const _)
        (fun z => summand_bound hk he hg z ξ)
    _ = budget E := by rw [integral_mul_const,hk.normalized,budget]

theorem principal_bound (hk : Profile E k) (he : ‖e‖ = 1) (hg : ‖g‖ = 1) :
    Bound (budget E) (fun ξ => (principal e g ξ : ℂ)) := by
  refine ⟨by unfold budget; positivity,by unfold principal freq weight; fun_prop,fun ξ => ?_⟩
  rw [Complex.norm_real,← main_integral hk]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ z : E, k ‖z‖ * ‖z‖ ^ 2 * (2*π)^2 :=
      integral_mono (hk.integrable_four ..).norm (hk.finite.mul_const _)
        (fun z => main_bound hk he hg ξ z)
    _ = budget E := by rw [integral_mul_const,hk.normalized,budget]

def entry (k : ℝ → ℝ) (e g : E) : Data E →L[ℂ] Data E :=
  op volume (budget E) (fun ξ => (symbol k e g ξ : ℂ))

def localEntry (e g : E) : Data E →L[ℂ] Data E :=
  op volume (budget E) (fun ξ => (principal e g ξ : ℂ))

theorem entry_limit {K : ℝ → ℝ → ℝ} (h : Shrinking E K)
    (he : ‖e‖ = 1) (hg : ‖g‖ = 1) {v : ℝ → Data E} {u : Data E}
    (hv : Tendsto v (𝓝[>] 0) (𝓝 u)) :
    Tendsto (fun δ => entry (K δ) e g (v δ)) (𝓝[>] 0) (𝓝 (localEntry e g u)) := by
  obtain ⟨_,hk,_⟩ := h.exists
  exact moving (h.mono fun _ hp => symbol_bound hp.1 he hg) (principal_bound hk he hg)
    (fun ξ => Complex.continuous_ofReal.continuousAt.tendsto.comp
      (symbol_limit h he hg ξ)) hv

end NonLocalLib.Kernel.Longitudinal
