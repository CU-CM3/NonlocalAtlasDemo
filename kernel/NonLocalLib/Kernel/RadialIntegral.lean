module

public import NonLocalLib.Kernel.RadialTranslation
public import NonLocalLib.Kernel.L2Rows
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Physical integral on all H¹ inputs

The product of the odd coefficient and a translation difference is
Bochner integrable with values in L². The resulting operator agrees
with the chart multiplier by the uniqueness of continuous extension.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform Filter Function Real
open scoped SchwartzMap RealInnerProductSpace

namespace NonLocalLib.Kernel.RadialDerivative

open Isotropic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℝ → ℝ} {e : E}

def row (k : ℝ → ℝ) (e : E) (u : Data E) (z : E) := oddWeight k e z • step z u

theorem row_le (hk : Profile E k) (he : ‖e‖ = 1) (u : Data E) (z : E) :
    ‖row k e u z‖ ≤ k ‖z‖ * ‖z‖ ^ 2 * (2 * π * ‖u‖) := by
  have hp := hk.nonneg _ (norm_nonneg z)
  have hq : ‖oddWeight k e z‖ ≤ k ‖z‖ * ‖z‖ := by
    rw [oddWeight, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (by simpa [he] using abs_real_inner_le_norm e z) hp
  rw [row, norm_smul]
  refine (mul_le_mul hq (step_norm z u) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem row_integrable (hk : Profile E k) (he : ‖e‖ = 1) (u : Data E) :
    Integrable (row k e u) volume := by
  have hm := hk.measurable
  have hq : Measurable (oddWeight k e) := by unfold oddWeight; fun_prop
  apply (hk.finite.mul_const (2 * π * ‖u‖)).mono'
    (hq.aestronglyMeasurable.smul (continuous_step u).aestronglyMeasurable)
  exact Eventually.of_forall (row_le hk he u)

/-- Integral of the signed translation difference as a linear map. -/
def rowLinear (hk : Profile E k) (he : ‖e‖ = 1) : Data E →ₗ[ℂ] Data E where
  toFun u := ∫ z, row k e u z
  map_add' u v := by
    rw [← integral_add (row_integrable hk he u) (row_integrable hk he v)]
    simp only [row, map_add, smul_add]
  map_smul' c u := by
    rw [RingHom.id_apply, ← integral_smul]
    apply integral_congr_ae
    filter_upwards with z
    rw [row, row, map_smul, smul_comm]

theorem rowLinear_bound (hk : Profile E k) (he : ‖e‖ = 1) (u : Data E) :
    ‖rowLinear hk he u‖ ≤ (Module.finrank ℝ E * (2 * π)) * ‖u‖ := by
  change ‖∫ z, row k e u z‖ ≤ _
  calc
    _ ≤ ∫ z : E, k ‖z‖ * ‖z‖ ^ 2 * (2 * π * ‖u‖) :=
      norm_integral_le_of_norm_le (hk.finite.mul_const _)
        (Eventually.of_forall (row_le hk he u))
    _ = _ := by rw [integral_mul_const, hk.normalized]; ring

def rowMap (hk : Profile E k) (he : ‖e‖ = 1) : Data E →L[ℂ] Data E :=
  (rowLinear hk he).mkContinuous _ (rowLinear_bound hk he)

theorem edge_measurable (hk : Profile E k) (e : E) {f : E → ℂ} (hf : Measurable f) :
    StronglyMeasurable (uncurry (edge k e f)) := by
  have hm := hk.measurable
  apply Measurable.stronglyMeasurable
  unfold uncurry edge oddWeight Increment.diff
  fun_prop

theorem row_repr (k : ℝ → ℝ) (e : E) (u : Data E) {f : E → ℂ}
    (h : ∀ z, ⇑(step z u) =ᵐ[volume] Increment.diff f z) (z : E) :
    ⇑(row k e u z) =ᵐ[volume] edge k e f z := by
  filter_upwards [Lp.coeFn_smul (oddWeight k e z) (step z u), h z] with x hx hd
  unfold row edge
  rw [hx, Pi.smul_apply, hd, smul_eq_mul]

theorem rowMap_eq (hk : Profile E k) (he : ‖e‖ = 1) :
    rowMap hk he = fourierInvCLM ℂ (Data E) ∘L component k e := by
  refine chart_ext 1 fun φ => Lp.ext ?_
  have h : ⇑(rowMap hk he (testData 1 φ)) =ᵐ[volume] derivative k e φ :=
    L2Multiplier.rows_ae (row_integrable hk he _) (edge_measurable hk _ φ.continuous.measurable)
      (row_repr k e _ (fun z => step_test z φ))
  exact h.trans (component_test hk he φ).symm

/-- The physical row formula holds almost everywhere for the entire H¹ class. -/
theorem integral_component_ae (hk : Profile E k) (he : ‖e‖ = 1) (u : Data E) :
    ⇑(𝓕⁻ (component k e u) : Data E) =ᵐ[volume] derivative k e (physical u) := by
  have h : ⇑(rowMap hk he u) =ᵐ[volume] derivative k e (physical u) :=
    L2Multiplier.rows_ae (row_integrable hk he u)
      (edge_measurable hk e (Lp.stronglyMeasurable (physical u)).measurable)
      (row_repr k e u (fun z => step_ae z u))
  rw [rowMap_eq] at h
  exact h

end NonLocalLib.Kernel.RadialDerivative
