module

public import NonLocalLib.Application.H7FifthLaplace
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The positive spectral density and its integration rule
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open Real Filter Topology Set MeasureTheory
open scoped NNReal ENNReal
variable {α τ t s r p : ℝ} {x y z : ℂ} {μ : Measure ℝ}

def normalization (α τ : ℝ) := (τ^α * betaNorm α)⁻¹

def density (α τ s : ℝ) := normalization α τ * s^(α-2)

/-- The spectral measure need not be finite near zero. -/
def spectrum (α τ : ℝ) : Measure ℝ :=
  positiveLine.withDensity (fun s => ENNReal.ofReal (density α τ s))

theorem normalization_pos (ha : 0 < α) (ha' : α < 1) (ht : 0 < τ) :
    0 < normalization α τ :=
  inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos ht _) (betaNorm_pos ha ha'))

theorem density_pos (ha : 0 < α) (ha' : α < 1) (ht : 0 < τ) (hs : 0 < s) :
    0 < density α τ s :=
  mul_pos (normalization_pos ha ha' ht) (Real.rpow_pos_of_pos hs _)

theorem density_meas (α τ : ℝ) : Measurable (density α τ) :=
  measurable_const.mul (measurable_id.pow_const _)

theorem spectrum_support (α τ : ℝ) : ∀ᵐ s ∂spectrum α τ, 0 < s :=
  (ae_withDensity_iff (density_meas α τ).ennreal_ofReal).mpr
    (positive_ae.mono fun _ hs _ => hs)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ → F}

theorem spectrum_integrable (ha : 0 < α) (ha' : α < 1) (ht : 0 < τ)
    (hg : Integrable g positiveLine) (he : ∀ s : ℝ, 0 < s → density α τ s • f s = g s) :
    Integrable f (spectrum α τ) := by
  rw [spectrum,integrable_withDensity_iff_integrable_smul'
    (density_meas α τ).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply hg.congr
  filter_upwards [positive_ae] with s hs
  rw [ENNReal.toReal_ofReal (density_pos ha ha' ht hs).le,he _ hs]

theorem spectrum_integral (ha : 0 < α) (ha' : α < 1) (ht : 0 < τ)
    (he : ∀ s : ℝ, 0 < s → density α τ s • f s = g s) :
    (∫ s, f s ∂spectrum α τ) = ∫ s, g s ∂positiveLine := by
  rw [spectrum,integral_withDensity_eq_integral_toReal_smul
    (density_meas α τ).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [positive_ae] with s hs
  rw [ENNReal.toReal_ofReal (density_pos ha ha' ht hs).le,he _ hs]

#print axioms spectrum_integral

end NonLocalLib.Application.H7.Fifth
