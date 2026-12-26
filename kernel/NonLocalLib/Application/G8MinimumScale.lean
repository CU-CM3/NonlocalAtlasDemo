module

public import NonLocalLib.Application.G8MinimumClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Realization of the gradient weighted by ρ √γ
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}

open NonLocalLib.Application.P10.Periodic

structure Scale (μ : Measure E) (Ω : Set E) where
  w : E → ℝ
  meas : AEStronglyMeasurable w (μ.restrict Ω)
  lower : ℝ
  pos : 0 < lower
  bound : ∀ᵐ x ∂μ.restrict Ω, lower ≤ w x

local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
local notation "𝓕" => Lp E 2 m

namespace Scale
variable (W : Scale μ Ω)

def γ (x : E) := (W.w x)^2

def back : Fibre m E (E →L[ℝ] ℝ) W.lower⁻¹ where
  map x := (W.w x)⁻¹ • (InnerProductSpace.toDual ℝ E).toLinearEquiv.toLinearMap
  pos := (inv_pos.mpr W.pos).le
  bound := by
    filter_upwards [W.bound] with x hx
    intro v
    change ‖(W.w x)⁻¹ • (InnerProductSpace.toDual ℝ E) v‖ ≤ _
    rw [norm_smul,LinearIsometryEquiv.norm_map,Real.norm_of_nonneg (inv_pos.mpr
      (W.pos.trans_le hx)).le]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using one_div_le_one_div_of_le W.pos hx) (norm_nonneg _)
  meas u hu := W.meas.aemeasurable.inv.aestronglyMeasurable.smul
    ((InnerProductSpace.toDual ℝ E).continuous.comp_stronglyMeasurable hu).aestronglyMeasurable

def gradient : 𝓕 →L[ℝ] 𝓓 := W.back.applyLp

theorem coe (g : 𝓕) : ⇑(W.gradient g) =ᵐ[m]
    (fun x => (W.w x)⁻¹ • (InnerProductSpace.toDual ℝ E) (g x)) := W.back.coe g

theorem formula (g : 𝓕) : ∀ᵐ x ∂m,
    W.γ x * ‖W.gradient g x‖^2 = ‖g x‖ ^ 2 := by
  filter_upwards [W.coe g,W.bound] with x hx hb
  have hv := W.pos.trans_le hb
  rw [hx,norm_smul,LinearIsometryEquiv.norm_map,Real.norm_of_nonneg (inv_pos.mpr hv).le]
  unfold γ
  field_simp

theorem graph_energy (g : 𝓕) :
    energy μ Ω W.γ (W.gradient g) = ‖g‖^2 := by
  rw [sq_norm]
  exact integral_congr_ae (W.formula g)

theorem grad_norm (g : 𝓕) :
    (∫ x in Ω, ‖W.gradient g x‖^2 ∂μ) ≤ (W.lower⁻¹)^2 * ‖g‖^2 := by
  rw [← sq_norm,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (W.gradient.le_of_opNorm_le (W.back.boundLp 2) g) _

end Scale

end NonLocalLib.Application.G8.Balls.Variational
