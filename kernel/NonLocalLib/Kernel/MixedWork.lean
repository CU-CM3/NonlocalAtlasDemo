module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Ring

/-!
# A weighted bilinear integral from diagonal integrability

The weight may have either sign. The readings need only be linear
almost everywhere, allowing representatives of function classes.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace NonLocalLib.Kernel.MixedWork

variable {E X : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace X]

/-- Hypotheses for one term in a quadratic integral energy. -/
structure Readings (μ : Measure X) (a : X → ℝ) (D : E → X → ℝ) : Prop where
  add : ∀ u v, ∀ᵐ x ∂μ, D (u + v) x = D u x + D v x
  scale : ∀ (t : ℝ) u, ∀ᵐ x ∂μ, D (t • u) x = t * D u x
  square : ∀ u, Integrable (fun x => a x * D u x ^ 2) μ

variable {μ : Measure X} {a : X → ℝ} {D : E → X → ℝ}

/-- The integrals of the cross terms are honest finite integrals. -/
theorem Readings.integrable (h : Readings μ a D) (u v : E) :
    Integrable (fun x => a x * (D u x * D v x)) μ := by
  refine ((((h.square (u + v)).sub (h.square u)).sub (h.square v)).div_const 2).congr ?_
  filter_upwards [h.add u v] with x hx
  simp only [Pi.sub_apply, hx]
  ring

def work (μ : Measure X) (a : X → ℝ) (D : E → X → ℝ) (u v : E) :=
  ∫ x, a x * (D u x * D v x) ∂μ

omit [AddCommGroup E] [Module ℝ E] in
theorem swap (μ : Measure X) (a : X → ℝ) (D : E → X → ℝ) (u v : E) :
    work μ a D u v = work μ a D v u := by
  simp only [work, mul_comm (D u _) (D v _)]

theorem Readings.add_left (h : Readings μ a D) (u v z : E) :
    work μ a D (u + v) z = work μ a D u z + work μ a D v z := by
  unfold work
  rw [← integral_add (h.integrable u z) (h.integrable v z)]
  apply integral_congr_ae
  filter_upwards [h.add u v] with x hx
  rw [hx, add_mul, mul_add]

theorem Readings.scale_left (h : Readings μ a D) (t : ℝ) (u v : E) :
    work μ a D (t • u) v = t * work μ a D u v := by
  unfold work
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h.scale t u] with x hx
  rw [hx]
  ring

/-- Bilinear form with prescribed weighted integral. -/
def Readings.form (h : Readings μ a D) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (work μ a D) h.add_left h.scale_left
    (fun u v z => by rw [swap, h.add_left, swap μ a D v, swap μ a D z])
    (fun t u v => by rw [swap, h.scale_left, swap μ a D v]; rfl)

theorem Readings.apply_form (h : Readings μ a D) (u v : E) :
    h.form u v = ∫ x, a x * (D u x * D v x) ∂μ := rfl

theorem Readings.diagonal (h : Readings μ a D) (u : E) :
    h.form u u = ∫ x, a x * D u x ^ 2 ∂μ := by
  simp only [h.apply_form, sq]

end NonLocalLib.Kernel.MixedWork
