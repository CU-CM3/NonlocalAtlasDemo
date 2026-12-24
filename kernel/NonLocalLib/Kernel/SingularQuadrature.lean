module

public import NonLocalLib.Kernel.Quadrature
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-!
# Singular kernels and local reproduction errors

Subtract a reproduced function before estimating an integral and its
quadrature. A radial remainder of order γ compensates a singularity
of order α whenever α ≤ γ. The estimate uses the absolute kernel
envelope and the total variation of the weights. The real exponent
γ can also encode Hölder remainders.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SingularQuadrature
open Metric MeasureTheory Quadrature

variable {X κ : Type*} [MetricSpace X] {x : X}
  {δ α γ A L V W d : ℝ} {K u p : X → ℝ}

/-- Pointwise hypotheses on a single horizon. The diagonal value of
the real-valued kernel is unrestricted. -/
structure Remainder (x : X) (δ α γ A L : ℝ) (K u p : X → ℝ) : Prop where
  radius : 0 < δ
  order : 0 < γ
  dominates : α ≤ γ
  amplitude : 0 ≤ A
  coefficient : 0 ≤ L
  kernel : ∀ y ∈ ball x δ, y ≠ x → |K y| ≤ A / dist y x ^ α
  localError : ∀ y ∈ ball x δ, |u y - p y| ≤ L * dist y x ^ γ

variable (h : Remainder x δ α γ A L K u p)
include h

theorem Remainder.pointwise (y : X) (hy : y ∈ ball x δ) :
    |K y * u y - K y * p y| ≤ A * L * δ ^ (γ-α) := by
  rw [← mul_sub, abs_mul]
  by_cases hx : y = x
  · have he := h.localError y hy
    rw [hx, dist_self, Real.zero_rpow h.order.ne', mul_zero, abs_nonpos_iff] at he
    rw [hx, he, abs_zero, mul_zero]
    exact mul_nonneg (mul_nonneg h.amplitude h.coefficient) (Real.rpow_nonneg h.radius.le _)
  have hd := dist_pos.mpr hx
  calc
    _ ≤ A / dist y x ^ α * (L * dist y x ^ γ) :=
      mul_le_mul (h.kernel y hy hx) (h.localError y hy) (abs_nonneg _)
        (div_nonneg h.amplitude (Real.rpow_nonneg hd.le _))
    _ = A * L * dist y x ^ (γ-α) := by
      rw [Real.rpow_sub hd]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hd.le (mem_ball.mp hy).le (sub_nonneg.mpr h.dominates))
      (mul_nonneg h.amplitude h.coefficient)

variable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}

/-- Integrability of the reproduced part suffices once the target
is measurable, because the difference is uniformly bounded. -/
theorem Remainder.integrable (hm : μ (ball x δ) < ⊤)
    (hp : IntegrableOn (fun y => K y * p y) (ball x δ) μ)
    (hu : AEStronglyMeasurable (fun y => K y * u y) (μ.restrict (ball x δ))) :
    IntegrableOn (fun y => K y * u y) (ball x δ) μ := by
  let f : X → ℝ := fun y => K y * u y
  let g : X → ℝ := fun y => K y * p y
  have hi : Integrable (f-g) (μ.restrict (ball x δ)) := by
    refine (integrableOn_const (C := A * L * δ ^ (γ-α)) hm.ne).mono'
      (hu.sub hp.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    simpa only [f, g, Pi.sub_apply, Real.norm_eq_abs] using h.pointwise y hy
  have hg : Integrable g (μ.restrict (ball x δ)) := hp
  change Integrable f (μ.restrict (ball x δ))
  simpa only [sub_add_cancel] using hi.add hg

/-- Includes the volume factor in the continuous remainder before
combining it with the discrete bound. -/
theorem Remainder.integral (hm : μ (ball x δ) < ⊤)
    (hp : IntegrableOn (fun y => K y * p y) (ball x δ) μ)
    (hu : AEStronglyMeasurable (fun y => K y * u y) (μ.restrict (ball x δ)))
    (hV : μ.real (ball x δ) ≤ V * δ ^ d) :
    |(∫ y in ball x δ, K y * u y ∂μ) - ∫ y in ball x δ, K y * p y ∂μ| ≤
      V * (A * L) * δ ^ (γ-α+d) := by
  rw [← integral_sub (h.integrable hm hp hu) hp, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const hm
    (C := A * L * δ ^ (γ-α)) (fun y hy => ?_)).trans ?_
  · simpa only [Real.norm_eq_abs] using h.pointwise y hy
  · refine (mul_le_mul_of_nonneg_left hV
      (mul_nonneg (mul_nonneg h.amplitude h.coefficient) (Real.rpow_nonneg h.radius.le _))).trans_eq ?_
    rw [Real.rpow_add h.radius]
    ring

/-- The signed quadrature bound for any active set and any measure
with an upper volume-growth estimate on the chosen ball. -/
theorem Remainder.error (hm : μ (ball x δ) < ⊤)
    (hp : IntegrableOn (fun y => K y * p y) (ball x δ) μ)
    (hu : AEStronglyMeasurable (fun y => K y * u y) (μ.restrict (ball x δ)))
    (hV : μ.real (ball x δ) ≤ V * δ ^ d)
    (s : Finset κ) (w : κ → ℝ) (z : κ → X) (hz : ∀ j ∈ s, z j ∈ ball x δ)
    (he : eval s w (fun j => K (z j) * p (z j)) = ∫ y in ball x δ, K y * p y ∂μ)
    (hW : variation s w ≤ W * δ ^ d) :
    |(∫ y in ball x δ, K y * u y ∂μ) - eval s w (fun j => K (z j) * u (z j))| ≤
      (V+W) * (A * L) * δ ^ (γ-α+d) := by
  exact (horizon_error s w _ _ h.radius (mul_nonneg h.amplitude h.coefficient) he
    (h.integral hm hp hu hV) (fun j hj => h.pointwise _ (hz j hj)) hW).trans_eq
      (by rw [add_mul V W])

end NonLocalLib.Kernel.SingularQuadrature
