module

public import NonLocalLib.Application.H7SideAtoms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# No arbitrary cancellation in the memory mixture
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {x ζ z w : ℂ} {C D K r t τ d s α : ℝ}
variable {j : ℝ}
variable {μ : Measure ℝ} {f : ℝ → ℂ}

namespace Cone

theorem integrate (hf : Integrable f μ) (h : ∀ᵐ s ∂μ, Cone d j (f s)) :
    Cone d j (∫ s, f s ∂μ) := by
  have hfr : Integrable (fun s => (f s).re) μ := hf.re
  have hfi : Integrable (fun s => (f s).im) μ := hf.im
  have ri : ∫ s, (f s).im ∂μ = (∫ s, f s ∂μ).im := integral_im hf
  have rr : ∫ s, (f s).re ∂μ = (∫ s, f s ∂μ).re := integral_re hf
  constructor
  · rw [← ri,← integral_const_mul]
    exact integral_nonneg_of_ae (h.mono fun s p => p.side)
  · rw [← rr,← ri,← integral_const_mul,← integral_const_mul,
      ← integral_add hfr ((hfi.const_mul _).const_mul _)]
    exact integral_nonneg_of_ae (h.mono fun s p => p.lower)

theorem no_cancellation (hf : Integrable f μ) (h : ∀ᵐ s ∂μ, Cone d j (f s))
    (hj : |j| = 1) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    (∫ s, ‖f s‖ ∂μ) ≤ 4*‖∫ s, f s ∂μ‖ := by
  let z := ∫ s, f s ∂μ
  have hfr : Integrable (fun s => (f s).re) μ := hf.re
  have hfi : Integrable (fun s => (f s).im) μ := hf.im
  have ri : ∫ s, (f s).im ∂μ = z.im := integral_im hf
  have rr : ∫ s, (f s).re ∂μ = z.re := integral_re hf
  have m : (∫ s, ‖f s‖ ∂μ) ≤ ∫ s, (f s).re+(2*d+1)*(j*(f s).im) ∂μ :=
    integral_mono_ae hf.norm (hfr.add ((hfi.const_mul j).const_mul (2*d+1)))
      (h.mono fun s p => p.bound hd hj)
  rw [integral_add hfr ((hfi.const_mul _).const_mul _),integral_const_mul,
    integral_const_mul,ri,rr,(integrate hf h).nonneg hj] at m
  change _ ≤ 4*‖z‖
  linarith [Complex.abs_im_le_norm z,(le_abs_self z.re).trans (Complex.abs_re_le_norm z),
    mul_le_mul_of_nonneg_right hd' (abs_nonneg z.im)]

end Cone

end NonLocalLib.Application.H7.OneSided
