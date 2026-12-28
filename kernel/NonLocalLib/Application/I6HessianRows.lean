module

public import NonLocalLib.Application.I6MatrixEntries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · A family of coordinate estimates

Pointwise and integral identities for the Hessian rows and a gradient component. Quantitative bounds use the full sum of squares.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open Metric NonLocalLib.Kernel BoxFlux
open H7Continue Reference
open scoped NNReal ContDiff

variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
local notation "dx" => NonLocalLib.Kernel.BoxFlux.deriv

def rowD (f : Plane d → ℝ) (i : Fin d) (x : Plane d) : Plane d :=
  WithLp.toLp 2 fun j => dx i (dx j f) x

theorem plane_sq (v : Plane d) : ∑ i, (v i)^2 = ‖v‖^2 := by
  simpa only [comp_frame,Real.norm_eq_abs,sq_abs] using (frame d).sum_sq_norm_inner_right v

theorem slope_mass (T : Board d h C N ι σ) (f : Field d) (j : Fin d) :
    mass T (dx j f.u) ≤ ‖readField T f.cgrad‖ := by
  have h₁ : dx j f.u = slope f (frame d j) := funext (first_dir f _)
  rw [h₁]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mass_sq,norm_sq_int]
  apply integral_mono_ae (onBase T ((slope_cont f (frame d j)).pow 2)) (l2_sq _)
  filter_upwards [read_ae T f.cgrad] with x hx
  change ⟪f.grad x,frame d j⟫^2 ≤ ‖readField T f.cgrad x‖^2
  rw [hx,← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  exact (abs_real_inner_le_norm _ _).trans (by rw [(frame d).norm_eq_one,mul_one])

namespace Axes.Test
variable {E : Axes d} {f : Plane d → ℝ} (p : E.Test f) (hx : E.region T)

include p hx in
theorem integrated_identity :
    (∫ x, ∑ i, ‖rowD f i x‖^2 ∂baseVol T) = mass T (traceD f)^2 := by
  simp_rw [← plane_sq]
  rw [p.identity hx]
  have hi (i j : Fin d) : Continuous (fun x => (rowD f i x j)^2) := (p.second i j).pow 2
  rw [integral_finsetSum _ (fun i _ => onBase T (continuous_finsetSum _ fun j _ => hi i j))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_finsetSum _ (fun j _ => onBase T (hi i j))]
    exact Finset.sum_congr rfl fun j _ => (mass_sq T _).symm

#print axioms integrated_identity

end Axes.Test

end NonLocalLib.Application.I6.Graded.Fifth
