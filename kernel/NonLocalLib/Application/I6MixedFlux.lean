module

public import NonLocalLib.Application.I6BoxTests
public import NonLocalLib.Application.I6FaceFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Mixed second derivatives

A second-order minor with a Lipschitz multiplier is controlled by two lower-order products. The case of coincident normal and tangential indices cancels before integration.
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

def mass (T : Board d h C N ι σ) (f : Plane d → ℝ) :=
  Real.sqrt (∫ x, (f x)^2 ∂baseVol T)

theorem mass_nn (T : Board d h C N ι σ) (f : Plane d → ℝ) : 0 ≤ mass T f :=
  Real.sqrt_nonneg _

theorem mass_sq (T : Board d h C N ι σ) (f : Plane d → ℝ) :
    mass T f ^ 2 = ∫ x, (f x)^2 ∂baseVol T :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem mass_read (T : Board d h C N ι σ) {f : Plane d → ℝ} (hf : Continuous f) :
    ‖readField T hf‖ = mass T f := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mass_nn T f)).mp
  rw [mass_sq,← real_inner_self_eq_norm_sq,inner_read]
  simp only [Real.inner_apply,pow_two]
  rfl

theorem mixed_bound (T : Board d h C N ι σ) {f g : Plane d → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x, |f x*g x| ∂baseVol T) ≤ mass T f * mass T g := by
  have h := (le_abs_self _).trans (abs_real_inner_le_norm (readField T hf.abs) (readField T hg.abs))
  rw [inner_read,mass_read,mass_read] at h
  simpa only [mass,Real.inner_apply,sq_abs,abs_mul,mul_comm,baseVol] using h

namespace Axes.Test
variable {E : Axes d} {f : Plane d → ℝ} (p : E.Test f) (hx : E.region T)

include p hx in
theorem minor_bound {a : Plane d → ℝ} {l : ℝ≥0} (ha : LipschitzWith l a) (i j k : Fin d) :
    |∫ x, a x * (dx i (dx i f) x * dx j (dx k f) x -
      dx j (dx i f) x * dx i (dx k f) x) ∂baseVol T| ≤
      (l:ℝ) * ((mass T (dx i (dx i f)) + mass T (dx j (dx i f))) * mass T (dx k f)) := by
  by_cases hi : i = k
  · subst k
    simp only [mul_comm (dx j (dx i f) _) (dx i (dx i f) _),sub_self,mul_zero,integral_zero,abs_zero]
    exact mul_nonneg l.coe_nonneg (mul_nonneg (add_nonneg (mass_nn T _) (mass_nn T _)) (mass_nn T _))
  let g (r) := fun x => dx r (dx i f) x * dx k f x
  have hr (r) : ContDiff ℝ 1 (g r) :=
    (((smooth (smooth p.regular i) r).mul (smooth p.regular k))).of_le (by simp)
  have hz : E.faceZero j (g i) := fun x h => mul_eq_zero_of_left (p.twice j i x h) _
  have ht : E.faceZero i (g j) := fun x h => mul_eq_zero_of_right _
    (tangent hi (p.regular.of_le (by simp)) (p.edge i) x h)
  have hg (r s) : Integrable (fun x => a x * dx r (g s) x) (baseVol T) :=
    onBase T (ha.continuous.mul (continuous_deriv (hr s) r))
  have hv (r) : (∫ x, |g r x| ∂baseVol T) ≤ mass T (dx r (dx i f)) * mass T (dx k f) :=
    mixed_bound T (smooth (smooth p.regular i) r).continuous (smooth p.regular k).continuous
  simp_rw [minor p.regular i j k,mul_sub]
  rw [integral_sub (hg j i) (hg i j),add_mul,mul_add]
  exact (abs_sub _ _).trans (add_le_add
    ((E.coefficient hx (hr i) hz ha).trans (mul_le_mul_of_nonneg_left (hv i) l.coe_nonneg))
    ((E.coefficient hx (hr j) ht ha).trans (mul_le_mul_of_nonneg_left (hv j) l.coe_nonneg)))

#print axioms minor_bound

end Axes.Test

end NonLocalLib.Application.I6.Graded.Fifth
