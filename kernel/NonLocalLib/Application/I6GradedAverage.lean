module

public import Mathlib.MeasureTheory.Function.L2Space

public import NonLocalLib.Application.I6GradedReference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volume averages and squared deviations
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open H7Continue
namespace Reference
variable {d : ℕ} {h C : ℝ}
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

namespace Region
variable (R : Region d)


def avg (f : Plane d → Z) : Z := (volume.real R.cell)⁻¹ • ∫ x in R.cell, f x

omit [InnerProductSpace ℝ Z] [CompleteSpace Z] in
theorem integrable {f : Plane d → Z} (hf : Continuous f) :
    IntegrableOn f R.cell := hf.continuousOn.integrableOn_compact R.compact

theorem avg_const (z : Z) : R.avg (fun _ => z) = z := by
  rw [avg,setIntegral_const,inv_smul_smul₀ R.pos.ne']

theorem avg_mul (a : ℝ) (f : Plane d → ℝ) :
    R.avg (fun x => a*f x) = a * R.avg f := by
  simp only [avg,integral_const_mul,smul_eq_mul]
  ring

omit [CompleteSpace Z] in
theorem avg_add {f g : Plane d → Z} (hf : Continuous f) (hg : Continuous g) :
    R.avg (fun x => f x + g x) = R.avg f + R.avg g := by
  rw [avg,integral_add (R.integrable hf) (R.integrable hg),smul_add]
  rfl

omit [CompleteSpace Z] in
theorem avg_sub {f g : Plane d → Z} (hf : Continuous f) (hg : Continuous g) :
    R.avg (fun x => f x - g x) = R.avg f - R.avg g := by
  rw [avg,integral_sub (R.integrable hf) (R.integrable hg),smul_sub]
  rfl

theorem avg_mono {f g : Plane d → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ R.cell, f x ≤ g x) : R.avg f ≤ R.avg g := by
  simp only [avg,smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr R.pos.le)
  exact integral_mono_ae (R.integrable hf) (R.integrable hg)
    ((ae_restrict_mem R.compact.measurableSet).mono h)

theorem avg_nonneg {f : Plane d → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ R.avg f :=
  mul_nonneg (inv_nonneg.mpr R.pos.le) (integral_nonneg hf)

theorem avg_inner (z : Z) {f : Plane d → Z} (hf : Continuous f) :
    R.avg (fun x => ⟪z,f x⟫) = ⟪z,R.avg f⟫ := by
  rw [avg,integral_inner (R.integrable hf),avg,real_inner_smul_right]
  rfl

theorem avg_sq {f : Plane d → Z} (hf : Continuous f) :
    ‖R.avg f‖^2 ≤ R.avg (fun x => ‖f x‖^2) := by
  let z := R.avg f
  have h := R.avg_mono (continuous_const.mul (continuous_const.inner hf))
    ((hf.norm.pow 2).add continuous_const)
    (f:=fun x => 2*⟪z,f x⟫) (g:=fun x => ‖f x‖^2 + ‖z‖^2)
    (fun x _ => by have h := sq_nonneg ‖z-f x‖; rw [norm_sub_sq_real] at h; linarith)
  rw [R.avg_mul,R.avg_inner z hf,R.avg_add (f:=fun x => ‖f x‖^2) (g:=fun _ => ‖z‖^2) (hf.norm.pow 2) continuous_const,R.avg_const] at h
  unfold z at h
  rw [real_inner_self_eq_norm_sq] at h
  linarith

end Region

end Reference

end NonLocalLib.Application.I6.Graded
