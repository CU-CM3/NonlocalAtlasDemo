module

public import NonLocalLib.Application.I6OppositeFaces
public import NonLocalLib.Kernel.BoxMinor
public import NonLocalLib.Application.I6FifthLipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Lipschitz coefficients on a pair of faces

Approximate a scalar entry uniformly with no loss in the derivative bound. This integration by parts only uses a normal trace on the chosen faces.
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

theorem onBase (T : Board d h C N ι σ) {g : Plane d → ℝ} (hg : Continuous g) :
    Integrable g (baseVol T) :=
  hg.continuousOn.integrableOn_compact (compact_body T)

theorem field_c1 (f : Field d) : ContDiff ℝ 1 f.u :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨_, (innerSL ℝ).continuous.comp f.cgrad, f.first⟩

namespace Axes
variable (E : Axes d) (hx : E.region T) {i : Fin d} {k : ℝ≥0}
    {f a : Plane d → ℝ}

include hx in
theorem smooth_coefficient (hf : ContDiff ℝ 1 f) (hz : E.faceZero i f)
    (p : Field d) (hg : ∀ x, ‖p.grad x‖ ≤ k) :
    |∫ x, p.u x * dx i f x ∂baseVol T| ≤ k * ∫ x, |f x| ∂baseVol T := by
  have h := E.vanish_integral hx i ((field_c1 p).mul hf)
    (fun x hx => mul_eq_zero_of_right _ (hz x hx))
  simp_rw [BoxFlux.mul (field_c1 p) hf] at h
  have h₀ : Integrable (fun x => dx i p.u x * f x) (baseVol T) := onBase T ((continuous_deriv (field_c1 p) i).mul hf.continuous)
  have h₁ : Integrable (fun x => p.u x * dx i f x) (baseVol T) := onBase T (p.cont.mul (continuous_deriv hf i))
  rw [integral_add h₀ h₁,add_eq_zero_iff_neg_eq] at h
  rw [← h,abs_neg,← Real.norm_eq_abs,← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono h₀.norm ((onBase T hf.continuous.abs).const_mul (k:ℝ))
  intro x
  change ‖dx i p.u x * f x‖ ≤ (k:ℝ) * |f x|
  rw [norm_mul,Real.norm_eq_abs (f x)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  change ‖fderiv ℝ p.u x (frame d i)‖ ≤ _
  rw [first_dir,slope,Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (by rw [(frame d).norm_eq_one,mul_one]; exact hg x)

include hx in
theorem coefficient (hf : ContDiff ℝ 1 f) (hz : E.faceZero i f) (ha : LipschitzWith k a) :
    |∫ x, a x * dx i f x ∂baseVol T| ≤ k * ∫ x, |f x| ∂baseVol T := by
  let I := ∫ x, ‖dx i f x‖ ∂baseVol T
  let J := (k:ℝ) * ∫ x, |f x| ∂baseVol T
  suffices |∫ x, a x * dx i f x ∂baseVol T| ≤ 0*I + J by simpa [J] using this
  have ht : Tendsto (fun ε : ℝ => ε*I+J) (𝓝[>] 0) (𝓝 (0*I+J)) :=
    (continuous_id.mul continuous_const |>.add continuous_const).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨p,hp,hg⟩ := approximate_lip ha (show 0 < ε from hε)
  have h₀ : Integrable (fun x => a x * dx i f x) (baseVol T) := onBase T (ha.continuous.mul (continuous_deriv hf i))
  have h₁ : Integrable (fun x => p.u x * dx i f x) (baseVol T) := onBase T (p.cont.mul (continuous_deriv hf i))
  have tr (x y : ℝ) : |x| ≤ |x-y|+|y| := by simpa using abs_add_le (x-y) y
  refine le_trans (tr _ _ ) (add_le_add ?_
    (E.smooth_coefficient hx hf hz p hg))
  unfold I
  rw [← integral_sub h₀ h₁,← Real.norm_eq_abs,← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (h₀.sub h₁).norm ((onBase T (continuous_deriv hf i)).norm.const_mul ε)
  intro x
  change ‖a x * dx i f x - p.u x * dx i f x‖ ≤ ε * ‖dx i f x‖
  rw [← sub_mul,norm_mul,← dist_eq_norm,dist_comm]
  exact mul_le_mul_of_nonneg_right (hp x) (norm_nonneg _)

#print axioms coefficient

end Axes

end NonLocalLib.Application.I6.Graded.Fifth
