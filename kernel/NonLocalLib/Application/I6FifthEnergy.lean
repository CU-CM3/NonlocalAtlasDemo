module

public import NonLocalLib.Application.I6FifthForm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy bounds for physical values and gradients
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}

theorem l2_sq {G : Type*} [NormedAddCommGroup G] (z : Lp G 2 (baseVol T)) :
    Integrable (fun x => ‖z x‖^2) (baseVol T) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z)).mp (Lp.memLp z)

namespace Form
variable (D : Form T B A)

theorem integrable (ha : 1 ≤ A) (u : F) : Integrable (D.integrand u) (baseVol T) := by
  have hd : AEStronglyMeasurable D.diffusion (baseVol T) :=
    D.smooth.aestronglyMeasurable_of_isCompact (compact_body T) (compact_body T).measurableSet
  have hg := Lp.aestronglyMeasurable (D.grad u)
  have hv := (ContinuousLinearMap.id ℝ (Plane d →L[ℝ] Plane d)).aestronglyMeasurable_comp₂ hd hg
  have hm : AEStronglyMeasurable (D.integrand u) (baseVol T) :=
    (hg.inner hv).add (D.measurable.mul ((Lp.aestronglyMeasurable (B.inc u)).pow 2))
  apply (((l2_sq (D.grad u)).add (l2_sq (B.inc u))).const_mul A).mono' hm
  filter_upwards [D.pointwise ha u] with x hx
  rw [Real.norm_of_nonneg hx.2.1]
  exact hx.2.2

theorem gradient_cost (ha : 1 ≤ A) (u : F) : ‖D.grad u‖^2 ≤ A * ‖u‖^2 := by
  rw [norm_sq_int,D.energy,← integral_const_mul]
  exact integral_mono_ae (l2_sq _) ((D.integrable ha u).const_mul A)
    ((D.pointwise ha u).mono fun _ hx => hx.1)

theorem energy_cost (ha : 1 ≤ A) (u : F) :
    ‖u‖^2 ≤ A * (‖D.grad u‖^2 + ‖B.inc u‖^2) := by
  rw [D.energy,norm_sq_int,norm_sq_int,← integral_add (l2_sq _) (l2_sq _),← integral_const_mul]
  exact integral_mono_ae (D.integrable ha u)
    (((l2_sq (D.grad u)).add (l2_sq (B.inc u))).const_mul A)
    ((D.pointwise ha u).mono fun _ hx => hx.2.2)

theorem compare (ha : 1 ≤ A) (u v : F) :
    ‖u-v‖^2 ≤ (2*A) * ‖D.pair u - D.pair v‖^2 := by
  apply (D.energy_cost ha (u-v)).trans
  rw [map_sub,map_sub,Prod.norm_def]
  change A * (‖D.grad u-D.grad v‖^2 + ‖B.inc u-B.inc v‖^2) ≤
    2*A * (max ‖B.inc u-B.inc v‖ ‖D.grad u-D.grad v‖)^2
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (le_max_left ‖B.inc u-B.inc v‖ ‖D.grad u-D.grad v‖) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (le_max_right ‖B.inc u-B.inc v‖ ‖D.grad u-D.grad v‖) 2
  rw [mul_comm 2,mul_assoc,two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) (zero_le_one.trans ha)

#print axioms gradient_cost
#print axioms compare

end Form

end NonLocalLib.Application.I6.Graded.Fifth
