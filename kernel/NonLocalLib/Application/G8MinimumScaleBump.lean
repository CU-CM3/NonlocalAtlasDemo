module

public import NonLocalLib.Application.G8MinimumBumps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform bounds for all the rescaled cutoffs
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}


open scoped ContDiff
variable {γ : E → ℝ} {a b s L R : ℝ} {ι : Type*} {p : ι → E}

namespace Profile
variable (B : Profile E)

def bump (r : ℝ) (z x : E) := B.f (r⁻¹ • (x-z))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rescale (r : ℝ) (z : E) : ContDiff ℝ ∞ (B.bump r z) :=
  B.smooth.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem slope (hr : 0 < r) (z x : E) :
    ‖fderiv ℝ (B.bump r z) x‖ ≤ B.K / r := by
  have D : HasFDerivAt (fun y : E => r⁻¹ • (y-z))
      (r⁻¹ • ContinuousLinearMap.id ℝ E) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z).const_smul _
  have D' := ((B.smooth.differentiable (by simp)) _).hasFDerivAt.comp x D
  change ‖fderiv ℝ (B.f ∘ (fun y : E => r⁻¹ • (y-z))) x‖ ≤ _
  rw [D'.fderiv,div_eq_mul_inv]
  apply ContinuousLinearMap.opNorm_comp_le _ _ |>.trans
  refine mul_le_mul (B.bound _) ?_ (norm_nonneg _) B.nonneg
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le]
  exact mul_le_of_le_one_right (inv_pos.mpr hr).le ContinuousLinearMap.norm_id_le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem outside (hr : 0 < r) {x z : E} (hx : r ≤ dist x z) :
    ∀ᶠ y in 𝓝 x, B.bump r z y = 0 := by
  have hv : 3/4*r < dist x z := by linarith
  filter_upwards [((continuous_id.dist (continuous_const (y := z))).tendsto x).eventually
    (lt_mem_nhds hv)] with y hy
  apply B.away
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,← dist_eq_norm,
    le_inv_mul_iff₀ hr,mul_comm]
  exact le_of_lt hy

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inside (hr : 0 < r) {x z : E} (hx : dist x z < r/2) :
    ∀ᶠ y in 𝓝 x, B.bump r z y = 1 := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hx)] with y hy
  apply B.plateau
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,← dist_eq_norm,inv_mul_le_iff₀ hr]
  linarith [mem_ball.mp hy]

end Profile

end NonLocalLib.Application.G8.Balls.Variational
