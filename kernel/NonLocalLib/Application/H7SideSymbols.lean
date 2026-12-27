module

public import NonLocalLib.Application.H7SideBoth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebra of the two clock multipliers
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {C D K M r t τ : ℝ}
variable {b ζ : ℂ} {C₀ ε α : ℝ}

structure Defect (ζ z w b : ℂ) (D τ : ℝ) : Prop where
  inverse : ‖ζ⁻¹-b‖ ≤ D*τ
  clock : ‖ζ‖ * ‖b‖ ≤ D
  memory : ‖w-z‖ ≤ D*τ*‖ζ‖*‖w‖

def timeCost (K D : ℝ) := gain K + D*gain K + D^2*gain K^2

theorem timeCost_gain (hK : 0 ≤ K) (hD : 0 ≤ D) : gain K ≤ timeCost K D := by
  have k := zero_le_one.trans (gain_one hK)
  unfold timeCost
  linarith [mul_nonneg hD k,mul_nonneg (sq_nonneg D) (sq_nonneg (gain K))]

theorem Defect.combine (d : Defect ζ z w b D τ) (hτ : 0 ≤ τ) (hK : 0 ≤ K)
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hu : M*‖u‖ ≤ gain K*C) (hv : M*‖u-v‖ ≤ D*τ*‖ζ‖*gain K^2*C) :
    M*‖ζ⁻¹ • u - b • v‖ ≤ τ*(timeCost K D*C) := by
  have k := zero_le_one.trans (gain_one hK)
  rw [show ζ⁻¹ • u - b • v = (ζ⁻¹-b) • u + b • (u-v) by
    rw [sub_smul,smul_sub,sub_add_sub_cancel]]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hM).trans ?_
  rw [norm_smul,norm_smul,mul_add,show M*(‖ζ⁻¹-b‖*‖u‖) = ‖ζ⁻¹-b‖*(M*‖u‖) by ring,
    show M*(‖b‖*‖u-v‖) = ‖b‖*(M*‖u-v‖) by ring]
  have l := mul_le_mul d.inverse hu (by positivity) (by positivity)
  have j := mul_le_mul_of_nonneg_left hv (norm_nonneg b)
  have p := mul_le_mul_of_nonneg_right d.clock (show 0 ≤ D*τ*gain K^2*C by positivity)
  unfold timeCost
  linarith [mul_nonneg hτ (mul_nonneg k hC)]

theorem Load.clock (S : Sectorial T K) (hz : Wedge K z) (hw : Wedge K w)
    (hK : 0 ≤ K) (hτ : 0 ≤ τ) (hD : 0 ≤ D) (L : Load T z f g) (J : Load T w f u)
    (smooth : Bool) (rα : ‖z‖ = ‖ζ‖^α) (d : Defect ζ z w b D τ) :
    ‖ζ‖^(sigma smooth α) * ‖ζ⁻¹ • timeTerm smooth T g-b • timeTerm smooth T u‖ ≤
      τ*(timeCost K D*‖f‖) :=
  d.combine hτ hK hD (by positivity) (norm_nonneg _) (L.tail S hz hK smooth rα)
    (L.diff S hz hw hK J smooth rα d.memory (by positivity))

end NonLocalLib.Application.H7.OneSided
