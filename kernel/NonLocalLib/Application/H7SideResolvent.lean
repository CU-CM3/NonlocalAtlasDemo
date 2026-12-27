module

public import NonLocalLib.Application.H7SideWedge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two perturbations of an inverse under a complex shift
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

/-- We use the load variable g. The solution at shift z is T g. -/
def Load (T : E →ₗ[ℂ] E) (z : ℂ) (f g : E) := g+z • T g = f

theorem Load.bound (S : Sectorial T K) (hz : Wedge K z) (hK : 0 ≤ K)
    (L : Load T z f g) : ‖g‖ ≤ gain K * ‖f‖ := (S.stable hz hK g).trans_eq (by rw [L])

theorem Load.shift (S : Sectorial T K) (hz : Wedge K z) (hK : 0 ≤ K)
    (L : Load T z f g) : ‖z‖*‖T g‖ ≤ gain K * ‖f‖ := by
  have d := S.flux hz hK g
  rw [L] at d
  unfold gain
  linarith [norm_nonneg f]

theorem Load.spatial (S : Sectorial T K) (D : Sectorial U K) (hz : Wedge K z)
    (hK : 0 ≤ K) (L : Load T z f g) (J : Load U z f v)
    (hC : 0 ≤ C) (e : ∀ x, ‖T x-U x‖ ≤ C*‖x‖) :
    ‖T g-U v‖ ≤ gain K^2*C*‖f‖ := by
  have M : z • (T g - U v) = v - g := by
    rw [smul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ g];exact L.trans J.symm)
  have N : (T g-U v) + z • U (T g-U v) = T g - U g := by
    rw [← map_smul,M,map_sub,sub_add_sub_cancel]
  have k := zero_le_one.trans (gain_one hK)
  have d := D.stable hz hK (T g-U v)
  rw [N] at d
  refine d.trans ((mul_le_mul_of_nonneg_left ((e g).trans
    (mul_le_mul_of_nonneg_left (L.bound S hz hK) hC)) k).trans_eq ?_)
  ring

theorem Load.temporal (S : Sectorial T K) (hz : Wedge K z) (hK : 0 ≤ K)
    (L : Load T z f g) (J : Load T w f u) :
    ‖g-u‖ ≤ gain K * (‖w-z‖*‖T u‖) ∧ ‖z‖*‖T g-T u‖ ≤ gain K * (‖w-z‖*‖T u‖) := by
  have a : Load T z ((w-z) • T u) (g-u) := by
    unfold Load
    rw [sub_smul,map_sub,smul_sub,sub_add_sub_comm,L,← J,add_sub_add_left_eq_sub]
  have h := a.bound S hz hK
  have d := a.shift S hz hK
  rw [norm_smul] at h
  rw [map_sub,norm_smul] at d
  exact ⟨h,d⟩

end NonLocalLib.Application.H7.OneSided
