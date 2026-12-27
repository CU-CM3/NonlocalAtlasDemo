module

public import NonLocalLib.Application.H7SideCompare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Precise interface with the two transform representations
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {C D K M r t τ : ℝ}
variable {θ φ R d α : ℝ} {μ : Measure ℝ} {smooth : Bool} {ζ : ℂ}
    {L N J : ℂ → E}
open NonLocalLib.Application.H9Continue
open NonLocalLib.Kernel.SectorIntegral
variable {err : E} {A : Narrow K d θ}

/-- Unestimated inversion formula. The two terms are the elliptic defect on the
whole contour, and the difference of the discrete and continuous time formulas.
In the smooth case f is A v, in the rough case v; g is its orthogonal projection. -/
structure Inversion (T U : E →ₗ[ℂ] E) (f g : E) (L N J : ℂ → E)
    (μ : Measure ℝ) (smooth : Bool) (K τ t R θ α : ℝ) (err : E) : Prop where
  project : inner ℂ g (f-g) = 0
  continuous : Solves T K f L
  semidiscrete : Solves U K f N
  loads : Solves U K g J
  stieltjes : spectral μ τ t R θ α
  space : onWhole (spatial smooth α T U f L N) t⁻¹ θ
  finite : onPaths (discreteTime smooth τ μ U J) t⁻¹ R θ
  full : onWhole (exactTime smooth α U J) t⁻¹ θ
  identity : err = (2*(π:ℂ)*Complex.I)⁻¹ •
    ((differencePart t R θ 0 (spatial smooth α T U f L N)).value θ +
    (differencePart t R θ (discreteTime smooth τ μ U J) (exactTime smooth α U J)).value θ)

theorem projected (h : inner ℂ g (f-g) = 0) : ‖g‖ ≤ ‖f‖ := by
  rw [inner_sub_right,sub_eq_zero] at h
  have m := norm_inner_le_norm (𝕜 := ℂ) g f
  rw [h,inner_self_eq_norm_sq_to_K,norm_pow] at m
  change ‖(‖g‖:ℂ)‖ ^ 2 ≤ _ at m
  rw [Complex.norm_of_nonneg (norm_nonneg g),sq] at m
  rcases (norm_nonneg g).eq_or_lt with e|e
  · exact e.symm.trans_le (norm_nonneg _)
  exact (mul_le_mul_iff_right₀ e).mp m

theorem inversion_norm (u v : E) :
    ‖(2*(π:ℂ)*Complex.I)⁻¹ • (u+v)‖ ≤ ‖u‖+‖v‖ := by
  rw [norm_smul,norm_inv,norm_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_of_nonneg pi_pos.le,Complex.norm_ofNat]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (by linarith [pi_gt_three]))).trans (norm_add_le _ _)

end NonLocalLib.Application.H7.OneSided
