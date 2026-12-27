module

public import NonLocalLib.Application.H7SideTruncated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contour integrands for nonsymmetric elliptic inverses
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

/-- All right hand sides call the same elliptic inverse with a shifted load. -/
def Solves (T : E →ₗ[ℂ] E) (K : ℝ) (f : E) (L : ℂ → E) :=
  ∀ z : ℂ, Wedge K z → Load T z f (L z)

def shift (α : ℝ) (ζ : ℂ) := ζ ^ (α:ℂ)

def digit (μ : Measure ℝ) (τ : ℝ) (ζ : ℂ) :=
  ∫ s, sampled ((τ:ℂ)*ζ) s ∂μ

def spatial (smooth : Bool) (α : ℝ) (T U : E →ₗ[ℂ] E) (f : E) (L N : ℂ → E) (ζ : ℂ) :=
  ζ⁻¹ • (spaceTerm smooth U (shift α ζ) f (N (shift α ζ)) -
    spaceTerm smooth T (shift α ζ) f (L (shift α ζ)))

def exactTime (smooth : Bool) (α : ℝ) (U : E →ₗ[ℂ] E) (J : ℂ → E) (ζ : ℂ) :=
  ζ⁻¹ • timeTerm smooth U (J (shift α ζ))

def discreteTime (smooth : Bool) (τ : ℝ) (μ : Measure ℝ) (U : E →ₗ[ℂ] E) (J : ℂ → E) (ζ : ℂ) :=
  clock ζ τ • timeTerm smooth U (J (digit μ τ ζ))

def spectral (μ : Measure ℝ) (τ t R θ α : ℝ) :=
  ∀ r φ, Path t R θ r φ →
    Mixture μ ((τ:ℂ)*point r φ) (shift α (point r φ)) (digit μ τ (point r φ))

theorem norm_shift (ζ : ℂ) (α : ℝ) : ‖shift α ζ‖ = ‖ζ‖^α := Complex.norm_cpow_real _ _

theorem scaled {a b y : ℝ} (hr : 0 < r) (h : r^a*y ≤ r^b*M) :
    r⁻¹*y ≤ M*r^(b-a-1) := by
  rw [Real.rpow_sub hr,Real.rpow_one,Real.rpow_sub hr]
  have hp := Real.rpow_pos_of_pos hr a
  have hl := (le_div_iff₀ hp).mpr ((mul_comm y _).trans_le h)
  refine (mul_le_mul_of_nonneg_left hl (inv_pos.mpr hr).le).trans_eq ?_
  ring

theorem spatial_bound (A : Narrow K d θ) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (S : Sectorial T K) (Q : Sectorial U K)
    (l : Solves T K f L) (n : Solves U K f N) (hc : 0 ≤ C) (e : ∀ x, ‖T x-U x‖ ≤ C*‖x‖)
    (smooth : Bool) (hr : 0 < r) (hp : |φ| ≤ θ) :
    ‖spatial smooth α T U f L N (point r φ)‖ ≤
      (1+gain K^2)*C*‖f‖ * r^(α-sigma smooth α-1) := by
  have h := A.power ha ha' hr hp
  have b : ‖shift α (point r φ)‖ = r^α := by rw [norm_shift,point_norm hr.le]
  have u := (l _ h).space S Q h (zero_le_one.trans A.size) (n _ h) hc e smooth b
  rw [spatial,norm_smul,norm_inv,point_norm hr.le,norm_sub_rev]
  exact scaled hr u

end NonLocalLib.Application.H7.OneSided
