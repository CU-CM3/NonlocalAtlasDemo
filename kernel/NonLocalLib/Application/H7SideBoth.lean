module

public import NonLocalLib.Application.H7SideResolvent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Keep the two initial data regimes separate inside the same contour estimate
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

/-- Smooth data use shifted (T f), rough data use shifted f. Here f = A v or v. -/
def spaceTerm (smooth : Bool) (T : E →ₗ[ℂ] E) (z : ℂ) (f g : E) : E :=
  if smooth then T f-T g else z • T g

/-- For the time error take the solution with a minus sign in the inversion formula.
For rough projected data the common orthogonal complement has zero discrete evolution. -/
def timeTerm (smooth : Bool) (T : E →ₗ[ℂ] E) (g : E) : E :=
  if smooth then T g else g

def sigma (smooth : Bool) (α : ℝ) : ℝ := if smooth then α else 0

theorem Load.space (S : Sectorial T K) (D : Sectorial U K) (hz : Wedge K z)
    (hK : 0 ≤ K) (L : Load T z f g) (J : Load U z f v)
    (hC : 0 ≤ C) (e : ∀ x, ‖T x-U x‖ ≤ C*‖x‖) (smooth : Bool) (rα : ‖z‖ = r^α) :
    r^(sigma smooth α)*‖spaceTerm smooth T z f g-spaceTerm smooth U z f v‖ ≤
      r^α*((1+gain K^2)*C*‖f‖) := by
  have h := L.spatial S D hz hK J hC e
  cases smooth
  · simp only [sigma,spaceTerm,Bool.false_eq_true,↓reduceIte,Real.rpow_zero,one_mul,
      ← smul_sub,norm_smul,← rα]
    exact mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hC (norm_nonneg f)]) (norm_nonneg _)
  · simp only [sigma,spaceTerm,↓reduceIte,← rα]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans ((add_le_add (e f) h).trans_eq (by ring))

theorem Load.tail (S : Sectorial T K) (hz : Wedge K z) (hK : 0 ≤ K)
    (L : Load T z f g) (smooth : Bool) (rα : ‖z‖ = r^α) :
    r^(sigma smooth α) * ‖timeTerm smooth T g‖ ≤ gain K*‖f‖ := by
  cases smooth
  · simpa [sigma,timeTerm] using L.bound S hz hK
  · simpa [sigma,timeTerm,rα] using L.shift S hz hK

theorem Load.diff (S : Sectorial T K) (hz : Wedge K z) (hw : Wedge K w) (hK : 0 ≤ K)
    (L : Load T z f g) (J : Load T w f u) (smooth : Bool) (rα : ‖z‖ = r^α)
    (d : ‖w-z‖ ≤ D*‖w‖) (hD : 0 ≤ D) :
    r^(sigma smooth α) * ‖timeTerm smooth T g-timeTerm smooth T u‖ ≤
      D*gain K^2*‖f‖ := by
  have k := zero_le_one.trans (gain_one hK)
  have m : gain K * (‖w-z‖*‖T u‖) ≤ D*gain K^2*‖f‖ := by
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right d (norm_nonneg _)) k)
    rw [mul_assoc D]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (J.shift S hw hK) hD)
      k).trans_eq (by ring)
  have l := L.temporal S hz hK J
  cases smooth
  · simpa [sigma,timeTerm] using l.1.trans m
  · simpa [sigma,timeTerm,rα] using l.2.trans m

end NonLocalLib.Application.H7.OneSided
