module

public import NonLocalLib.Application.S12InterpolationCoercive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · From the coefficient norm to the reconstruction norm

The same two constants serve all finite observation sets
when the two norm comparisons are uniform. The cell volume
cancels, leaving only fixed physical and spline constants.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

variable {δ R H₀ K E : ℝ} {Ω : Set (ι → ℝ)}
variable {U V W F : Displacement ι}

variable {S : Finset (ι → ℤ)} {δ₀ : ℝ}

variable {α β c C A D : ℝ}

def Comparison (ι : Type*) [Fintype ι] (c C : ℝ) : Prop :=
  ∀ {h : ι → ℝ} {Hmax R : ℝ} {Ω : Set (ι → ℝ)}, Mesh h Hmax →
    (∀ x ∈ Ω, ‖x‖ ≤ R) → ∀ S, SiteSet h Ω S → ∀ U : Displacement ι,
      c * (∏ i, h i) * siteSquare h S U ≤ (gridNorm h Ω U)^2 ∧
      (gridNorm h Ω U)^2 ≤ C * (∏ i, h i) * siteSquare h S U

def ratio (c C A D : ℝ) := 1 + Real.sqrt (C*D^2/(c*A^2))

theorem ratio_pos (c C A D : ℝ) : 0 < ratio c C A D :=
  add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)

theorem ratio_bound {x y u v t : ℝ} (hc : 0 < c) (hC : 0 < C) (ha : 0 < A)
    (ht : 0 ≤ t) (hy : 0 ≤ y)
    (low : c*t*v ≤ y^2) (high : x^2 ≤ C*t*u) (energy : A^2*u ≤ D^2*v) :
    x ≤ ratio c C A D * y := by
  have e : x^2 ≤ (C*D^2/(c*A^2))*y^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    calc
      x^2*(c*A^2) ≤ C*t*u*(c*A^2) := mul_le_mul_of_nonneg_right high (by positivity)
      _ = c*C*t*(A^2*u) := by ring
      _ ≤ c*C*t*(D^2*v) := mul_le_mul_of_nonneg_left energy (by positivity)
      _ = C*D^2*(c*t*v) := by ring
      _ ≤ C*D^2*y^2 := mul_le_mul_of_nonneg_left low (by positivity)
  have b := Real.sqrt_le_sqrt e
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul (by positivity),Real.sqrt_sq hy] at b
  unfold ratio
  exact ((le_abs_self x).trans b).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) hy)

def inverseConstant (ι : Type*) [Fintype ι] (R H₀ δ₀ α c C : ℝ) :=
  ratio c C (diagonalFloor ι α) (chainConstant ι R H₀ δ₀)

theorem stability_from_comparison (hc : 0 < c) (hC : 0 < C) (norms : Comparison ι c C)
    (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (hr : 0 ≤ R) (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R)
    (q : SymmetricBonds ν δ) (hd : 0 ≤ δ) (cap : δ ≤ δ₀)
    (ha : 0 < α) (hb : 0 ≤ β) :
    Stability ν h Ω α β (inverseConstant ι R H₀ δ₀ α c C) := by
  intro U z
  obtain ⟨S,g⟩ := sites_exist m bounded
  have L := diagonalFloor_pos ι ha
  have b := site_inverse L.le (site_coercive m le hp hr bounded q hd cap g z ha.le hb)
  exact ratio_bound hc hC L (Finset.prod_nonneg fun i _ => (m.pos i).le)
    (grid_nonneg _ _ _) (norms m bounded S g _).1 (norms m bounded S g U).2 b

#print axioms stability_from_comparison

end NonLocalLib.Application.S12.Interpolation
