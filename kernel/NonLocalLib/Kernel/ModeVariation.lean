module

public import NonLocalLib.Kernel.SpectralMode
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The weak eigen-equation from the limiting component inequality -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.VariationalSpectrum
open Filter Topology Set Module NormedSpace

open scoped RealInnerProductSpace ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y Z : Type*} {k : ℕ} {a b : ℝ}
variable {F : ℕ → Form H Y} {G : Form H Z} {r : ℕ → ℝ}

private theorem linear_vanish {d e : ℝ} (h : ∀ t : ℝ, 0 ≤ 2*t*d + t^2 * e) : d = 0 := by
  have hp : 0 < |e|+1 := by positivity
  have hc := h (-d / (|e|+1))
  field_simp at hc
  have hd := mul_le_mul_of_nonneg_left (le_abs_self e) (sq_nonneg d)
  nlinarith [mul_nonneg (sq_nonneg d) (abs_nonneg e)]

variable {U : Form H Y} {u : Y}

/-- The argument uses only an upper quadratic bound on each variation,
with equality at t=0 inferred from the component inequality. -/
theorem Mode.weak (M : Mode U a u) (v : H) {c d : ℝ}
    (h : ∀ t : ℝ, ∃ y, U.lift y = U.lift u + t • v ∧
      0 ≤ a + 2*t*c + t^2*d ∧ U.cost y ≤ ENNReal.ofReal (a + 2*t*c + t^2*d)) :
    c = a * ⟪v,U.lift u⟫ := by
  apply sub_eq_zero.mp
  refine linear_vanish (e := d - a*⟪v,U.lift u⟫^2) ?_
  intro t
  obtain ⟨y,hy,hn,he⟩ := h t
  have h₁ := (ENNReal.ofReal_le_ofReal_iff hn).mp ((M.component y).trans he)
  rw [hy,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,M.unit,one_pow] at h₁
  linarith only [h₁]

/-- For the reverse implication, subtract the component along u and
use nonnegativity of the remainder. -/
theorem mode_of_residual (hn : ‖U.lift u‖ = 1) (he : U.cost u = ENNReal.ofReal a)
    (hr : ∀ v : Y, ∃ d : ℝ, U.cost v = ENNReal.ofReal d ∧
      ∀ t : ℝ, 0 ≤ d - 2*t*a*⟪U.lift v,U.lift u⟫ + t^2*a) : Mode U a u := by
  refine ⟨hn,he,fun v => ?_⟩
  obtain ⟨d,hd,h⟩ := hr v
  rw [hd]
  apply ENNReal.ofReal_le_ofReal
  linarith only [h ⟪U.lift v,U.lift u⟫]

#print axioms Mode.weak
#print axioms mode_of_residual
end NonLocalLib.Kernel.VariationalSpectrum
