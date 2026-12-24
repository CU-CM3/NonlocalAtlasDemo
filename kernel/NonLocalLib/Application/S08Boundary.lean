module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# S08 · elimination of missing increments in the Neumann collar

The exterior measure includes the radial weight J. In tangent and
outward normal coordinates, x is at height −b and y at n−b.
A separate line measure contains the weight H on the interior
contour through x. Neither measure contains the unknown function.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S08.Collar
open MeasureTheory

abbrev Plane := ℝ × ℝ
def dn (b : ℝ) (y : Plane) := (y.2-b)^2 - b^2
def moment (b : ℝ) (y : Plane) := y.1^2 - dn b y

/-- Exact increment of a quadratic at (0,−b) in the tangent frame. -/
def increment (a g A B C b : ℝ) (y : Plane) :=
  a*y.1 + g*y.2 + A*y.1^2/2 + B*y.1*(y.2-b) + C*dn b y/2

theorem paired (a g A B C b : ℝ) (y : Plane) :
    increment a g A B C b y + increment a g A B C b (-y.1,y.2) =
    2*g*y.2 - (-(A+C))*dn b y + A*moment b y := by
  simp only [increment,dn,moment]
  ring

/-- The symmetric one-dimensional line integral recovers its
quadratic coefficient when the second moment equals one. -/
theorem line_quadratic (η : Measure ℝ) (one : (∫ t, t^2 ∂η) = 1)
    (d q : ℝ) :
    (∫ t, (d*t+q*t^2/2) + (d*(-t)+q*(-t)^2/2) ∂η) = q := by
  have p : (fun t : ℝ => (d*t+q*t^2/2) + (d*(-t)+q*(-t)^2/2)) =
      (fun t => q*t^2) := by funext t; ring
  rw [p,integral_const_mul,one,mul_one]

variable {μ : Measure Plane} {b : ℝ}

def load (μ : Measure Plane) (b f g κ : ℝ) :=
  f - (∫ y, dn b y ∂μ)*f + (2*(∫ y, y.2 ∂μ) - (∫ y, moment b y ∂μ)*κ)*g

/-- Predicted doubled exterior increment after eliminating the normal
second derivative and substituting the interior line row L. -/
def predicted (b f g κ L : ℝ) (y : Plane) :=
  2*g*y.2 - f*dn b y + (L-κ*g)*moment b y

theorem integrate_prediction (hn : Integrable (fun y => y.2) μ)
    (hd : Integrable (dn b) μ) (hm : Integrable (moment b) μ)
    (f g κ L : ℝ) :
    (∫ y, predicted b f g κ L y ∂μ) =
      load μ b f g κ - f + (∫ y, moment b y ∂μ)*L := by
  have i : Integrable (fun y => 2*g*y.2 - f*dn b y) μ := (hn.const_mul (2*g)).sub (hd.const_mul f)
  unfold predicted load
  rw [integral_add i (hm.const_mul _),integral_sub (hn.const_mul _) (hd.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul]
  ring

-- claim: S08-result-1@1
/-- Derivation of (2.4) from a missing-row estimate. The doubled
exterior increment is approximated using the flux, the normal
moment and the tangential row corrected by κg. The interior
equation then has exactly the integrated remainder as residual.
A pointwise remainder estimate and the geometry of a curved collar
must be supplied separately. -/
theorem eliminate_exterior (hn : Integrable (fun y => y.2) μ)
    (hd : Integrable (dn b) μ) (hm : Integrable (moment b) μ)
    (η : Measure ℝ) (row : ℝ → ℝ) (f g κ interior : ℝ)
    (missing err : Plane → ℝ) (he : Integrable err μ)
    (approximation : ∀ᵐ y ∂μ, missing y =
      predicted b f g κ (2 * ∫ t, row t ∂η) y + err y)
    (equation : interior - (∫ y, missing y ∂μ) = f) :
    interior - 2*(∫ y, moment b y ∂μ)*(∫ t, row t ∂η) - load μ b f g κ =
      ∫ y, err y ∂μ := by
  let L := 2 * ∫ t, row t ∂η
  have hi : Integrable (predicted b f g κ L) μ :=
    ((hn.const_mul (2*g)).sub (hd.const_mul f)).add (hm.const_mul _)
  rw [integral_congr_ae approximation,integral_add hi he,
    integrate_prediction hn hd hm] at equation
  unfold L at *
  linarith

#print axioms paired
#print axioms line_quadratic
#print axioms eliminate_exterior
end NonLocalLib.Application.S08.Collar
