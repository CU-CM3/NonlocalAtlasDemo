module

public import NonLocalLib.Application.P2SolidRadial
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P2 · Vary the scalar extension in (104)

The dilation and deviatoric extension are both linear in the scalar
extension. The orthogonality calculation below removes the apparent
extra force from differentiating the isotropic part of the deviation.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Solid
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.EdgeKernel
open NonLocalLib.Application.P2Isotropy
open scoped RealInnerProductSpace

variable {δ k α μ : ℝ} {w : ℝ → ℝ} {Y : Vec3 → Vec3}

def work (δ : ℝ) (w : ℝ → ℝ) (V : Vec3 → ℝ) :=
  3 / mass δ w * ∫ x, w ‖x‖ * ‖x‖ * V x ∂bonds δ

def residual (δ : ℝ) (w : ℝ → ℝ) (V : Vec3 → ℝ) (x : Vec3) :=
  V x - work δ w V * ‖x‖ / 3

def density (δ k α : ℝ) (w : ℝ → ℝ) (V : Vec3 → ℝ) :=
  k * work δ w V ^ 2 / 2 +
  α / 2 * ∫ x, w ‖x‖ * residual δ w V x ^ 2 ∂bonds δ

def lengthChange (Y : Vec3 → Vec3) (x : Vec3) := ‖Y x‖ - ‖x‖

def pair (w : ℝ → ℝ) (f g : Vec3 → ℝ) (x : Vec3) := w ‖x‖ * f x * g x

/-- Test directions with finite products in the scalar energy. -/
structure Test (δ : ℝ) (w : ℝ → ℝ) (Y : Vec3 → Vec3) (V : Vec3 → ℝ) : Prop where
  first : Integrable (pair w (‖·‖) V) (bonds δ)
  cross : Integrable (pair w (deviation δ w Y) V) (bonds δ)
  square : Integrable (fun x => w ‖x‖ * residual δ w V x ^ 2) (bonds δ)

theorem identify (δ k α : ℝ) (w : ℝ → ℝ) (Y : Vec3 → Vec3) :
    density δ k α w (lengthChange Y) = energy δ k α w Y := rfl

theorem orthogonal (h : Influence δ w) (a : Admissible δ w Y) :
    Integrable (pair w (deviation δ w Y) (‖·‖)) (bonds δ) ∧
    (∫ x, pair w (deviation δ w Y) (‖·‖) x ∂bonds δ) = 0 := by
  have f : pair w (deviation δ w Y) (‖·‖) = fun x =>
      contribution w Y x - (dilation δ w Y / 3) * (w ‖x‖ * ‖x‖^2) := by
    funext x
    unfold pair contribution deviation
    ring
  rw [f]
  refine ⟨a.1.sub (h.finite.const_mul _),?_⟩
  rw [integral_sub a.1 (h.finite.const_mul _), integral_const_mul]
  change (∫ x, contribution w Y x ∂bonds δ) - dilation δ w Y / 3 * mass δ w = 0
  unfold dilation
  have hp := h.pos
  field_simp
  ring

variable {V : Vec3 → ℝ}

theorem vary_dilation (a : Admissible δ w Y) (v : Test δ w Y V) (t : ℝ) :
    work δ w (fun x => lengthChange Y x + t * V x) =
    dilation δ w Y + t * work δ w V := by
  have e : (fun x => w ‖x‖ * ‖x‖ * (lengthChange Y x + t * V x)) =
      fun x => contribution w Y x + t * pair w (‖·‖) V x := by
    funext x
    unfold contribution lengthChange pair
    ring
  unfold work dilation
  rw [e, integral_add a.1 (v.first.const_mul _), integral_const_mul]
  unfold pair
  ring

theorem vary_cross (h : Influence δ w) (a : Admissible δ w Y) (v : Test δ w Y V) :
    Integrable (pair w (deviation δ w Y) (residual δ w V)) (bonds δ) ∧
    (∫ x, pair w (deviation δ w Y) (residual δ w V) x ∂bonds δ) =
      ∫ x, pair w (deviation δ w Y) V x ∂bonds δ := by
  have e : pair w (deviation δ w Y) (residual δ w V) = fun x =>
      pair w (deviation δ w Y) V x -
      (work δ w V / 3) * pair w (deviation δ w Y) (‖·‖) x := by
    funext x
    unfold pair residual
    ring
  obtain ⟨i,z⟩ := orthogonal h a
  rw [e]
  refine ⟨v.cross.sub (i.const_mul _),?_⟩
  rw [integral_sub v.cross (i.const_mul _), integral_const_mul, z, mul_zero, sub_zero]

#print axioms vary_cross

end NonLocalLib.Application.P2.Solid
