module

public import NonLocalLib.Application.P2SolidVariation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P2 · The scalar force from the stored energy

The integral formula for directional work is obtained by expanding the
actual quadratic energy before taking its derivative. This avoids a
differentiation-under-the-integral assumption.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Solid
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.EdgeKernel
open NonLocalLib.Application.P2Isotropy
open scoped RealInnerProductSpace

variable {δ k α μ : ℝ} {w : ℝ → ℝ} {Y : Vec3 → Vec3}

variable {V : Vec3 → ℝ}

theorem square_expansion (h : Influence δ w) (a : Admissible δ w Y) (v : Test δ w Y V)
    (t : ℝ) :
    (∫ x, w ‖x‖ * residual δ w (fun z => lengthChange Y z + t * V z) x ^ 2 ∂bonds δ) =
    (∫ x, w ‖x‖ * deviation δ w Y x ^ 2 ∂bonds δ) +
    (2*t) * (∫ x, pair w (deviation δ w Y) V x ∂bonds δ) +
    t ^ 2 * ∫ x, w ‖x‖ * residual δ w V x ^ 2 ∂bonds δ := by
  obtain ⟨hi,he⟩ := vary_cross h a v
  have ha : Integrable (fun x => w ‖x‖ * deviation δ w Y x ^ 2 +
      2*t * pair w (deviation δ w Y) (residual δ w V) x) (bonds δ) :=
    a.2.add (hi.const_mul (2*t))
  rw [← he, ← integral_const_mul, ← integral_const_mul,
    ← integral_add a.2 (hi.const_mul _),
    ← integral_add ha (v.square.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [residual, vary_dilation a v, pair]
  simp only [lengthChange, deviation]
  ring

theorem work_formula (v : Test δ w Y V) (k α : ℝ) :
    (∫ x, intensity δ k α w Y x * V x ∂bonds δ) =
    k * dilation δ w Y * work δ w V +
    α * ∫ x, pair w (deviation δ w Y) V x ∂bonds δ := by
  have f : (fun x => intensity δ k α w Y x * V x) =
      fun x => (3*k/mass δ w * dilation δ w Y) * pair w (‖·‖) V x +
       α * pair w (deviation δ w Y) V x := by
    funext x
    unfold intensity pair
    ring
  rw [f, integral_add (v.first.const_mul _) (v.cross.const_mul _),
    integral_const_mul, integral_const_mul]
  unfold work pair
  ring

theorem scalar_force (h : Influence δ w) (a : Admissible δ w Y)
    (k α : ℝ) (v : Test δ w Y V) :
    HasDerivAt (fun t : ℝ => density δ k α w (fun x => lengthChange Y x + t * V x))
      (∫ x, intensity δ k α w Y x * V x ∂bonds δ) 0 := by
  rw [work_formula v]
  simp only [density, vary_dilation a v, square_expansion h a v]
  have ti := hasDerivAt_id' (0:ℝ)
  have hd := ((ti.mul_const (work δ w V)).const_add (dilation δ w Y)).pow 2
  have hv := ((((ti.const_mul 2).mul_const
    (∫ x, pair w (deviation δ w Y) V x ∂bonds δ)).const_add
    (∫ x, w ‖x‖ * deviation δ w Y x ^ 2 ∂bonds δ)).add
    ((ti.pow 2).mul_const (∫ x, w ‖x‖ * residual δ w V x ^ 2 ∂bonds δ)))
  convert ((hd.const_mul k).div_const 2).add (hv.const_mul (α/2)) using 1
  ring

#print axioms scalar_force

end NonLocalLib.Application.P2.Solid
