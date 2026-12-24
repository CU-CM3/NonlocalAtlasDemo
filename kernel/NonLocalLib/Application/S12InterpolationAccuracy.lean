module

public import NonLocalLib.Application.S12InterpolationCoordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · One-dimensional synchronized estimates

Orders zero through two use four samples and the second,
third and fourth derivative bounds, respectively. Gradient
stability controls the mixed terms without any step ratio.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {h M : ℝ}

theorem gradient_control (hh : 0 < h) (d : Diff f f₁) (hm : 0 ≤ M)
    (b : ∀ z, |f₁ z| ≤ M) (x : ℝ) : |gradient h f x| ≤ 4*M := by
  have r : Bound (fun j => data h x f j - f x) (M*(2*h)) :=
    four fun _ hj => first_error d hm b (node_dist hh hj)
  have e := slope_bound (coord_mem h x).1 (coord_mem h x).2.le r
  rw [show gradient h f x =
      NonLocalLib.Kernel.CubicSpline.slope (localCoord h x) (fun j => data h x f j-f x) / h by
        unfold gradient NonLocalLib.Kernel.CubicSpline.slope; ring,
      abs_div,abs_of_pos hh,div_le_iff₀ hh]
  exact e.trans_eq (by ring)

theorem value_error (hh : 0 < h) (d : Diff f f₁) (d₁ : Diff f₁ f₂)
    (hm : 0 ≤ M) (b : ∀ z, |f₂ z| ≤ M) (x : ℝ) :
    |interpolate h f x - f x| ≤ 4*M*h^2 := by
  let p := jet h (localCoord h x) (f x) (f₁ x) 0 0
  have r : Bound (fun j => data h x f j - p j) (M*(2*h)^2) := by
    apply four
    intro j hj
    have e := linear_error d d₁ hm b (node_dist (x := x) hh hj)
    rw [atNode_eq hh] at e
    simpa only [p,data,jet,zero_mul,zero_div,add_zero] using e
  have e := value_bound (coord_mem h x).1 (coord_mem h x).2.le r
  rw [show interpolate h f x - f x =
      value (localCoord h x) (fun j => data h x f j-p j) by
        unfold interpolate value p jet; ring]
  exact e.trans_eq (by ring)

theorem gradient_error (hh : 0 < h) (d : Diff f f₁) (d₁ : Diff f₁ f₂)
    (d₂ : Diff f₂ f₃) (hm : 0 ≤ M) (b : ∀ z, |f₃ z| ≤ M) (x : ℝ) :
    |gradient h f x - f₁ x| ≤ 16*M*h^2 := by
  let p := jet h (localCoord h x) (f x) (f₁ x) (f₂ x) 0
  have r : Bound (fun j => data h x f j - p j) (M*(2*h)^3) := by
    apply four
    intro j hj
    have e := quadratic_error d d₁ d₂ hm b (node_dist (x := x) hh hj)
    rw [atNode_eq hh] at e
    simpa only [p,data,jet,zero_mul,zero_div,add_zero] using e
  have e := slope_bound (coord_mem h x).1 (coord_mem h x).2.le r
  unfold gradient
  rw [div_sub' hh.ne',abs_div,abs_of_pos hh,div_le_iff₀ hh]
  rw [show NonLocalLib.Kernel.CubicSpline.slope (localCoord h x) (data h x f) - h*f₁ x =
      NonLocalLib.Kernel.CubicSpline.slope (localCoord h x) (fun j => data h x f j-p j) by
        unfold NonLocalLib.Kernel.CubicSpline.slope p jet; ring]
  exact e.trans_eq (by ring)

theorem second_error (hh : 0 < h) (d : Diff f f₁) (d₁ : Diff f₁ f₂)
    (d₂ : Diff f₂ f₃) (d₃ : Diff f₃ f₄) (hm : 0 ≤ M) (b : ∀ z, |f₄ z| ≤ M) (x : ℝ) :
    |second h f x - f₂ x| ≤ 64*M*h^2 := by
  let p := jet h (localCoord h x) (f x) (f₁ x) (f₂ x) (f₃ x)
  have r : Bound (fun j => data h x f j - p j) (M*(2*h)^4) := by
    apply four
    intro j hj
    have e := cubic_error d d₁ d₂ d₃ hm b (node_dist (x := x) hh hj)
    rw [atNode_eq hh] at e
    exact e
  have e := curvature_bound (coord_mem h x).1 (coord_mem h x).2.le r
  have hp := sq_pos_of_pos hh
  unfold second
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  rw [show curvature (localCoord h x) (data h x f) - h^2*f₂ x =
      curvature (localCoord h x) (fun j => data h x f j-p j) by
        unfold curvature p jet; ring]
  exact e.trans_eq (by ring)

#print axioms value_error
#print axioms gradient_error
#print axioms second_error

end NonLocalLib.Application.S12.Interpolation
