module

public import NonLocalLib.Application.I6FifthProduct
public import NonLocalLib.Application.I6FifthLaplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth sine waves and their directional second derivatives
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d : ℕ}

theorem slope_product (p f : Field d) (e x : Plane d) :
    slope (product p f) e x = p.u x * slope f e x + f.u x * slope p e x := by
  change ⟪p.u x • f.grad x + f.u x • p.grad x,e⟫ = _
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  rfl

theorem curvature_product (p f : Field d) (e x : Plane d) :
    curvature (product p f) e x = p.u x * curvature f e x + f.u x * curvature p e x +
      2 * slope p e x * slope f e x := by
  change ⟪e,(p.u x • (f.Hess x e) + ⟪p.grad x,e⟫ • f.grad x) +
    (f.u x • (p.Hess x e) + ⟪f.grad x,e⟫ • p.grad x)⟫ = _
  simp only [curvature,slope,inner_add_right,real_inner_smul_right]
  rw [real_inner_comm (f.grad x) e,real_inner_comm (p.grad x) e]
  ring

def oscillation (e : Plane d) (r : ℝ) : Field d where
  u x := Real.sin (⟪e,x⟫-r)
  grad x := Real.cos (⟪e,x⟫-r) • e
  Hess x := (-Real.sin (⟪e,x⟫-r) • innerSL ℝ e).smulRight e
  first x := by
    rw [map_smul]
    exact (((innerSL ℝ e).hasFDerivAt (x := x)).sub_const r).sin
  second x := ((((innerSL ℝ e).hasFDerivAt (x := x)).sub_const r).cos).smul_const e
  smooth := by
    have hc : Continuous (fun x => -Real.sin (⟪e,x⟫-r) • innerSL ℝ e) :=
      (Real.continuous_sin.comp (((innerSL ℝ e).continuous).sub continuous_const)).neg.smul continuous_const
    exact ((StrongDual.smulRightL ℝ (Plane d) (Plane d)).continuous.comp hc).clm_apply continuous_const

theorem wave_slope (e : Plane d) (r : ℝ) (v x : Plane d) :
    slope (oscillation e r) v x = Real.cos (⟪e,x⟫-r) * ⟪e,v⟫ :=
  real_inner_smul_left _ _ _

theorem wave_curvature (e : Plane d) (r : ℝ) (v x : Plane d) :
    curvature (oscillation e r) v x = -(⟪e,v⟫)^2 * (oscillation e r).u x := by
  change ⟪v,(-Real.sin (⟪e,x⟫-r)*⟪e,v⟫) • e⟫ =
    -(⟪e,v⟫)^2 * Real.sin (⟪e,x⟫-r)
  rw [real_inner_smul_right]
  rw [real_inner_comm e v]
  ring

def unitField (d : ℕ) : Field d where
  u := fun _ => 1
  grad := fun _ => 0
  Hess := fun _ => 0
  first x := by rw [map_zero]; exact hasFDerivAt_const _ _
  second _ := hasFDerivAt_const _ _
  smooth := continuous_const

#print axioms curvature_product
#print axioms wave_curvature

end NonLocalLib.Application.I6.Graded.Fifth
