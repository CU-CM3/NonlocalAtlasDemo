module

public import NonLocalLib.Application.S12InterpolationTrialLinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Homogeneity of the two-projection collocation operator

The scalar is passed through the RK stencil and through
each row of the two integral blocks. The argument does
not interchange two infinite bond integrals.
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

theorem project_smul (m : Mesh h Hmax) (u : ScalarMap ι) (r : ℝ) :
    RK h (r • u) = r • RK h u := by
  rw [← tensor_RK m.pos,← tensor_RK m.pos]
  have e (v : ScalarMap ι) : r • v = fun y => v y*r := by
    funext y
    simp [mul_comm]
  rw [e,e,tensor_scale]

omit [DecidableEq ι] [Fintype ι] in
theorem grad_smul (ν : Measure (ι → ℝ)) (i : ι) (u : ScalarMap ι) (r : ℝ) :
    gradOp ν i (r • u) = r • gradOp ν i u := by
  funext x
  rw [gradOp,Pi.smul_apply,smul_eq_mul,gradOp,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  simp only [gradRow,inc,Pi.smul_apply,smul_eq_mul]
  ring

omit [DecidableEq ι] in
theorem pair_smul (ν : Measure (ι → ℝ)) (i j : ι) (u : ScalarMap ι) (r : ℝ) :
    pairOp ν i j (r • u) = r • pairOp ν i j u := by
  funext x
  rw [pairOp,Pi.smul_apply,smul_eq_mul,pairOp,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  simp only [pairRow,Pi.smul_apply,smul_eq_mul]
  ring

theorem div_smul (m : Mesh h Hmax) (ν : Measure (ι → ℝ)) (U : Displacement ι) (r : ℝ) :
    divergence ν (project h (r • U)) = r • divergence ν (project h U) := by
  funext x
  simp only [divergence,project,Pi.smul_apply,project_smul m,grad_smul,
    smul_eq_mul,Finset.mul_sum]

theorem projected_smul (m : Mesh h Hmax) (ν : Measure (ι → ℝ))
    (U : Displacement ι) (α β r : ℝ) :
    projectedOp ν h α β (r • U) = r • projectedOp ν h α β U := by
  funext i x
  have e : bonds ν (project h (r • U)) i x = r*bonds ν (project h U) i x := by
    simp only [bonds,project,Pi.smul_apply,project_smul m,pair_smul,
      smul_eq_mul,Finset.mul_sum]
  simp only [projectedOp,e,div_smul m,project_smul m,grad_smul,Pi.smul_apply,smul_eq_mul]
  ring

#print axioms projected_smul

end NonLocalLib.Application.S12.Interpolation
