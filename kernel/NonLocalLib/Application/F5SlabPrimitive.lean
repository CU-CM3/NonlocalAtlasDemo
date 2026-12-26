module

public import NonLocalLib.Application.F5SlabEdge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, integrating the radial profile for height variations
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

def planeHeight (e : X) (a : ℝ) (z : X) := a + ⟪e,z⟫

theorem plane_smooth (e : X) (a : ℝ) : ContDiff ℝ 2 (planeHeight e a) :=
  contDiff_const.add (contDiff_const.inner ℝ contDiff_id)

theorem plane_deriv (e y v : X) (a : ℝ) :
    fderiv ℝ (planeHeight e a) y v = ⟪e,v⟫ := by
  have h := (innerSL ℝ e).hasFDerivAt (x:=y)
  exact congrArg (fun L : X →L[ℝ] ℝ => L v) (h.const_add a).fderiv

def antiRoof (t : ℝ) := ∫ z in (1:ℝ)..t, roof z

theorem anti_deriv (t : ℝ) : HasDerivAt antiRoof (roof t) t :=
  primitive_at roof_smooth.continuous _ _

theorem anti_smooth : ContDiff ℝ 2 antiRoof := by
  refine (contDiff_succ_iff_deriv (n:=1)).mpr ⟨fun t => (anti_deriv _).differentiableAt,
    by simp,?_⟩
  rw [show deriv antiRoof = roof from funext fun t => (anti_deriv t).deriv]
  exact roof_smooth.of_le (by norm_num)

theorem anti_out (ht : 1 ≤ t) : antiRoof t = 0 := by
  have hh : EqOn roof (fun _ => (0:ℝ)) (uIcc 1 t) := by
    rw [uIcc_of_le ht]
    exact fun _ hu => roof_outer hu.1
  rw [antiRoof,intervalIntegral.integral_congr hh]
  simp

def antiradial (x : X) (r : ℝ) := (r^2/2) • (antiRoof ∘ rarg x r)

theorem antiradial_smooth (x : X) (r : ℝ) : ContDiff ℝ 2 (antiradial x r) :=
  contDiff_const.smul (anti_smooth.comp (rarg_smooth x r))

theorem antiradial_out (hr : 0 < r) (hy : y ∉ closedBall x r) :
    antiradial x r y = 0 := by
  rw [antiradial,Pi.smul_apply,Function.comp_apply,anti_out (rarg_large hr hy),smul_zero]

theorem antiradial_deriv (x y v : X) (hr : 0 < r) :
    fderiv ℝ (antiradial x r) y v = radial x r y * ⟪y-x,v⟫ := by
  have ht := anti_deriv (rarg x r y)
  have hc := (rarg_smooth x r).differentiable (by norm_num) y
  have hh := (ht.hasFDerivAt.comp y hc.hasFDerivAt).const_smul (r^2/2)
  rw [antiradial,hh.fderiv]
  change r^2/2 * (fderiv ℝ (rarg x r) y v * roof (rarg x r y)) = _
  rw [rarg_deriv,radial,Function.comp_apply]
  field_simp

#print axioms antiradial_deriv

end NonLocalLib.Application.F5.ClassicalArea
