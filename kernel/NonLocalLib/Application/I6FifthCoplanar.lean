module

public import NonLocalLib.Application.I6FifthSlide
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bounded dual density evaluating all affine functions at any coplanar vertex
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d : ℕ}
namespace Sheet.Disk
variable {U : Sheet d} (D : Disk U)

variable (p : Plane d) (hp : U.level p = 0)

def density (x : Plane d) :=
  (1-(D.weight p)⁻¹) * D.normalized x + (D.weight p)⁻¹ * (D.shift p hp).normalized x

theorem density_cont : Continuous (D.density p hp) :=
  (continuous_const.mul D.normal_cont).add (continuous_const.mul (D.shift p hp).normal_cont)

theorem vanishes : U.supported (D.density p hp) := by
  intro x hx hn
  rw [density,normalized,normalized,D.supported x hx hn,(D.shift p hp).supported x hx hn]
  simp

theorem reproduce (r : ℝ) (g : Plane d) :
    U.select (D.density p hp) (planeField r g) = r+⟪g,p⟫ := by
  have he (x : Plane d) : D.density p hp x * (planeField r g).u x =
      (1-(D.weight p)⁻¹) * (D.normalized x * (planeField r g).u x) +
      (D.weight p)⁻¹ * ((D.shift p hp).normalized x * (planeField r g).u x) := by
    rw [density,add_mul,mul_assoc,mul_assoc]
  have hc : Continuous (planeField r g).u :=
    continuous_const.add (continuous_const.inner continuous_id)
  have hi (E : U.Disk) : Integrable (fun z => E.normalized z * (planeField r g).u z) U.face :=
    face_integrable U (E.normal_cont.mul hc)
  unfold select
  simp_rw [he]
  rw [integral_add ((hi D).const_mul _)
    ((hi (D.shift p hp)).const_mul _),
    integral_const_mul,integral_const_mul]
  change (1-(D.weight p)⁻¹) * U.select D.normalized (planeField r g) +
    (D.weight p)⁻¹ * U.select (D.shift p hp).normalized (planeField r g) = _
  rw [D.exact_center,(D.shift p hp).exact_center]
  change _ + _ * (r+⟪g,D.slide p⟫) = _
  rw [D.slide_eval]
  have h := (D.weight_pos p).ne'
  field_simp
  ring

/-- The vertex can lie on the edge of the face or outside the patch.
Two interior tent averages reproduce its value for affine functions. -/
def dualAt : U.Dual p where
  ψ := D.density p hp
  cont := D.density_cont p hp
  support := D.vanishes p hp
  affine := D.reproduce p hp

#print axioms dualAt

end Sheet.Disk

end NonLocalLib.Application.I6.Graded.Fifth
