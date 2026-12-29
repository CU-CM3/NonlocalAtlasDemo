module
public import NonLocalLib.Application.I6InverseTensor
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · isoparametric bottom cells and the reference gradient
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth.Inverse
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
open H7Continue Reference
variable {d N M : ℕ} {h C A ρ s Y γ K L R : ℝ}
  {ι σ : Type*} [Fintype ι] [DecidableEq ι] {T : Board d h C N ι σ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {B : Base (Lp ℝ 2 (baseVol T)) F}

open NonLocalLib.Kernel.PolynomialSample Metric
variable {k l : ℕ} {f w : Plane d → ℝ} {g q : Plane d → Plane d}

variable {Ω : Set (Plane d)} {a : ℝ}

/-- A reference cell and a regular map onto the physical cell. Here a
is the inverse-estimate length. The comparison uses an inradius r, a
minimum stretch b for the transpose, and Jacobian bounds lo and hi. -/
structure MapCell (Ω : Set (Plane d)) (a : ℝ) where
  K : Reference.Region d
  φ : Plane d → Plane d
  jac : Plane d → Plane d →L[ℝ] Plane d
  inj : InjOn φ K.cell
  onto : φ '' K.cell = Ω
  diff : ∀ x ∈ K.cell, HasFDerivWithinAt φ (jac x) K.cell x
  z : Plane d
  r : ℝ
  rad : 0 < r
  inside : closedBall z r ⊆ K.cell
  lo : ℝ
  hi : ℝ
  b : ℝ
  pos : 0 < lo
  stretch : 0 ≤ b
  bounds : ∀ x ∈ K.cell, |(jac x).det| ∈ Icc lo hi
  regular : ∀ x ∈ K.cell, ∀ v, b * ‖v‖ ≤ ‖(jac x).adjoint v‖
  scale : a^2 * hi ≤ lo * r^2 * b^2

namespace MapCell
variable (m : MapCell Ω a)

theorem unique : UniqueDiffOn ℝ m.K.cell := by
  apply uniqueDiffOn_convex m.K.convex
  exact ⟨m.z,mem_interior_iff_mem_nhds.mpr (mem_of_superset
    (closedBall_mem_nhds m.z m.rad) m.inside)⟩

/-- Differentiating the equality of values on a single closed cell suffices.
The physical shape can be non-polynomial away from this cell. -/
theorem transpose {p t : First d} (he : EqOn (p.u ∘ m.φ) t.u m.K.cell)
    {x : Plane d} (hx : x ∈ m.K.cell) :
    (m.jac x).adjoint (p.grad (m.φ x)) = t.grad x := by
  have ha := (p.derivative (m.φ x)).comp_hasFDerivWithinAt x (m.diff x hx)
  have hb := (t.derivative x).hasFDerivWithinAt.congr he (he hx)
  have hc := (m.unique x hx).eq ha hb
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact DFunLike.congr_fun hc v

/-- Geometric distortion bound, uniform over the reference cell. -/
theorem distortion {x : Plane d} (hx : x ∈ m.K.cell) (v : Plane d) :
    a^2 * (|(m.jac x).det| * ‖v‖^2) ≤ m.lo * m.r^2 * ‖(m.jac x).adjoint v‖^2 := by
  rw [← mul_assoc]
  have hb := (mul_le_mul_of_nonneg_left (m.bounds x hx).2 (sq_nonneg a)).trans m.scale
  refine (mul_le_mul_of_nonneg_right hb (sq_nonneg ‖v‖)).trans ?_
  rw [mul_assoc (m.lo*m.r^2),← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg m.stretch (norm_nonneg _)) (m.regular x hx v) 2)
    (mul_nonneg m.pos.le (sq_nonneg _))

end MapCell

#print axioms MapCell.unique
#print axioms MapCell.transpose
#print axioms MapCell.distortion

end NonLocalLib.Application.I6.Graded.Fifth.Inverse
