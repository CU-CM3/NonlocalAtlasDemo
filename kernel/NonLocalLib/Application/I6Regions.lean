module

public import NonLocalLib.Application.I6DomainCriterion
public import NonLocalLib.Application.I6SimplexRange
public import NonLocalLib.Application.I6FifthBoxHub
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Three routes to the base estimates

For boxes and ordered simplices construct the required density. On an arbitrary Lipschitz base keep the dual-nullspace condition visible. All choices furnish the physical trace and interpolation inputs.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open Metric NonLocalLib.Kernel BoxFlux
open H7Continue Reference
open scoped NNReal ContDiff

variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}

namespace Axes.Chamber
variable {E : Axes d} (S : E.Chamber T)
include S in
theorem convex : Convex ℝ (body T) := by
  intro x hx y hy a b ha hb hab
  have h₁ := S.constraints hx
  have h₂ := S.constraints hy
  rw [S.domain]
  have he (i) : E.angle i (a • x+b • y) = a • E.angle i x + b • E.angle i y := by
    simp only [angle,inner_add_right,real_inner_smul_right,smul_eq_mul]
    linarith only [congrArg (fun t => t * E.shift i) hab]
  constructor
  · intro i
    rw [he]
    exact convex_Icc (0:ℝ) Real.pi (h₁.1 i) (h₂.1 i) ha hb hab
  intro i j hij
  change E.angle i _ ≤ E.angle j _
  rw [he,he,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h₁.2 hij) ha)
    (mul_le_mul_of_nonneg_left (h₂.2 hij) hb)

def hub [Nonempty ι] (S : E.Chamber T) : Hub T :=
  ⟨(Axes.centre T).choose,S.convex,(Axes.centre T).choose_spec⟩

end Axes.Chamber

variable {D : Form T B A} [CompleteSpace F]

/-- Geometric scope. The last case requires an independent check:
the annihilator of the strong loads is zero. -/
inductive Region (D : Form T B A) where
  | rectangle (E : Axes d) (domain : E.region T) (coeff : D.regularMatrix)
  | ordered (E : Axes d) (domain : E.Chamber T) (coeff : D.scalarDiffusion)
  | general (domain : LipschitzBase T) (dual : D.completeTests)

namespace Region
variable [NeZero d] [Nonempty ι] (R : Region D)

include R in
theorem construct (ha : 1 ≤ A) :
    (∃ τ : Measure (Plane d), IsFiniteMeasure τ ∧ ∃ L, Strips T τ L) ∧ D.completeTests := by
  cases R with
  | rectangle E e h =>
    exact ⟨⟨(E.hub e).surface,inferInstance,(E.hub e).strips⟩,D.dual.mpr (E.matrix_dense e D h ha)⟩
  | ordered E e h =>
    exact ⟨⟨e.hub.surface,inferInstance,e.hub.strips⟩,
      D.dual.mpr (e.loaded D e.hub.strips.choose_spec ha h)⟩
  | general g h => exact ⟨g.strips,h⟩

variable (ha : 1 ≤ A)
def surface := (R.construct ha).1.choose
instance finite : IsFiniteMeasure (R.surface ha) := (R.construct ha).1.choose_spec.1
def width := (R.construct ha).1.choose_spec.2.choose
theorem boundary : Strips T (R.surface ha) (R.width ha) :=
  (R.construct ha).1.choose_spec.2.choose_spec

def hats (W : Shapes T) := W.hats (R.boundary ha) D ha
def ordinary := (R.boundary ha).ordinary

include R ha in
theorem modes (he : Elliptic D) : ∀ i, B.mode i ∈ D.strong :=
  (D.no_missing_modes he).mp (R.construct ha).2

#print axioms modes

end Region

end NonLocalLib.Application.I6.Graded.Fifth
