module

public import NonLocalLib.Application.I6FifthConvexTrace
public import NonLocalLib.Application.I6FifthScalarBox
public import NonLocalLib.Application.I6FifthGridPatches
public import NonLocalLib.Application.I6FifthNodal
public import NonLocalLib.Application.I6FifthSign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control-space, shape and strong-domain realization on a rectangular mesh
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}

namespace Axes
variable (E : Axes d) (hx : E.region T)

include hx in
theorem convex : Convex ℝ (body T) := by
  intro x h₁ y h₂ a b ha hb hab
  rw [hx]
  intro i
  have he : E.angle i (a • x+b • y) = a • E.angle i x + b • E.angle i y := by
    simp only [angle,inner_add_right,real_inner_smul_right,smul_eq_mul]
    linarith only [congrArg (fun t => t * E.shift i) hab]
  rw [he]
  exact convex_Icc (0:ℝ) Real.pi (E.angles hx h₁ i) (E.angles hx h₂ i) ha hb hab

variable [Nonempty ι]

theorem centre (T : Board d h C N ι σ) : (interior (body T)).Nonempty := by
  let i : ι := Classical.arbitrary ι
  by_contra! he
  have hn : volume.real (piece T i) = 0 := by
    rw [measureReal_def,← Measure.restrict_apply_self,← baseVol_piece T i,baseVol_open,he]
    simp
  exact (T.K i).R.pos.ne' hn

def hub : Hub T := ⟨(centre T).choose,E.convex hx,(centre T).choose_spec⟩

variable [NeZero d] [CompleteSpace F]
    (P : Physical T A ρ) (D : Form T B A) (W : Shapes T)

def hats : Hats D := W.hats (E.hub hx).strips.choose_spec D P.factor

#print axioms hats

end Axes

end NonLocalLib.Application.I6.Graded.Fifth
