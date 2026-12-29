module
public import NonLocalLib.Application.I6MatrixEquivalence
public import NonLocalLib.Application.I6FifthState
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · The Ritz estimate on the closed range alone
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
namespace Hats

open Coordinates
variable [Fintype σ] [CompleteSpace F] {D : Form T B A} (L : Hats D)

/-- On data known to have a strong representative there is no
contribution from the orthogonal complement. -/
theorem regular_residual (P : Fifth.Physical T A ρ) (hh : h ≤ A)
    (hp : BoundaryPicks T) (he : Elliptic D)
    {x : Lp ℝ 2 (baseVol T)} (hx : x ∈ D.loads) :
    ‖Base.residual L.trial (B.inc.adjoint x)‖ ≤
      linearSize (costFactor A) C d N * h * ‖x‖ := by
  let a := costFactor A
  have hn : 0 ≤ a := (L.coordinates P hh).factor
  have hs := Board.shape_nonneg d T.bound N
  have hr := T.positive
  apply le_of_sq_le_sq _ (mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) hr.le) (norm_nonneg _))
  change ‖B.inc.adjoint x - L.trial.starProjection (B.inc.adjoint x)‖^2 ≤
    (linearSize a C d N * h * ‖x‖)^2
  rw [mul_pow,mul_pow,linearSize,Real.sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  apply remove_eps (c := 2*a*(h^2 + a*h^4*(4*C^4*Fintype.card ι*ρ + Board.shapeFactor d C N)))
  intro δ hd
  obtain ⟨f,hu,hf,hb⟩ := L.regular_core P hh hp he (B.inc.adjoint x) hx x
    (fun w => B.inc.adjoint_inner_left w x) δ hd
  refine ((L.coordinates P hh).lift_sq hd hu hf hb).trans_eq ?_
  unfold a
  ring

omit [CompleteSpace F] in
theorem residual_mono {U : Submodule ℝ F} [U.HasOrthogonalProjection]
    (hs : L.trial ≤ U) (v : F) :
    ‖Base.residual U v‖ ≤ ‖Base.residual L.trial v‖ :=
  Base.residual_le v (hs (L.trial.starProjection_apply_mem v))

#print axioms regular_residual
#print axioms residual_mono

end Hats

end NonLocalLib.Application.I6.Graded.Fifth
