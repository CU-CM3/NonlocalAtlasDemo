module
public import NonLocalLib.Application.I6InverseScale
public import NonLocalLib.Application.I6FifthTraceExact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · the inverse estimate on the continuous simplicial P₁ base
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth.SimplexGrid
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
open H7Continue Reference
open scoped Classical
open Inverse Metric
variable {d N M : ℕ} {h C A ρ s Y γ K L R A₀ : ℝ}
  {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
  (G : SimplexGrid d h C N ι σ) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {B : Base (Lp ℝ 2 (baseVol G.board)) F} {D : Form G.board B A} (U : Hats D)

omit [Fintype σ] in
theorem nodal_piecewise (j : σ) : Piecewise D 1 (U.hat j) := by
  intro i
  refine ⟨_,_,OnLines.affine ((G.S i).intercept G.boundary j)
    ((G.S i).gradientOrZero G.boundary j),?_⟩
  filter_upwards [U.basis i j,ae_restrict_mem (compact_piece G.board i).measurableSet]
    with x hx hm
  have he := hx.trans (G.shapes.local_eq i j x hm).symm
  exact ⟨congrArg Prod.fst he,smul_right_injective _ G.positive.ne' (congrArg Prod.snd he)⟩

omit [Fintype σ] in
theorem trial_polynomial : U.trial ≤ polynomialSpace D 1 := by
  rw [Hats.trial,Submodule.span_le]
  rintro _ ⟨j,rfl⟩
  exact G.nodal_piecewise U j

omit [Fintype σ] in
theorem smaller_ball (i : ι) : ∃ z, closedBall z (h/(1+C)) ⊆ piece G.board i := by
  obtain ⟨z,hz⟩ := (G.S i).radius
  have hc := zero_lt_one.trans_le (G.S i).large
  exact ⟨z,(closedBall_subset_closedBall
    (div_le_div_of_nonneg_left G.positive.le hc (le_add_of_nonneg_left zero_le_one))).trans hz⟩

include U in
theorem inverse (P : Physical G.board A₀ ρ) (ha : 1 ≤ A) (hl : h ≤ L) :
    B.Inverse G.space (coefficient d 1 A (1+C) L / h) := by
  rw [← G.trial_exact U]
  exact space_inverse P ha (add_pos_of_pos_of_nonneg one_pos G.bound) hl G.smaller_ball
    (G.trial_polynomial U)

#print axioms nodal_piecewise
#print axioms trial_polynomial
#print axioms smaller_ball
#print axioms inverse

end NonLocalLib.Application.I6.Graded.Fifth.SimplexGrid
