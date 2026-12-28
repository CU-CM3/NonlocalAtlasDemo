module

public import NonLocalLib.Application.I6FifthAffineSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Sobolev hats belong to the physical piecewise affine space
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
open scoped Classical
namespace SimplexGrid
variable (R : SimplexGrid d h C N ι σ)
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol R.board)) F}
    {D : Form R.board B A} (L : Hats D)

theorem assemble_ae {p : Plane d → Prop}
    (hp : ∀ i, ∀ᵐ x ∂volume.restrict (piece R.board i), p x) :
    ∀ᵐ x ∂baseVol R.board, p x := by
  have hr (i : ι) : ∀ᵐ x ∂baseVol R.board, x ∈ piece R.board i → p x := by
    apply (ae_restrict_iff' (compact_piece R.board i).measurableSet).mp
    rw [baseVol_piece]
    exact hp i
  filter_upwards [ae_all_iff.mpr hr,ae_restrict_mem (compact_body R.board).measurableSet]
    with x hx hb
  obtain ⟨i,hi⟩ := Shapes.cell hb
  exact hx i hi

theorem basis_in (j : σ) : B.inc (L.hat j) ∈ R.space := by
  refine ⟨R.shapes.value j,(R.shapes.lipschitz j).continuous,
    fun _ hx => R.shapes.vanish j hx.2,?_,R.assemble_ae ?_⟩
  · intro i
    refine ⟨(R.S i).intercept R.boundary j,(R.S i).gradientOrZero R.boundary j,
      fun x hx => R.shapes.piece_eq i j hx⟩
  intro i
  filter_upwards [L.basis i j,ae_restrict_mem (compact_piece R.board i).measurableSet]
    with x he hx
  rw [R.shapes.piece_eq i j hx]
  exact congrArg Prod.fst (he.trans (R.shapes.local_eq i j x hx).symm)

theorem trial_in : L.trial.map B.inc.toLinearMap ≤ R.space := by
  rw [Submodule.map_le_iff_le_comap,Hats.trial,Submodule.span_le]
  rintro _ ⟨j,rfl⟩
  exact R.basis_in L j

#print axioms trial_in

end SimplexGrid

end NonLocalLib.Application.I6.Graded.Fifth
