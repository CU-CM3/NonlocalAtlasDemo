module
public import NonLocalLib.Application.I6MatrixDivergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Every strong Dirichlet state has an L² right-hand side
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
namespace Form

variable (D : Form T B A) [CompleteSpace F]

/-- No geometric regularity of the region is needed for this direction.
The domain includes the zero Dirichlet condition. The reaction only
needs the boundedness already in the form. -/
theorem strong_load (ha : 1 ≤ A) (hm : D.regularMatrix) (v : F) (hv : v ∈ D.strong) :
    ∃ y : Lp ℝ 2 (baseVol T), B.inc.adjoint y = v := by
  obtain ⟨q,hq⟩ := hv
  obtain ⟨M⟩ := D.entries hm
  choose z hz using M.weighted_direction v
  have hi (i j : Fin d) : ∃ y, D.fluxLoad (z i j) y := by
    have hb : ∀ᵐ x ∂baseVol T, |M.a i j x| ≤ M.R₀ := by
      filter_upwards [ae_restrict_mem (compact_body T).measurableSet] with x hx
      exact M.bound i j x hx
    obtain ⟨y,hy,_⟩ := D.multiply_flux ha (D.row_load hq (frame d i) (frame d j))
      (M.lip i j) M.nn hb (hz i j)
    exact ⟨y,hy⟩
  choose y hy using hi
  refine ⟨(∑ i, ∑ j, y i j) + D.pot (B.inc v),?_⟩
  apply ext_inner_right ℝ
  intro w
  rw [B.inc.adjoint_inner_left,inner_add_left,M.mixed_form v w,M.contract v z hz w]
  simp only [sum_inner]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hy i j w

theorem strong_image (ha : 1 ≤ A) (hm : D.regularMatrix) :
    B.inc.adjoint '' (D.loads : Set (Lp ℝ 2 (baseVol T))) = D.strong := by
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  intro hv
  obtain ⟨x,rfl⟩ := D.strong_load ha hm v hv
  exact ⟨x,hv,rfl⟩

#print axioms strong_load
#print axioms strong_image

end Form

end NonLocalLib.Application.I6.Graded.Fifth
