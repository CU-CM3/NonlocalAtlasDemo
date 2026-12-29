module
public import NonLocalLib.Application.I6ClosedHessian
public import NonLocalLib.Application.I6GraphConstant
public import NonLocalLib.Application.I6StrongData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Exact content of the a priori Hessian estimate

The bound on the already strong graph is equivalent to closedness of the range. Density is a separate question even for symmetric coefficients.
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

theorem estimate_of_closed (hc : IsClosed (D.loads : Set (Lp ℝ 2 (baseVol T)))) :
    ∃ K > (0:ℝ), D.graphEstimate K := by
  obtain ⟨L,hL⟩ := D.continuous_hessian hc
  refine ⟨‖L‖^2 + 1,by positivity,fun x q hq => ?_⟩
  let v : D.loads := ⟨x,q,hq⟩
  have h : q = L v := unique_hessian hq (hL v)
  have hn := pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm v) 2
  rw [h]
  rw [mul_pow] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))

-- claim: I6-t5-3@1
/-- With a free positive constant, the Hessian part of (3.3) says exactly
that the subspace of data admitting strong solutions is closed. The
coefficient matrix need not be scalar. -/
theorem estimate_iff_closed (ha : 1 ≤ A) :
    (∃ K > (0:ℝ), D.graphEstimate K) ↔ IsClosed (D.loads : Set (Lp ℝ 2 (baseVol T))) :=
  ⟨fun ⟨_,_,he⟩ => D.closed_of_estimate ha he,D.estimate_of_closed⟩

theorem regular_iff (ha : 1 ≤ A) :
    (∀ x, B.inc.adjoint x ∈ D.strong) ↔
      (∃ K > (0:ℝ), D.graphEstimate K) ∧ D.completeTests := by
  rw [D.estimate_iff_closed ha,D.dual]
  constructor
  · intro h
    have he : (D.loads : Set (Lp ℝ 2 (baseVol T))) = univ := eq_univ_of_forall h
    rw [he]
    exact ⟨isClosed_univ,dense_univ⟩
  rintro ⟨hc,hd⟩ x
  have hx := hd x
  rw [hc.closure_eq] at hx
  exact hx

theorem lap_closed_iff [NeZero d] (ha : 1 ≤ A) (hs : D.scalarDiffusion) :
    (∃ K > (0:ℝ), D.graphEstimate K) ↔ IsClosed (lapStrongData T) := by
  obtain ⟨R⟩ := D.transport ha hs
  rw [D.estimate_iff_closed ha,← R.image_eq ha]
  constructor
  · exact fun hc => R.e.toHomeomorph.isClosedMap _ hc
  intro hc
  have h := hc.preimage R.e.continuous
  rwa [Set.preimage_image_eq _ R.e.injective] at h

#print axioms estimate_of_closed
#print axioms estimate_iff_closed
#print axioms regular_iff
#print axioms lap_closed_iff

end Form

end NonLocalLib.Application.I6.Graded.Fifth
