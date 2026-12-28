module

public import NonLocalLib.Application.I6FifthControl
public import NonLocalLib.Application.I6FifthState
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cell means and admissibility on a physical partition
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

open NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational
namespace Physical
variable (P : Physical T A ρ)
include P

theorem closed : IsClosed (controls T : Set (Lp ℝ 2 (baseVol T))) := by
  let _ : FiniteDimensional ℝ (controls T) := Cylinder.cell_finite P.partition.controls
  exact Submodule.isClosed_of_finiteDimensional _

theorem normal_projection [(controls T).HasOrthogonalProjection] (u : Lp ℝ 2 (baseVol T)) :
    (controls T).starProjection u = step T (fun i => (T.K i).R.avg u) := by
  obtain ⟨a,ha⟩ := P.step_onto _ ((controls T).starProjection_apply_mem u)
  have he (i : ι) : a i = (T.K i).R.avg u := by
    have h : (∫ x in piece T i, (controls T).starProjection u x ∂baseVol T) =
        ∫ x in piece T i, u x ∂baseVol T := P.partition.controls.mean u i
    rw [← ha,integral_congr_ae (P.step_piece a i),baseVol_piece,setIntegral_const,smul_eq_mul,
      ← average_recover] at h
    exact mul_left_cancel₀ (show volume.real (piece T i) ≠ 0 from (T.K i).R.pos.ne') h
  exact ha.symm.trans (congrArg (step T) (funext he))

-- claim: I6-t5-16@1
/-- On the closed physical P₀ space the projection is the array of
cell averages. Admissibility is derived for inputs in the box, as
needed in the first step of Theorem 5.16. -/
theorem admissible_means {a b : ℝ} (u : Lp ℝ 2 (baseVol T))
    (hu : u ∈ box (baseVol T) a b) :
    (∀ i, (T.K i).R.avg u ∈ Icc a b) ∧
      step T (fun i => (T.K i).R.avg u) ∈ discreteBox T a b := by
  let _ : FiniteDimensional ℝ (controls T) := Cylinder.cell_finite P.partition.controls
  have h : (controls T).starProjection u ∈ box (baseVol T) a b :=
    P.partition.controls.project hu
  rw [P.normal_projection u] at h
  exact ⟨(P.step_box _).mp h,h,P.step_mem _⟩

#print axioms normal_projection
#print axioms admissible_means

end Physical

end NonLocalLib.Application.I6.Graded.Fifth
