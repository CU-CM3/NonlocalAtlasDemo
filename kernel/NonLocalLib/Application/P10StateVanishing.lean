module

public import NonLocalLib.Application.P10StateAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear moments of the short bonds carry a vanishing prefactor
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {V U Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable {V' U' Z' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup U'] [NormedSpace ℝ U'] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']


variable {R : Bridge U V Z} {T : Bridge U' V' Z'} {D : Pairing R T}
    {e : ℕ → ℝ}

def Consistent.damped (A : Consistent R) (h : Tendsto e atTop (𝓝 0)) :
    Consistent R := by
  refine Consistent.small R (fun n => e n • A.micro n) ?_
  obtain ⟨c,hc⟩ := A.uniform
  refine squeeze_zero_norm (fun n => ?_) (show Tendsto (fun n => ‖e n‖ * c) atTop (𝓝 0) from
    by simpa only [norm_zero,zero_mul] using h.norm.mul_const c)
  rw [norm_norm,norm_smul]
  exact mul_le_mul_of_nonneg_left (hc n) (norm_nonneg _)

def Entry.damped (A : Entry D) (h : Tendsto e atTop (𝓝 0)) : Entry D where
  direct := A.direct.damped h
  dual := A.dual.damped h
  adjoint n u z := by
    change D.bulk (e n • A.direct.micro n u) z = D.bulk u (e n • A.dual.micro n z)
    rw [map_smul,map_smul,← A.adjoint]
    rfl

end NonLocalLib.Application.P10.Periodic.State
