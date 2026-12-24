module

public import NonLocalLib.Application.N20Mesh
import Mathlib.Tactic.Ring

/-! Symmetric V-cycle with pointwise Gauss–Seidel smoothing. -/

@[expose] public section
noncomputable section
open Real ContinuousLinearMap
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N20.XZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

variable [Nontrivial E] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {J : E →L[ℝ] H} {j : ℕ} {D S C I A : ℝ} {l : List (Block E)}

-- claim: N20-t5-3@2
/-- Theorem 5.3 under the nodal estimates. The number j counts
levels including the coarsest. The zero function records the absence
of a separate vertical term. There is no input bound on the XZ cost. -/
theorem points (hc : Constants D S C I A 0 0)
    (M : Grid J 0 D S C I A 0 0 0 l j) :
    ‖cycle l‖ ≤ 1 - 1/(1 + j * (2*D*(1+S)^2 + 2*D^2*I*A*(3*C)^2)) := by
  have h := multilevel (convertGrid hc M) hc.degree
  rw [show costFactor D (1+S) (energyFactor S C I A 0 0) =
      2*D*(1+S)^2 + 2*D^2*I*A*(3*C)^2 by unfold costFactor energyFactor; ring] at h
  exact h

#print axioms points
end NonLocalLib.Application.N20.XZ
