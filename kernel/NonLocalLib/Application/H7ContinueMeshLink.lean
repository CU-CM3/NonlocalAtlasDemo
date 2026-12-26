module

public import NonLocalLib.Application.H7ContinueMeshTrial
public import NonLocalLib.Application.H7ContinueMeshAscoli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Polygonal P1 spaces satisfy the elliptic hypotheses
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {κ h C t r : ℝ}

variable {R : Polytope d}
  {H E G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {S : H →L[ℝ] H} {ι : E →ₗᵢ[ℝ] H} {grad : H → G} {A : E →ₗ[ℝ] E}
  {P J : H →ₗ[ℝ] E}

  {j : G →L[ℝ] H} {F : BoundedContinuousFunction (↥R.body) ℝ →L[ℝ] H}

variable {Z : EnergySpace R j} [CompleteSpace H] [CompleteSpace G] [FiniteDimensional ℝ E]

def Trial.piecewise (L : Trial Z ι A κ h) :
    P1 Z.realize ι A (projection ι) L.riesz κ h where
  shape := L.shape
  size := L.size
  mesh := L.mesh
  localBasis := L.localBasis
  conforming z := ⟨L.incl z,L.conforming z⟩
  energy f z := by
    rw [L.energy_incl]
    exact L.energy f z
  stiffness := L.galerkin
  project := projection_eq
  inverse := L.inverse

theorem Trial.model (L : Trial Z ι A κ h) (hd₀ : 0 < d) (hd : d ≤ 3) :
    Conforming (poisson j) ι (Function.invFun j) A (projection ι) L.riesz (shapeCost d κ) h :=
  ⟨Z.realize.compact hd₀ hd,Z.realize.injective,Z.realize.inverse,L.piecewise.test,
    L.galerkin,projection_eq,L.inverse,shape_nonneg _ L.shape,L.size,
    fun x => ⟨L.riesz x,L.piecewise.energy_bound hd x⟩⟩

#print axioms Trial.model

end NonLocalLib.Application.H7Continue
