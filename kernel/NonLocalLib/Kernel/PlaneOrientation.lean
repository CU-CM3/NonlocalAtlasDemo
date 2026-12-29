module
public import NonLocalLib.Kernel.PlanarFlux
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orientation reversal and cancellation at an interface
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
variable {n : E} {a : ℝ} {J : Set E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem reverse_hit (e n : E) (a : ℝ) :
    crossing e (-n) (-a) = crossing e n a := by
  funext z
  rw [crossing,crossing,hit,hit,inner_neg_left,inner_neg_left,
    ← neg_sub',neg_div_neg_eq]

theorem reverse_area (hn : ‖n‖ = 1) (a : ℝ) :
    area (-n) (-a) = area n a := by
  have h : ⟪n,n⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hn,one_pow]
  have hh : ⟪-n,n⟫ = -1 := by rw [inner_neg_left,h]
  have h' : ‖-n‖ = 1 := by rw [norm_neg,hn]
  have a₁ := projected_measure hn hn (by rw [h]; norm_num) a
  have a₂ := projected_measure h' hn (by rw [hh]; norm_num) (-a)
  rw [reverse_hit,a₁,h,hh] at a₂
  simpa using a₂.symm

/-- Integrating a scalar field against the signed directional
component of the unit normal is unchanged by the choice of edge
ownership up to surface-null sets. -/
theorem opposite (hn : ‖n‖ = 1) (a : ℝ) (e : E) (f : E → ℝ) {J' : Set E}
    (h : J =ᵐ[area n a] J') :
    ⟪-n,e⟫ * (∫ x in J', f x ∂area (-n) (-a)) =
      -(⟪n,e⟫ * ∫ x in J, f x ∂area n a) := by
  rw [reverse_area hn,inner_neg_left,neg_mul,setIntegral_congr_set h]

#print axioms reverse_hit
#print axioms reverse_area
#print axioms opposite

end NonLocalLib.Kernel.Slicing
