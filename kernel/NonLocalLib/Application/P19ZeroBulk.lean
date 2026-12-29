module
public import NonLocalLib.Application.P19OpenCut
public import NonLocalLib.Kernel.LocalSquare
public import NonLocalLib.Application.P19SliceGradient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · No elastic cost on an exterior zero level set
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {d k : ℕ} {D U O : Set (Body d)} {w u : Body d → Body d}
variable {q e : Body d} {W f : ℝ → ℝ} {K a β M ε : ℝ} {δ : ℕ → ℝ}
open NonLocalLib.Application.P19.BoundedDeformation NonLocalLib.Application.P19
variable {x u₀ v₀ : SliceField U (Body d)}
open NonLocalLib.Kernel

/-- Even on a boundary of positive volume, the essential derivative
vanishes almost everywhere on the zero level of every section. -/
theorem Deformation.zero_bulk (s : Deformation k O w) (hd : d = k+1)
    (he : ‖e‖ = 1) (hU : IsOpen U) (hi : U ⊆ O)
    (hz : ∀ x ∉ U, w x = 0) :
    bulkMass O (fun x => ⟪s.strain x e,e⟫) =
      bulkMass U (fun x => ⟪s.strain x e,e⟫) := by
  refine local_square (u := fun x => ⟪w x,e⟫) he hU s.domain hi
    (fun x hx => by rw [hz _ hx,inner_zero_left]) (s.vol_int e) ?_
  exact slice_derivative s (by simpa using hd) he

#print axioms Deformation.zero_bulk

end NonLocalLib.Application.P19.IntegralGeometry
