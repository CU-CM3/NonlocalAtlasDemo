module
public import NonLocalLib.Application.P19TrueSlices
public import NonLocalLib.Kernel.SectionGradient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · The regular derivative in the presence of countably many crack crossings
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
variable {k : ℕ} {D B J : Set E} {b : E → E}

open NonLocalLib.Kernel.SliceLimit (EssentialDerivAt)
variable {u : E → E}

theorem Deformation.vol_int (h : Deformation k D u) (e : E) :
    IntegrableOn (fun x => ⟪h.strain x e,e⟫) D :=
  (Integrable.apply_continuousLinearMap h.density e).inner_const e

-- claim: P19-t6-8@1
/-- First assertion following the equivalence on p. 179 for unit e.
Neither square integrability of the strain nor a finite number of
crack crossings on a line is an input. -/
theorem slice_derivative (h : Deformation k D u) (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1) :
    ∀ᵐ z : Screen e ∂volume, ∀ᵐ t ∂volume.restrict (chord D e z),
      EssentialDerivAt (fun s => ⟪u (point e z s),e⟫) ⟪h.strain (point e z t) e,e⟫ t := by
  filter_upwards [(h.project he).interior_gradient hd he] with z hz
  filter_upwards [hz,ae_restrict_mem (h.domain.preimage
    (isometry_point he z).continuous).measurableSet] with t ht ha
  unfold Deformation.bulk at ht
  rw [indicator_of_mem (show point e z t ∈ D from ha)] at ht
  exact ht

#print axioms Deformation.vol_int
#print axioms slice_derivative

end NonLocalLib.Application.P19.IntegralGeometry
