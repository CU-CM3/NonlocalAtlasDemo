module
public import NonLocalLib.Application.P19Ray
public import NonLocalLib.Kernel.SpecialSections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Slicing, jumps and volume variation in every nonzero direction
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

variable {r : ℝ} {u : E → E} {ξ : E}
open NonLocalLib.Kernel.SliceLimit (jumps EssentialDerivAt)

def sectionBulk (h : Deformation k D u) (r : ℝ) (z : Screen e) :=
  stretchDensity r (h.bulk e ∘ point e z)

def sectionAtoms (h : Deformation k D u) (r : ℝ) (z : Screen e) :=
  rescale r (h.surfaceReading e ∘ point e z)

def Sections (h : Deformation k D u) (ξ e : E) (r : ℝ) : Prop :=
  (∀ᵐ z : Screen e ∂volume, SpecialLine (rayDomain D ξ z) (rayDomain h.carrier ξ z)
    (rayValue u ξ z) (sectionBulk h r z) (sectionAtoms h r z)) ∧
  Integrable (fun z : Screen e => lineVariation (rayDomain h.carrier ξ z)
    (sectionBulk h r z) (sectionAtoms h r z)) volume ∧
  (∀ᵐ z : Screen e ∂volume, ∀ᵐ t ∂volume.restrict (rayDomain D ξ z),
    EssentialDerivAt (rayValue u ξ z) ⟪h.strain (ray ξ z t) ξ,ξ⟫ t) ∧
  (∀ᵐ z : Screen e ∂volume,
    jumps (rayDomain D ξ z) (rayValue u ξ z) = rayDomain (visible h.carrier h.jump ξ) ξ z)

theorem ray_sections (h : Deformation k D u) (hd : finrank ℝ E = k+1)
    (he : ‖e‖ = 1) (hr : 0 < r) (hξ : ξ = r • e) :
    Sections h ξ e r := by
  subst ξ
  refine ⟨?_,?_,ray_density h hd he hr,ray_jumps h hd he hr⟩
  · filter_upwards [(h.project he).special hd he] with z hz
    rw [ray_preimage,ray_preimage,ray_value]
    exact hz.scale hr
  have hi := ((h.project he).variation hd he).const_mul r
  apply hi.congr
  filter_upwards [h.cover.covered.countable_lines hd he] with z hz
  rw [ray_preimage,sectionBulk,sectionAtoms,scale_variation hr hz.measurableSet]

-- claim: P19-t6-8@1
/-- The forward implication and the first two assertions after the
equivalence on p. 179. All nonzero velocities are included. The
perpendicular base uses their normalization, but t and the scalar
reading use the unnormalized vector. SBV is expressed by local
primitives with countable summable jumps. The converse from basis
directions to an ambient SBD representation is separate. -/
theorem all_directions (h : Deformation k D u) (hd : finrank ℝ E = k+1) (hξ : ξ ≠ 0) :
    Sections h ξ (‖ξ‖⁻¹ • ξ) ‖ξ‖ :=
  ray_sections h hd (normalized_norm hξ) (norm_pos_iff.mpr hξ)
    (smul_inv_smul₀ (norm_ne_zero_iff.mpr hξ) ξ).symm

#print axioms ray_sections
#print axioms all_directions

end NonLocalLib.Application.P19.IntegralGeometry
