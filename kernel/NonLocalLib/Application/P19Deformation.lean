module
public import NonLocalLib.Kernel.LineJumps
public import NonLocalLib.Kernel.ChartSelection
public import NonLocalLib.Kernel.SurfaceSigns
public import NonLocalLib.Application.P19JumpArea
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Jump definition and the distributional representation of special bounded deformation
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

variable {u : E → E}

def half (x n : E) (r : ℝ) := ball x r ∩ {y | 0 < ⟪n,y-x⟫}

def traceAt (u : E → E) (x n c : E) : Prop :=
  Tendsto (fun r => (∫ y in half x n r, ‖u y - c‖) / volume.real (ball x r))
    (𝓝[>] (0:ℝ)) (𝓝 0)

/-- Interior jumps by the one-sided Lebesgue limits in (5.3). -/
def jumpSet (D : Set E) (u : E → E) :=
  {x ∈ D | ∃ n p m : E, ‖n‖ = 1 ∧ p ≠ m ∧ traceAt u x n p ∧ traceAt u x (-n) m}

/-- The structural description of SBD used on pp. 158–159. The surface
carrier is a Borel representative up to a null set, with the sign of
both the normal and the trace difference chosen together on each chart.
The last field tests the distributional symmetric derivative against
a scalar test times e ⊗ e. There is no Cantor part. No slice properties,
bound on jump area, or higher integrability of the strain are required. -/
structure Deformation (k : ℕ) (D : Set E) (u : E → E) where
  domain : IsOpen D
  integrable : IntegrableOn u D
  strain : E → E →L[ℝ] E
  density : IntegrableOn strain D
  carrier : Set E
  normal : E → E
  jump : E → E
  inside : carrier ⊆ D
  cover : Oriented k carrier normal
  represents : carrier =ᵐ[surface k E] jumpSet D u
  measurable : Measurable jump
  traces : ∀ x ∈ carrier, ∃ p m : E, p ≠ m ∧ traceAt u x (normal x) p ∧
    traceAt u x (-normal x) m ∧ jump x = p - m
  finite : IntegrableOn jump carrier (surface k E)
  weak : ∀ e : E, ‖e‖ = 1 → ∀ φ : E → ℝ,
    ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ D →
    -(∫ x in D, ⟪u x,e⟫ * fderiv ℝ φ x e) =
      (∫ x in D, ⟪strain x e,e⟫ * φ x) +
      ∫ x in carrier, ⟪jump x,e⟫ * ⟪normal x,e⟫ * φ x ∂surface k E

/-- The deformation class in the representation (5.3)–(5.5). -/
def SBD (k : ℕ) (D : Set E) (u : E → E) := Nonempty (Deformation k D u)

/-- Restriction to the interior chord. In particular the endpoints of
an open component are excluded. -/
def displacementJumps (D : Set E) (u : E → E) : Families E :=
  fun v z => NonLocalLib.Kernel.SliceLimit.jumps (chord D v.val z)
    (fun t => ⟪u (point v.val z t),v.val⟫)

theorem Deformation.nonzero (h : Deformation k D u) (x : E) (hx : x ∈ h.carrier) :
    h.jump x ≠ 0 := by
  obtain ⟨p,m,hpm,_,_,he⟩ := h.traces x hx
  rw [he]
  exact sub_ne_zero.mpr hpm

theorem Deformation.unit (h : Deformation k D u) :
    ∀ᵐ x ∂(surface k E).restrict h.carrier, ‖h.normal x‖ = 1 :=
  h.cover.unit_ae

#print axioms Deformation.nonzero
#print axioms Deformation.unit

end NonLocalLib.Application.P19.IntegralGeometry
