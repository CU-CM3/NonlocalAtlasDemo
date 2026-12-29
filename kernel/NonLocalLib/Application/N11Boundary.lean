module
public import NonLocalLib.Application.N11FluxFaces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N11 · Boundary-to-exterior identity with the inward normal
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical.Triangulation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing
open scoped ContDiff
variable {d : ℕ} {x y : Space d} {t : ℝ}
variable {ι : Type*} {C hmin h : ℝ} {φ : ι → Space d → ℝ}
    (m : Triangulation φ t C hmin h)
variable {σ : Type*} [Fintype σ] {P : ∀ i, Faces (m.T i) σ} (M : Interfaces P)
open Normal

variable [NeZero d]

-- claim: N11-t5@1
/-- Equation (3) for the polyhedral mesh. Each exterior face uses the
translated Euclidean volume of its affine span. Paired interior faces
cancel, including in the presence of surface-null edge ownership ties.
No divergence or exterior-weight identity is supplied as a hypothesis. -/
theorem boundary_flux (ht : 0 < t) (h₂ : t < 2) :
    ∀ᵐ x ∂volume.restrict m.body, m.flux M x =
      t * ∫ y in m.bodyᶜ, (dist x y ^ ((d:ℝ)+t))⁻¹ := by
  filter_upwards [m.choose_bump] with x hx
  obtain ⟨b,hb⟩ := hx
  have hi (i : Fin d) := (slope_integrable (dir_norm i) ht h₂ b).integrableOn (s:=m.bodyᶜ)
  symm
  rw [← integral_const_mul]
  calc
    _ = ∫ y in m.bodyᶜ, ∑ i, Normal.slope (dir i) t b y := by
      apply setIntegral_congr_fun m.body_measurable.compl
      exact fun y hy => (divergence t b (hb.1 y hy)).symm
    _ = ∑ i : Fin d, ∑ u ∈ M.outer, Interfaces.term P (dir i) (bare (dir i) t x) u := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      exact Finset.sum_congr rfl fun i _ => m.exterior_faces M ht h₂ hb (dir_norm i)
    _ = m.flux M x := by
      rw [Finset.sum_comm,flux]
      exact Finset.sum_congr rfl fun u _ => m.normal_sum hb u

#print axioms boundary_flux

end NonLocalLib.Application.N11.Critical.Triangulation
