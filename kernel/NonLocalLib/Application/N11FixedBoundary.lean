module

public import NonLocalLib.Application.N11CornerMatrix
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — boundary assembly on a fixed polygon

The exterior integral uses the three complete sides of the unit
triangle. Only the basis inside the domain changes with refinement.
The same exterior flux therefore works for all the triangulations.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical.Refined

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Corner Triangulation

variable {ι : Type*} [Fintype ι] {s : ℝ} {φ : ι → Plane → ℝ}
variable {C hmin h : ℝ}

/-- Geometric boundary flux computed with one closed cell for the
domain. This does not introduce artificial faces from a refined mesh. -/
def outerFlux (ht : 2*s < 1) :=
  (Graded.mesh 0 ht).geometricFlux (Graded.links 0 ht)

theorem exterior_formula (hp : 0 < s) (ht : 2*s < 1) :
    ∀ᵐ x ∂volume.restrict (tile .tip 1), outerFlux ht x =
      (2*s) * ∫ y in (tile .tip 1)ᶜ, (dist x y ^ (((2:ℕ):ℝ)+2*s))⁻¹ := by
  have h := (Graded.mesh 0 ht).boundary_flux (Graded.links 0 ht).interfaces
    (by positivity) (by linarith)
  rw [Graded.domain] at h
  filter_upwards [h] with x hx
  exact ((Graded.mesh 0 ht).geometric_eq (Graded.links 0 ht) x).trans hx

def physicalEntry (ht : 2*s < 1) (φ : ι → Plane → ℝ) (i j : ι) :=
  normalizer 2 s / 2 * (∫ x in tile .tip 1, ∫ y in tile .tip 1,
    mixed (2*s) (φ i) (φ j) (x,y)) +
  normalizer 2 s / (2*s) * ∫ x in tile .tip 1, φ i x * φ j x * outerFlux ht x

theorem entry_formula (hp : 0 < s) (ht : 2*s < 1)
    (M : Triangulation φ (2*s) C hmin h) (he : M.body = tile .tip 1) (i j : ι) :
    entry (2*s) (normalizer 2 s/2) φ i j = physicalEntry ht φ i j := by
  have ho (k : ι) (p : Plane) (h : p ∉ tile .tip 1) : φ k p = 0 :=
    M.outside _ _ (show p ∉ M.body by rwa [he])
  have e := boundary_reduction (c:=normalizer 2 s/2)
    (tile_closed .tip 1).measurableSet hp (ho i) (ho j)
    (M.finite_mixed hp (by linarith) i j) (outerFlux ht) (exterior_formula hp ht)
  rw [entry,e,physicalEntry]
  ring

def leftMatrix (t c : ℝ) (φ : ι → Plane → ℝ) : Module.End ℝ (Coeff ι) :=
  (inverseRoot t c φ).comp ((inverseRoot t c φ).comp (stiffness t c φ))

theorem left_spectrum {t c : ℝ} (hi : ∀ i, 0 < entry t c φ i i) :
    spectrum ℝ (leftMatrix t c φ) = spectrum ℝ (symmetricStiffness t c φ) := by
  have hu : IsUnit (inverseRoot t c φ) := by
    rw [LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    ext i
    have hz := congrArg (fun a : Coeff ι => a i) hv
    change v i / Real.sqrt (entry t c φ i i) = 0 at hz
    exact (div_eq_zero_iff.mp hz).resolve_right (Real.sqrt_pos.mpr (hi i)).ne'
  let U := hu.unit
  have he : leftMatrix t c φ = (U : Module.End ℝ (Coeff ι)) * symmetricStiffness t c φ *
      (↑U⁻¹ : Module.End ℝ (Coeff ι)) := by
    change (U : Module.End ℝ (Coeff ι)) * (↑U * stiffness t c φ) =
      ↑U * (↑U * (stiffness t c φ * ↑U)) * (↑U⁻¹ : Module.End ℝ (Coeff ι))
    simp only [mul_assoc,Units.mul_inv,mul_one]
  rw [he,spectrum.units_conjugate]

theorem assembled_rows (hp : 0 < s) (ht : 2*s < 1)
    (M : Triangulation φ (2*s) C hmin h) (he : M.body = tile .tip 1)
    (v : Coeff ι) (i : ι) :
    (stiffness (2*s) (normalizer 2 s/2) φ v i = ∑ j, physicalEntry ht φ i j * v j) ∧
    (leftMatrix (2*s) (normalizer 2 s/2) φ v i =
      (∑ j, physicalEntry ht φ i j * v j) / physicalEntry ht φ i i) := by
  have hc := half_pos (normalizer_pos (d:=2) hp (by linarith))
  have hi := M.mesh.entries_positive (by positivity) (by norm_num; linarith) (by linarith) hc i
  simp_rw [← entry_formula hp ht M he]
  refine ⟨rfl,?_⟩
  change ((∑ j, entry (2*s) (normalizer 2 s/2) φ i j * v j) /
    √(entry (2*s) (normalizer 2 s/2) φ i i)) / √(entry (2*s) (normalizer 2 s/2) φ i i) = _
  rw [div_div,← sq,Real.sq_sqrt hi.le]

#print axioms exterior_formula
#print axioms assembled_rows
#print axioms left_spectrum

end NonLocalLib.Application.N11.Critical.Refined
