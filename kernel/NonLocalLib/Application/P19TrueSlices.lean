module
public import NonLocalLib.Application.P19DeformationTest
public import NonLocalLib.Kernel.LocalJumps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · The slice jump correspondence from the symmetric derivative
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

theorem Deformation.projected_set (h : Deformation k D u) (e : E) :
    {x ∈ h.carrier | h.surfaceReading e x ≠ 0} = visible h.carrier h.jump e := by
  ext x
  exact and_congr_right fun _ => sign_nonzero _ _ _ _

theorem Deformation.inside_jumps (h : Deformation k D u) (v : Directions E) (z : Screen v.val) :
    displacementJumps D u v z = NonLocalLib.Kernel.SliceLimit.jumps (chord D v.val z)
      (reading D u v.val ∘ point v.val z) := by
  have ho := h.domain.preimage (isometry_point (mem_sphere_zero_iff_norm.mp v.property) z).continuous
  apply local_jumps ho
  intro t ht
  exact (indicator_of_mem (show point v.val z t ∈ D from ht) (fun x => ⟪u x,v.val⟫)).symm

-- claim: P19-t6-8@1
/-- Jump-set part of Theorem 6.8, p. 179, in unit directions. The
left side is defined by essential one-sided limits of the scalar
restriction. No slice identity is supplied to the proof. -/
theorem slice_jump_set (h : Deformation k D u) (hd : finrank ℝ E = k+1) (v : Directions E) :
    ∀ᵐ z : Screen v.val ∂volume, displacementJumps D u v z =
      chord (visible h.carrier h.jump v.val) v.val z := by
  have he := mem_sphere_zero_iff_norm.mp v.property
  have ha := (h.project he).jumps_on_lines hd he
  rw [h.projected_set] at ha
  filter_upwards [ha] with z hz
  exact (h.inside_jumps v z).trans hz

theorem Deformation.geometry (h : Deformation k D u) (hd : finrank ℝ E = k+1) :
    SliceGeometry k D h.carrier h.jump (displacementJumps D u) :=
  ⟨h.domain,h.inside,h.cover.covered,h.measurable,h.nonzero,
    fun v => (slice_jump_set h hd v).mono fun _ hz _ => hz⟩

-- claim: P19-t6-10@1
/-- Theorem 6.10, pp. 179–181. In the structural SBD representation
(5.3)–(5.5), average the actual one-dimensional jump counts of u on
the interior chords, for any Borel set B. The normalization uses
Hausdorff measure on the unit sphere, also for infinite jump area. -/
theorem integral_geometric_measure (hd : finrank ℝ E = k+1) (hk : 0 < k)
    (hu : SBD k D u) (B : Set E) (hB : MeasurableSet B) :
    jumpMeasure k D B (displacementJumps D u) = surface k E (B ∩ jumpSet D u) := by
  obtain ⟨h⟩ := hu
  rw [jump_area (h.geometry hd) hd hk hB]
  apply measure_congr
  filter_upwards [h.represents] with x hx
  exact and_congr Iff.rfl hx

#print axioms Deformation.projected_set
#print axioms Deformation.inside_jumps
#print axioms slice_jump_set
#print axioms Deformation.geometry
#print axioms integral_geometric_measure

end NonLocalLib.Application.P19.IntegralGeometry
