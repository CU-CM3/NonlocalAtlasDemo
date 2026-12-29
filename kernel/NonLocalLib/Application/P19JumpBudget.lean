module
public import NonLocalLib.Application.P19TrueSlices
public import NonLocalLib.Kernel.SurfaceBudget
public import NonLocalLib.Application.P19Slicing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Jump term of the physical lower bound
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit Module
open NonLocalLib.Application.P19Slicing
variable {d k : ℕ} {q : Body d} {C K a β : ℝ} {W : ℝ → ℝ} {c : ℝ≥0∞}
variable {D : Set (Body d)} {u : Body d → Body d}

theorem Deformation.sections (h : Deformation k D u) (hd : d = k+1)
    (C : ℝ) (W : ℝ → ℝ) [SFinite (bondMeasure d C W)] (hq : ‖q‖ = 1) :
    sectionsMatch (longitudinal hq) D h.carrier u q (bondMeasure d C W) := by
  have he : finrank ℝ (Body d) = k+1 := (finrank_euclideanSpace_fin ..).trans hd
  filter_upwards [h.cover.covered.seen hd C W hq h.measurable h.nonzero] with ξ hξ
  let v : Directions (Body d) := ⟨direction q ξ,mem_sphere_zero_iff_norm.mpr (dir_unit hq ξ)⟩
  unfold sameLines at hξ
  filter_upwards [slice_jump_set h he v,hξ] with z hz ha
  exact hz.trans ha

theorem Deformation.area_eq (h : Deformation k D u) :
    surface k (Body d) h.carrier = surface k (Body d) (jumpSet D u) := measure_congr h.represents

-- claim: P19-t6-4@1
/-- Jump part of (6.149) in the lower bound. Given SBD membership
and the two line outputs of integrated_lines, the coefficient in
(5.8) follows for the actual jump set. This step does not infer SBD
membership of the limit or estimate the bulk term. -/
theorem lower_surface (h : SBD k D u) (hd : d = k+1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (hj : Measurable W) (hp : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ W t)
    (hW : ∀ t ∈ Ico (0:ℝ) 1, W t ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ β)
    (hs : ∀ᵐ p ∂lineMeasure (bondMeasure d (normalization d) W) (direction q),
      FiniteSBV (windowSet D (direction q) p) ((longitudinal hq).sectionAt (direction q) u p))
    (hu : UpperBound (lineMeasure (bondMeasure d (normalization d) W) (direction q))
      (fun p => griffith (windowSet D (direction q) p) a β
        ((longitudinal hq).sectionAt (direction q) u p)) c) :
    ENNReal.ofReal (2 * omega k / omega d * β * radialMass d W) *
      surface k (Body d) (jumpSet D u) ≤ c := by
  obtain ⟨s⟩ := h
  have hn := normalization_nonneg d
  let := weight_finite d hn ((hp 0 ⟨le_rfl,zero_lt_one⟩).trans (hW _ ⟨le_rfl,zero_lt_one⟩)) hW
  have hh := surface_budget s.cover.covered hd hk hq hn hj hp hW s.domain ha hb
    (s.sections hd (normalization d) W hq) hs hu
  rw [s.area_eq,normalization,omega_eq (finrank_euclideanSpace_fin ..),
    show β * ((omega d)⁻¹ * (radialMass d W * (2 * omega k))) =
      2 * omega k / omega d * β * radialMass d W by rw [div_eq_mul_inv]; ring] at hh
  exact hh

#print axioms Deformation.sections
#print axioms Deformation.area_eq
#print axioms lower_surface

end NonLocalLib.Application.P19.IntegralGeometry
