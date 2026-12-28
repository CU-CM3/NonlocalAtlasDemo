module

public import NonLocalLib.Application.H7FifthResponse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Continuous maps, the transfer family and the complete contour
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}
open NonLocalLib.Application.H9Continue
variable [CompleteSpace E] {p q a : ℝ} {x y : ℝ → E} {smooth : Bool}
variable (A : Narrow K d θ) (ha : 0 < α) (ha' : α < 1)
  (S : Sectorial T K) (hK : 0 < K)


theorem full_linear {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    {F : ℂ → D} (L : D →L[ℂ] E) (hi : IntegrableOn (paired t θ F) (Ioi t⁻¹))
    (hj : IntegrableOn (circular t t⁻¹ F) (Icc (-θ) θ)) :
    L (fullContour t t⁻¹ θ F) = fullContour t t⁻¹ θ (fun z => L (F z)) := by
  rw [fullContour,fullContour,map_smul,map_add,
    ← ContinuousLinearMap.integral_comp_comm _ hi,← ContinuousLinearMap.integral_comp_comm _ hj]
  simp only [paired,radial,circular,map_sub,map_smul]

theorem to_sector : fullRegion θ ⊆ sectorPoints θ := by
  rintro _ ⟨r,φ,hr,hp,h⟩
  exact ⟨r,φ,hr,hp,h.symm⟩

include A ha ha' in
theorem smooth_contour (ht : 0 < t) (v : E) :
    fullContour t t⁻¹ θ (exactTime true α T (resolve T v)) = slab α S hK t v := by
  have D := transfer_decay A ha ha' S hK
  have hi := D.pair_integrable ht.le (inv_pos.mpr ht)
  have hc := (sector_paths (refining_sector A ht 0) D.diff.continuousOn).2
  have hj : IntegrableOn (circular t t⁻¹ (transfer α S hK)) (Icc (-θ) θ) :=
    (circular_cont t hc).integrableOn_Icc
  have he := full_linear (ContinuousLinearMap.apply ℂ E v) hi hj
  rw [D.full_eq_bromwich ht.le (inv_pos.mpr ht) zero_lt_one] at he
  exact (full_congr A ht (fun z hz => (transfer_apply A ha ha' S hK (to_sector hz) v).symm)).trans
    he.symm

include A ha ha' in
theorem rough_contour (ht : 0 < t) (v : E) :
    T (fullContour t t⁻¹ θ (exactTime false α T (resolve T v))) = slab α S hK t v := by
  have hi := time_integrable A (refining_sector A ht 0) ha ha' S v false
  rw [← smooth_contour A ha ha' S hK ht]
  refine (full_linear (continuousOperator S hK) hi.1 hi.2).trans ?_
  apply full_congr A ht
  intro z _
  change T (z⁻¹ • resolve T v (z^(α:ℂ))) = z⁻¹ • T (resolve T v (z^(α:ℂ)))
  rw [map_smul]

#print axioms smooth_contour
#print axioms rough_contour

end NonLocalLib.Application.H7.Fifth
