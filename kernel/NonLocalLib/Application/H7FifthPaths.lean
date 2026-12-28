module

public import NonLocalLib.Application.H7FifthRegions

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Path regularity of all three inversion terms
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
variable {L M J : ℂ → E} {μ : Measure ℝ}

theorem space_regular [CompleteSpace E] (A : Narrow K d θ) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (S : Sectorial T K) (l : Solves T K f L) (smooth : Bool) :
    ContinuousOn (fun z => spaceTerm smooth T (shift α z) f (L (shift α z)))
      (fullRegion θ) := by
  have hK := zero_lt_one.trans_le A.size
  have hl := (continuous_load S hK.le l).comp (shift_cont A α) (shift_range A ha ha')
  have hc := (sectorial_continuous S hK).comp_continuousOn hl
  cases smooth
  · exact (shift_cont A α).smul hc
  · exact continuousOn_const.sub hc

theorem time_regular [CompleteSpace E] (S : Sectorial T K) (hK : 0 < K)
    (l : Solves T K f L) (smooth : Bool) :
    ContinuousOn (fun z => timeTerm smooth T (L z)) {z | Wedge K z} := by
  have hl := continuous_load S hK.le l
  cases smooth
  · exact hl
  · exact (sectorial_continuous S hK).comp_continuousOn hl

theorem whole_space [CompleteSpace E] (A : Narrow K d θ) (ht : 0 < t)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (S : Sectorial T K) (Q : Sectorial U K)
    (l : Solves T K f L) (m : Solves U K f M) (smooth : Bool) :
    onWhole (spatial smooth α T U f L M) t⁻¹ θ :=
  region_whole A ht ((sector_inv A).smul
    ((space_regular A ha ha' Q m smooth).sub (space_regular A ha ha' S l smooth)))

theorem whole_time [CompleteSpace E] (A : Narrow K d θ) (ht : 0 < t)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (Q : Sectorial U K) (j : Solves U K g J) (smooth : Bool) :
    onWhole (exactTime smooth α U J) t⁻¹ θ :=
  region_whole A ht ((sector_inv A).smul
    ((time_regular Q (zero_lt_one.trans_le A.size) j smooth).comp
      (shift_cont A α) (shift_range A ha ha')))

theorem finite_time [CompleteSpace E] (A : Narrow K d θ) (s : Sector τ t⁻¹ R θ)
    (p : spectral μ τ t R θ α) (Q : Sectorial U K) (j : Solves U K g J) (smooth : Bool) :
    onPaths (discreteTime smooth τ μ U J) t⁻¹ R θ :=
  region_paths s ((clock_region A s).smul
    ((time_regular Q (zero_lt_one.trans_le A.size) j smooth).comp
      (digit_region A s p) (digit_range A s p)))

#print axioms whole_space
#print axioms whole_time
#print axioms finite_time

end NonLocalLib.Application.H7.Fifth
