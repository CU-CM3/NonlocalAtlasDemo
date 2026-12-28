module

public import NonLocalLib.Application.P19SectionEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Lipton, J. Elasticity 124 (2016), Theorem 6.11, p. 183 -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19Sections
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.SliceLimit

open scoped RealInnerProductSpace ENNReal

variable {d : ℕ}

variable {f : ℝ → ℝ} {a b : ℝ}

-- claim: P19-t6-11@1
/-- For every fixed unit direction and positive bond length r = |ξ|,
(6.142) yields special bounded variation and (6.143), with (6.119)
on the right of the inequality below and (6.120) on its left.
The jump set uses distinct one-sided Lebesgue limits.
The proof works pointwise in the base point of every open bounded
body, even before restricting to the hyperplane perpendicular to e.
No compactness or semicontinuity of the limit energy is assumed. -/
theorem slice_lower {D : Set (Plane d)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (e : Plane d) (he : ‖e‖ = 1) (w : Plane d → Plane d)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0))
    {r : ℝ} (hpos : 0 < r)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b)) :
    ∀ᵐ y ∂(Measure.hausdorffMeasure ((d:ℝ)-1) : Measure (Plane d)),
    let O := lineSet D e y
    let u := sectionValue w e y
    let s := fun n => ε n * r
    ∀ z : ℕ → ℝ → ℝ, (∀ n, AEMeasurable (z n) volume) →
    MemLp u 2 (volume.restrict O) →
    Tendsto (fun n => eLpNorm (z n-u) 2 (volume.restrict O)) atTop (𝓝 0) →
    (∃ M : ℝ, 0 ≤ M ∧ Uniform O f s z M) →
    FiniteSBV O u ∧ MemLp u ∞ (volume.restrict O) ∧
    ∃ R : Derivative O u, (∀ᵐ x ∂volume.restrict O, EssentialDerivAt u (R.g x) x) ∧
    a * (∫ x in O, (R.g x)^2) + b * (Measure.hausdorffMeasure 0 (lebesgueJumps O u)).toReal ≤
      liminf (fun n => action O f (s n) (z n)) atTop := by
  refine Eventually.of_forall fun y => ?_
  have := finite_section hb he y
  have hts : Tendsto (fun n => ε n*r) atTop (𝓝 0) := by simpa using hlim.mul_const r
  intro O u s z hz hu hv hw
  exact limit_energy hc hf ha hr ht (open_section hD e y)
    (fun n => mul_pos (hε n) hpos) hts hz hu hv hw

#print axioms slice_lower
end NonLocalLib.Application.P19Sections
