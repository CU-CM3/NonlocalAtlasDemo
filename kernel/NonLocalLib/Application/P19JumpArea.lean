module
public import NonLocalLib.Kernel.VectorDetection
public import NonLocalLib.Application.P19LineDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · From the slice correspondence to the jump measure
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

/-- Inputs from the structure theory. In the notation of (6.114), J is the
jump set, b the difference of traces and S the one-dimensional jump sets.
The slice identification is conclusion 2 after the equivalence in Thm 6.8. -/
structure SliceGeometry (k : ℕ) (D J : Set E) (b : E → E) (S : Families E) : Prop where
  domain : IsOpen D
  inside : J ⊆ D
  charts : Covered k J
  borel : Measurable b
  nonzero : ∀ x ∈ J, b x ≠ 0
  correspondence : ∀ v : Directions E, ∀ᵐ z : Screen v.val ∂volume,
    z ∈ intersects D v.val → S v z = chord (visible J b v.val) v.val z

variable {S : Families E}

-- claim: P19-t6-8@1
/-- The last detection assertion on p. 179. The two trace fields and a
countable surface cover up to a null set are inputs. The exceptional
directions and the surface-null exception are derived here. -/
theorem visible_jumps (h : Covered k J) (hd : finrank ℝ E = k+1) (hk : 0 < k)
    {u v : E → E} (hu : Measurable u) (hv : Measurable v) (hn : ∀ x ∈ J, u x ≠ v x) :
    ∀ᵐ e ∂directionMeasure k E, surface k E (J \ visible J (u-v) e.val) = 0 :=
  h.detect hd hk (hu.sub hv) (fun x hx => sub_ne_zero.mpr (hn x hx))

theorem SliceGeometry.line_counts (h : SliceGeometry k D J b S)
    (hd : finrank ℝ E = k+1) (hk : 0 < k) (B : Set E) :
    along D B S =ᵐ[directionMeasure k E] counts (B ∩ J) := by
  refine (h.charts.visible_slices hd hk h.borel h.nonzero).mono fun v hv => ?_
  apply along_eq h.domain h.inside _ B
  unfold sameLines at hv
  filter_upwards [h.correspondence v,hv] with z hz ht
  exact fun hmem => (hz hmem).trans ht

-- claim: P19-t6-10@1
/-- Equations (6.129)–(6.131) for arbitrary Borel B, including infinite
values. Uses a countable cover by charts and the line identity in 6.8.
Both the projection coarea calculation and the spherical constant are
proved. The structural construction for SBD is in P19TrueSlices. -/
theorem jump_area (h : SliceGeometry k D J b S)
    (hd : finrank ℝ E = k+1) (hk : 0 < k) (hB : MeasurableSet B) :
    jumpMeasure k D B S = surface k E (B ∩ J) := by
  let := direction_sfinite hd
  rw [jumpMeasure,lintegral_congr_ae (h.line_counts hd hk B)]
  exact (h.charts.restrict inter_subset_right (hB.inter h.charts.borel)).area hd
    (direction_cosine hd hk)

#print axioms visible_jumps
#print axioms SliceGeometry.line_counts
#print axioms jump_area

end NonLocalLib.Application.P19.IntegralGeometry
