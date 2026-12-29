module
public import NonLocalLib.Kernel.TraceBands
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Secant flatness and control of the normal inside each band
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}
variable {L K σ δ : ℝ} {P : Set E}
variable {F : Type*} [NormedAddCommGroup F] {u : E → F} {c : F}

variable {b : F} {m y z : E} {a t : ℝ}

variable [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
variable {p q : F}
open TopologicalSpace
variable (R : RecordedTraces J u)
variable {i : BandIndex}
omit [BorelSpace F]

theorem RecordedTraces.band_normal (hx : x ∈ R.band δ i) (hy : y ∈ R.band δ i) :
    ‖R.N x - R.N y‖ ≤ δ/2 := by
  rw [← dist_eq_norm]
  exact (dist_triangle_right _ _ (denseSeq E i.2.2.2.1)).trans
    ((add_lt_add hx.2.2.2.1 hy.2.2.2.1).le.trans_eq (by ring))

theorem RecordedTraces.band_secant (hi : Integrable u volume) (hδ : 0 < δ) (hl : δ ≤ 1)
    (hx : x ∈ R.band δ i) (hy : y ∈ R.band δ i) (hz : z ∈ R.band δ i) :
    ⟪R.N x,z-y⟫ ≤ δ * dist z y := by
  have ht : 2 * dist z y < i.2.1 := by
    linarith [dist_triangle_right z y (denseSeq E i.2.2.1), hz.2.2.1,hy.2.2.1]
  have hs : (i.1:ℝ) ≤ ‖R.pos y - R.neg z‖ := by
    rw [← dist_eq_norm,dist_comm]
    linarith [hy.2.2.2.2.1,hz.2.2.2.2.2.1,
      dist_triangle (R.neg z) (R.pos y) (denseSeq F i.2.2.2.2)]
  exact no_tilt hi hδ hl hx.2.1 (R.data y hy.1).1 (R.data z hz.1).1
    (R.band_normal hx hy) (R.band_normal hx hz) hy.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.2 hs ht

theorem RecordedTraces.band_flat (hi : Integrable u volume) (hδ : 0 < δ) (hl : δ ≤ 1)
    (hx : x ∈ R.band δ i) (hy : y ∈ R.band δ i) (hz : z ∈ R.band δ i) :
    |⟪R.N x,z-y⟫| ≤ δ * dist z y := by
  refine abs_le.mpr ⟨?_,R.band_secant hi hδ hl hx hy hz⟩
  have h := R.band_secant hi hδ hl hx hz hy
  rw [← neg_sub z y,inner_neg_right,dist_comm y z] at h
  exact neg_le.mp h

#print axioms RecordedTraces.band_normal
#print axioms RecordedTraces.band_secant
#print axioms RecordedTraces.band_flat

end NonLocalLib.Kernel.Slicing
