module
public import NonLocalLib.Kernel.BandGeometry
public import NonLocalLib.Kernel.OrientedCover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite surface mass on the fixed-scale bands by orthogonal projection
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

theorem RecordedTraces.band_mass {k : ℕ} (hd : finrank ℝ E = k+1)
    (hi : Integrable u volume) (i : BandIndex) :
    surface k E (R.band (1/2) i) < ∞ := by
  rcases (R.band (1/2) i).eq_empty_or_nonempty with he | ⟨x,hx⟩
  · rw [he,measure_empty]; exact ENNReal.zero_lt_top
  have hn := (R.data x hx.1).1
  have he : ⟪R.N x,R.N x⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hn,one_pow]
  have ht : narrow (R.band (1/2) i) (R.N x) (R.N x) 2 := by
    intro y hy z hz
    rw [he,abs_one, mul_one,show (1:ℝ)-1/2=1/2 by norm_num]
    exact R.band_flat hi (by norm_num) (by norm_num) hx hz hy
  have ha := (comparison_area hd hn hn (by rw [he]; norm_num) (by norm_num) ht).2
  rw [he,abs_one,ENNReal.ofReal_one,one_mul] at ha
  have hb : volume (screenMap (R.N x) '' R.band (1/2) i) < ∞ :=
    ((screenMap (R.N x)).lipschitzWith.isBounded_image (R.band_bounded _ i)).measure_lt_top
  exact ha.trans_lt (ENNReal.mul_lt_top (by finiteness) hb)

#print axioms RecordedTraces.band_mass

end NonLocalLib.Kernel.Slicing
