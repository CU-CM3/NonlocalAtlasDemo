module
public import NonLocalLib.Application.P18AngularCost
public import NonLocalLib.Kernel.FiniteSlicePrice
public import NonLocalLib.Application.P18PhysicalControl
public import NonLocalLib.Application.P18ScalarLanding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · The planar slice cost equals the calibrated Griffith energy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {U O A : Set (Body 2)} {w : Body 2 → ℝ} {q e : Body 2}
    {J f : ℝ → ℝ} {a b K C M B ε : ℝ} {δ : ℕ → ℝ}
open NonLocalLib.Kernel.BondPassage
variable {p : ℝ → ℝ}

theorem Variation.cost_upper (s : Variation U A w) (hq : ‖q‖ = 1)
    (hj : Measurable J) (hJ : ∀ r ∈ Ico (0:ℝ) 1, J r ∈ Icc 0 K) (ha : 0 < a) (hb : 0 < b) :
    sectionCost q U a b J w ≤ angularCost s a b J := by
  rw [← s.cost_mean hq hj hJ ha.le hb.le]
  unfold sectionCost Projection.insideCost
  refine screen_upper (direction_meas q) (dir_unit hq) ?_
  refine Eventually.of_forall fun ξ => ?_
  filter_upwards [s.line_angular hq ha hb ξ] with z hz
  exact Eventually.of_forall hz

theorem Variation.cost_eq (s : Variation U A w) (hq : ‖q‖ = 1)
    (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Ico (0:ℝ) 1, J r ∈ Icc 0 K)
    (hb : Bornology.IsBounded U) (hw : Measurable w) (hM : 0 ≤ M) (hm : ∀ x, ‖w x‖ ≤ M) :
    sectionCost q U a b J w = angularCost s a b J := by
  refine le_antisymm (s.cost_upper hq hj hJ H.pos H.cap) ?_
  rcases lt_or_eq_of_le (le_top : sectionCost q U a b J w ≤ ∞) with hf|hf
  · have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    have hu : MemLp w 2 (volume.restrict U) :=
      MemLp.of_bound hw.aestronglyMeasurable M (.of_forall hm)
    have hK := (hJ 0 ⟨le_rfl,zero_lt_one⟩).1.trans (hJ 0 ⟨le_rfl,zero_lt_one⟩).2
    have hp := fun t ht => (hJ t ht).1
    have hW := fun t ht => (hJ t ht).2
    obtain ⟨hs,hl⟩ := (transverse 2).finite_family hq zero_le_one hK hj hW H.concave
      (law_continuous H) H.pos H.linear H.tail s.domain hb hw hu hM hm hf
    have hh := combined_budget s.cover.covered rfl zero_lt_one hq zero_le_one hj hp hW s.domain
      H.pos.le H.cap.le (s.slope hq) (fun ξ => Integrable.inner_const s.density (direction q ξ))
      (s.matches hq _) (hs.mono fun _ h => h.1) hl
    rw [bulk_scalar s.density hj hp hW hq,← mul_assoc,← ENNReal.ofReal_mul H.pos.le,
      planar_volume,transverse_volume,
      show a * (Real.pi * radialMass 2 J) = Real.pi * a * radialMass 2 J by ring,
      show b * (1 * (radialMass 2 J * (2*2))) = 4*b*radialMass 2 J by ring] at hh
    exact hh
  exact le_top.trans_eq hf.symm

#print axioms Variation.cost_upper
#print axioms Variation.cost_eq

end NonLocalLib.Application.P18.ScalarSections
