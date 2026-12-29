module
public import NonLocalLib.Kernel.ObstacleScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper bound on the exterior volume of a thick convex obstacle
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open scoped Pointwise
open Module NonLocalLib.Kernel.Slicing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U D G : Set E} {x y : E} {s r B : ℝ}

theorem obstacle_layer (hc : Convex ℝ D) (hcl : IsClosed D) (hb : Bornology.IsBounded D)
    (hx : closedBall x r ⊆ D) (hr : 0 < r)
    (hs : 0 < s) (ht : s ≤ 1) :
    ∃ F : Set E, IsClosed F ∧ (∀ y ∈ D, closedBall y (s*r) ⊆ F) ∧
      volume (F \ D) ≤ ENNReal.ofReal ((2 ^ finrank ℝ E * volume.real D) * s) := by
  let n := finrank ℝ E
  let F := (-s • x) +ᵥ ((1+s) • D)
  have hp : 0 < 1+s := by linarith
  have hi : ∀ y ∈ D, closedBall y (s*r) ⊆ F := fun _ hy => outside_combo hc hx hs hy
  have hsub : D ⊆ F := fun y hy => hi y hy (mem_closedBall_self (mul_pos hs hr).le)
  have hm : volume F = ENNReal.ofReal ((1+s)^n) * volume D := by
    unfold F
    rw [measure_vadd,Measure.addHaar_smul,abs_of_pos (pow_pos hp _)]
  have hf : volume F ≠ ∞ := hm.trans_ne (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb.measure_lt_top).ne
  have hv : 0 ≤ volume.real D := ENNReal.toReal_nonneg
  refine ⟨F,(hcl.smul_of_ne_zero hp.ne').vadd (-s • x),hi,?_⟩
  rw [ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top hf (measure_mono sdiff_subset))
    (by positivity),measure_sdiff hsub hcl.measurableSet.nullMeasurableSet hb.measure_lt_top.ne,
    ENNReal.toReal_sub_of_le (measure_mono hsub) hf,hm,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_pos hp _).le]
  change (1+s)^n * volume.real D - volume.real D ≤ _
  have h₁ : (1+s)^n - 1 ≤ 2^n*s := by linarith [power_layer n hs.le ht]
  exact le_trans (le_of_eq (sub_one_mul _ _).symm)
    ((mul_le_mul_of_nonneg_right h₁ hv).trans_eq (by dsimp [n]; ring))

#print axioms obstacle_layer

end NonLocalLib.Kernel.SliceLimit
