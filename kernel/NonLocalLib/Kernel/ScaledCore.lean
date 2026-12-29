module
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An inner boundary layer of a convex body
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open scoped Pointwise
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {U : Set E} {x : E} {r s ε : ℝ}

/-- For each radius, all but a linearly small volume of starts can see
the closed ball of that radius inside U. This concerns the set alone. -/
def ThinLayer (U : Set E) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ ε > (0:ℝ), ∃ O : Set E, IsOpen O ∧
    (∀ x ∈ O, closedBall x ε ⊆ U) ∧ volume (U \ O) ≤ ENNReal.ofReal (B * ε)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inner_ball_combo (hc : Convex ℝ U) (hx : closedBall x r ⊆ U)
    (hs : 0 < s) (hs' : s ≤ 1) {y : E} (hy : y ∈ U) :
    closedBall (s • x + (1-s) • y) (s*r) ⊆ U := by
  intro z hz
  let v := z - (s • x + (1-s) • y)
  have hv : ‖v‖ ≤ s*r := by simpa only [v,mem_closedBall,dist_eq_norm] using hz
  have hx' : x + s⁻¹ • v ∈ closedBall x r := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs),inv_mul_le_iff₀ hs]
    exact hv
  have he : s • (x + s⁻¹ • v) + (1-s) • y = z := by
    rw [smul_add,smul_inv_smul₀ hs.ne',add_right_comm]
    exact add_sub_cancel _ _
  exact he ▸ hc (hx hx') hy hs.le (sub_nonneg.mpr hs') (by ring)

theorem scaled_core (ho : IsOpen U) (hc : Convex ℝ U) (hx : closedBall x r ⊆ U)
    (hs : 0 < s) (hs' : s < 1) :
    ∃ O : Set E, IsOpen O ∧ (∀ y ∈ O, closedBall y (s*r) ⊆ U) ∧
      volume O = ENNReal.ofReal ((1-s)^Module.finrank ℝ E) * volume U := by
  have hp : 0 < 1-s := sub_pos.mpr hs'
  refine ⟨(s • x) +ᵥ ((1-s) • U),(ho.smul₀ hp.ne').vadd _,?_,?_⟩
  · rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact inner_ball_combo hc hx hs hs'.le hy
  rw [measure_vadd,Measure.addHaar_smul,abs_of_pos (pow_pos hp _)]

#print axioms inner_ball_combo
#print axioms scaled_core

end NonLocalLib.Kernel.SliceLimit
