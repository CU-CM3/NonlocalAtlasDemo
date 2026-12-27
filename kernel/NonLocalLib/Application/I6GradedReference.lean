module

public import NonLocalLib.Application.H7ContinueMeshRay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Straight segments in a convex reference cell

Only the first half of each chord is used. The inverse Jacobian is bounded by 2^d, with no dimension restriction.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open H7Continue
namespace Reference
variable {d : ℕ} {h C : ℝ}
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]


structure Region (d : ℕ) where
  cell : Set (Plane d)
  compact : IsCompact cell
  convex : Convex ℝ cell
  pos : 0 < volume.real cell

variable (R : Region d)

def chord (x z : Plane d) (t : ℝ) := z + (1-t/2) • (x-z)

theorem chord_zero (x z : Plane d) : chord x z 0 = x := by
  simp [chord]

theorem chord_mid (x z : Plane d) : chord x z 1 = chord z x 1 := by
  unfold chord
  module

theorem Region.chord_mem {x z : Plane d} (hx : x ∈ R.cell) (hz : z ∈ R.cell)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : chord x z t ∈ R.cell := by
  have h := R.convex hx hz (by linarith [ht.2] : 0 ≤ 1-t/2)
    (by linarith [ht.1] : 0 ≤ t/2) (by ring)
  rw [show chord x z t = (1-t/2) • x + (t/2) • z by unfold chord; module]
  exact h

theorem chord_integral (f : Plane d → ℝ) (z : Plane d)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x, f (chord x z t)) = (((1-t/2)^d)⁻¹) * ∫ x, f x := by
  have h : 0 < 1-t/2 := by linarith [ht.2]
  simpa only [chord,radialPoint,Real.sq_sqrt h.le] using scaled_integral f (Real.sqrt_pos.mpr h) z

theorem Region.chord_bound {z : Plane d} (hz : z ∈ R.cell)
    {f : Plane d → ℝ} (hf : Continuous f) (hp : ∀ x, 0 ≤ f x)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x in R.cell, f (chord x z t)) ≤ (2:ℝ)^d * ∫ x in R.cell, f x := by
  let g := R.cell.indicator f
  have h : 0 < 1-t/2 := by linarith [ht.2]
  have hi : Integrable g :=
    (hf.continuousOn.integrableOn_compact R.compact).integrable_indicator R.compact.measurableSet
  have hj : Integrable (fun x => g (chord x z t)) := by
    have h₁ := (integrable_comp_smul_iff volume _ h.ne').mpr (hi.comp_add_left z)
    simpa only [chord,sub_eq_add_neg] using h₁.comp_add_right (-z)
  have he : (∫ x in R.cell, f (chord x z t)) = ∫ x in R.cell, g (chord x z t) :=
    setIntegral_congr_fun R.compact.measurableSet (fun _ hx =>
      (indicator_of_mem (R.chord_mem hx hz ht) f).symm)
  have hpos (x) : 0 ≤ g x := indicator_nonneg (fun _ _ => hp _) _
  have hle := setIntegral_le_integral (s := R.cell) hj
    (Eventually.of_forall fun _ => hpos _)
  rw [he]
  apply hle.trans
  rw [chord_integral _ _ ht,show (∫ x, g x) = ∫ x in R.cell, f x from
    integral_indicator R.compact.measurableSet,← inv_pow]
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg hp)
  exact pow_le_pow_left₀ (by positivity) ((inv_le_iff_one_le_mul₀ h).mpr (by linarith [ht.2])) d

end Reference

end NonLocalLib.Application.I6.Graded
