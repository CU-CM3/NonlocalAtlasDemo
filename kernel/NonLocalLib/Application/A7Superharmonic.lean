module

public import NonLocalLib.Kernel.ProfileJump
public import NonLocalLib.Application.A7FifthMeanDecay
public import NonLocalLib.Application.A7Modes
public import NonLocalLib.Application.A7FifthZeroDecay
public import NonLocalLib.Application.A7Barrier
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Strict loss on a quadratic test without moment assumptions
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Fifth

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
open Real Module

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {J : X → ℝ} {a A t : ℝ}

open Jump.Square ProfileFlow
variable {U : Set X} {d : X → ℝ} {b : ℝ}

variable {R : ℝ}

variable [Nontrivial X]

theorem strict_cap (hU : IsOpen U) (h : ∀ x ∈ U, ‖x‖ ≤ R)
    (hJ : Law J) {x : X} (hx : x ∈ U) :
    (∫ y in U, J (x-y)*cap R y) < cap R x := by
  let g := fun z => J z * barrier U R (x-z)
  have hi : Integrable g := hJ.integrable.mul_bdd
    ((barrier_measurable hU R).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun z => barrier_abs h (x-z))
  have hn : Integrable (fun z => g (-z)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hi
  have h0 : ∀ᵐ z : X ∂volume, z ≠ 0 := by simp [ae_iff]
  have hf (z : X) : g z + g (-z) =
      J z * (barrier U R (x-z) + barrier U R (x+z)) := by
    rw [mul_add]
    unfold g
    rw [hJ.even,sub_neg_eq_add]
  have hle : (fun z => g z+g (-z)) ≤ᵐ[volume] fun z => J z * (2*cap R x) := by
    filter_upwards [h0] with z hz
    rw [hf]
    exact mul_le_mul_of_nonneg_left (barrier_pair h hx hz).le (hJ.nonneg _)
  have hj := hJ.integrable.mul_const (2*cap R x)
  have hs : (∫ z, g z+g (-z)) < (∫ z, J z * (2*cap R x)) := by
    apply (integral_mono_ae (hi.add hn) hj hle).lt_of_ne
    intro he
    have heq := (integral_eq_iff_of_ae_le (hi.add hn) hj hle).mp he
    have hz : J =ᵐ[volume] 0 := by
      filter_upwards [heq,h0] with z hz hne
      change g z + g (-z) = _ at hz
      rw [hf] at hz
      exact (mul_eq_mul_left_iff.mp hz).resolve_left (barrier_pair h hx hne).ne
    exact one_ne_zero (hJ.unit.symm.trans ((integral_congr_ae hz).trans (integral_zero X ℝ)))
  have he : (∫ y in U, J (x-y)*cap R y) = ∫ z, g z := by
    rw [← integral_indicator hU.measurableSet,← integral_sub_left_eq_self g volume x]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ U <;> simp [g,barrier,hy]
  rw [integral_add hi hn,integral_neg_eq_self g volume,integral_mul_const,hJ.unit] at hs
  rw [he]
  linarith

end NonLocalLib.Application.A7.Fifth
