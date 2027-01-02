module

public import NonLocalLib.Application.A7ClockCriterion
public import NonLocalLib.Kernel.GaussianSublogarithmic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A7 · A strictly positive kernel beyond the power case

The Gaussian widths are exp((n+1)²). Their inverse-square weights
give a divergent quadratic coefficient and a zero logarithmic
coefficient. In dimension one evenness gives radiality.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Fifth

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Kernel.Convolution
open Real Module
open scoped FourierTransform ComplexConjugate

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {J : X → ℝ} {a A t : ℝ}

open GaussianPacket

theorem packet_law : Law law := ⟨law_even,fun x => (law_positive x).le,law_unit⟩

theorem packet_log : logExpansion law 0 := by
  unfold logExpansion
  simp only [Real.norm_eq_abs,sq_abs]
  exact zero_log

theorem slower {a : ℝ} (ha : a < 2) : angularExpansion law a 0 := by
  have ht : Tendsto (fun x : ℝ => |x|) (𝓝[≠] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa using (continuous_abs.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact abs_pos.mpr hx
  have h := ((tendsto_log_mul_rpow_nhdsGT_zero (sub_pos.mpr ha)).comp ht).neg
  have hz := zero_log.mul h
  rw [zero_mul] at hz
  refine hz.congr' ?_
  filter_upwards [self_mem_nhdsWithin,depth_limit.eventually (eventually_gt_atTop 0)] with x hx hd
  change angularDrop x / (x^2 * (-log |x|)) * -(log |x| * |x| ^ ((2:ℝ)-a)) =
    angularDrop x / ‖x‖ ^ a
  have hp : 0 < |x| := abs_pos.mpr hx
  have hl : log |x| ≠ 0 := ne_of_lt (neg_pos.mp hd)
  have hx' : x ≠ 0 := hx
  rw [Real.norm_eq_abs,Real.rpow_sub hp,Real.rpow_two,sq_abs]
  field_simp

theorem no_power : ∀ a A : ℝ, 0 < a → a ≤ 2 → 0 < A → ¬angularExpansion law a A := by
  intro a A _ ha hA h
  rcases ha.eq_or_lt with rfl|ht
  · unfold angularExpansion at h
    simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs] at h
    exact not_tendsto_nhds_of_tendsto_atTop infinite_quadratic _ h
  exact hA.ne' (tendsto_nhds_unique h (slower ht))

end NonLocalLib.Application.A7.Fifth
