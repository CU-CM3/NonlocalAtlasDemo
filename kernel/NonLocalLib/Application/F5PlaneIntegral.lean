module

public import NonLocalLib.Application.F5PlaneCost
public import NonLocalLib.Application.F5PlaneEnvelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrability and continuity at fixed truncation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}
local notation "vol" => (volume : Measure H)


variable [Nontrivial H]

theorem int_second (hs : 0 < s) (hs' : s < 1) (ha : 0 ≤ α) (ha' : α < s)
    (hf : Continuous f) (hg : Grows α f) (ht : 0 < t) (x : H) :
    Integrable (fun z => second f x z * weight s t z) vol := by
  obtain ⟨K,hK,bound⟩ := hg.scale ha
  let R := max 1 ‖x‖
  have hR : 1 ≤ R := le_max_left _ _
  have hx : ‖x‖ ≤ R := le_max_right _ _
  refine ((integrable_gauge hs ha' ht).const_mul (10*K*R^(1+α))).mono' ?_ ?_
  · exact ((show Continuous (second f x) by unfold second; fun_prop).measurable.mul
      (weight_meas _ _)).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg _ _ _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (bound.difference hK ha (ha'.trans hs').le le_rfl hR hx z) (weight_nonneg _ _ _)

theorem continuous_tail (hs : 0 < s) (hs' : s < 1) (ha : 0 ≤ α) (ha' : α < s)
    (hf : Continuous f) (hg : Grows α f) (ht : 0 < t) : Continuous (tail s t f) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨K,hK,bound⟩ := hg.scale ha
  let R := 1+‖x‖
  have hR : 1 ≤ R := by simp [R]
  unfold tail
  apply continuousAt_of_dominated (F:=fun y z => second f y z * weight s t z) _ _
    ((integrable_gauge hs ha' ht).const_mul (10*K*R^(1+α)))
  · filter_upwards with z
    unfold second
    fun_prop
  · filter_upwards with y
    exact ((show Continuous (second f y) by unfold second; fun_prop).measurable.mul
      (weight_meas _ _)).aestronglyMeasurable
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (by dsimp [R]; linarith : ‖x‖ < R))] with y hy
  filter_upwards with z
  rw [Real.norm_eq_abs]
  rw [abs_mul,abs_of_nonneg (weight_nonneg _ _ _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (bound.difference hK ha (ha'.trans hs').le le_rfl hR (le_of_lt hy) z)
    (weight_nonneg _ _ _)

end NonLocalLib.Application.F5.Planar
