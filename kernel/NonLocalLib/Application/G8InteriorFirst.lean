module

public import NonLocalLib.Application.G8InteriorDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identifying the derivative of a smoothed weak solution on an interior ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Interior
open MeasureTheory Filter Topology Set Metric
open Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : E → Y} {P : E → Y}
variable [FiniteDimensional ℝ E]
local notation "dim" => finrank ℝ E

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weight_direction (x : E) (r : ℝ) (v y : E) :
    directional (fun z => weight (coord x r z)) v y =
      r⁻¹ * fderiv ℝ weight (coord x r y) v := by
  have h := (weight_smooth.differentiable (by simp) _).hasFDerivAt.comp y (coord_deriv x r y)
  unfold directional
  change fderiv ℝ (weight ∘ coord x r) y v = _
  rw [h.fderiv]
  simp [smul_eq_mul]

theorem Weak.grad_eq (h : Weak μ Ω u G F) (hr : 0 < r)
    (hi : closedBall x r ⊆ Ω) :
    avg μ G r x = (-r⁻¹) • wave μ (fderiv ℝ weight) u r x := by
  ext v
  have he := h.byParts _ (weight_test hr hi) v
  simp_rw [weight_direction,mul_left_comm _ r⁻¹] at he
  rw [integral_const_mul] at he
  have dc (t : ℝ) (A : E →L[ℝ] ℝ) : (t • A) v = t * A v := rfl
  simp only [avg,wave,dc,ContinuousLinearMap.integral_apply (scale_int h.grad _ _),
    ContinuousLinearMap.integral_apply (wave_int h.value weight_kernel.diff.smooth.continuous
      weight_kernel.diff.compact _ _)]
  rw [he]
  ring

theorem Weak.smoothed (h : Weak μ Ω u G F) (hr : 0 < r)
    (hi : closedBall x r ⊆ Ω) :
    HasFDerivAt (avg μ u r) (avg μ G r x) x := by
  have eq : avg μ u r = wave μ weight u r := by
    ext z
    unfold avg wave
    simp only [smul_eq_mul,mul_comm (u _) (weight _)]
  rw [eq,h.grad_eq hr hi]
  exact weight_kernel.derivative h.value r x

theorem Weak.compare_grad (h : Weak μ Ω u G F) (hr : 0 < r)
    (hi : closedBall x (2*r) ⊆ Ω) :
    HasFDerivAt (avg μ G r)
      ((-r⁻¹) • (-r⁻¹) • wave μ (fderiv ℝ (fderiv ℝ weight)) u r x) x := by
  apply ((weight_kernel.diff.derivative h.value r x).const_smul (-r⁻¹)).congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds x hr] with y hy
  apply h.grad_eq hr
  intro z hz
  apply hi
  rw [mem_closedBall] at hz ⊢
  rw [mem_ball] at hy
  linarith [dist_triangle z y x]

#print axioms Weak.smoothed
#print axioms Weak.increment

end NonLocalLib.Application.G8.Interior
