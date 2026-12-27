module

public import NonLocalLib.Application.G8InteriorFubini
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The same ball estimate for large and small convolution scales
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
variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
local notation "dim" => finrank ℝ E
local notation "vol₁" => μ.real (ball (0:E) 1)
variable [Nontrivial E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  [InnerProductSpace ℝ E] in
theorem balls (hy : y ∈ ball x r) (hr : r ≤ s) : ball y s ⊆ ball x (2*s) := by
  intro z hz
  exact mem_ball.mpr (by linarith [dist_triangle z y x,mem_ball.mp hy,mem_ball.mp hz])

omit [Nontrivial E] [NormedSpace ℝ Y] in
theorem int_ball (h : Continuous g) (x : E) (r : ℝ) : IntegrableOn g (ball x r) μ :=
  (h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

omit [NormedSpace ℝ Y] in
theorem amount_bound (h : Continuous g) (hr : 0 < r) (hb : ∀ y ∈ ball x r, ‖g y‖ ≤ C) :
    amount μ g r x ≤ r^dim * vol₁ * C := by
  have hi : IntegrableOn (fun y => ‖g y‖) (ball x r) μ := int_ball h.norm x r
  refine (setIntegral_mono_on hi (integrableOn_const measure_ball_lt_top.ne)
    measurableSet_ball hb).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,ball_size μ x hr]

theorem bound_large (h : Kernel P) (hf : Integrable F μ)
    (hr : 0 < r) (ht : r ≤ t) (hm : 0 ≤ M) (hp : ∀ z, ‖P z‖ ≤ M)
    (hs : amount μ F (2*t) x ≤ t^dim * C) :
    amount μ (wave μ P F t) r x ≤ r^dim * vol₁ * (M*C) := by
  have ht' := hr.trans_le ht
  refine amount_bound (h.continuous hf _) hr fun y hy => ?_
  refine (wave_bound h hf ht' y hp).trans ?_
  rw [inv_mul_le_iff₀ (by positivity),mul_left_comm (t^dim)]
  exact mul_le_mul_of_nonneg_left ((amount_mono hf (balls hy ht)).trans hs) hm

theorem bound_small (h : Kernel P) (hf : Integrable F μ)
    (ht : 0 < t) (hr : t ≤ r) (hm : 0 ≤ M) (hp : ∀ z, ‖P z‖ ≤ M)
    (hs : amount μ F (2*r) x ≤ r^dim * C) :
    amount μ (wave μ P F t) r x ≤ r^dim * vol₁ * (M*C) := by
  obtain ⟨hi,hb⟩ := amount_integral hf x ht hr
  have hl : IntegrableOn (fun y => ‖wave μ P F t y‖) (ball x r) μ :=
    int_ball (h.continuous hf _).norm x r
  have hi' : Integrable (amount μ F t) (μ.restrict (ball x r)) := hi
  refine (setIntegral_mono_on hl ((hi'.const_mul M).const_mul ((t^dim)⁻¹))
    measurableSet_ball (fun y _ => wave_bound h hf ht y hp)).trans ?_
  rw [integral_const_mul,integral_const_mul,inv_mul_le_iff₀ (by positivity)]
  have hv := volume_pos μ
  have h₁ := hb.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  exact (mul_le_mul_of_nonneg_left h₁ hm).trans_eq (by ring)

theorem bound_scale (h : Kernel P) (hf : Integrable F μ)
    (ht : 0 < t) (hr : 0 < r) (hm : 0 ≤ M) (hp : ∀ z, ‖P z‖ ≤ M)
    (hs : amount μ F (2*max t r) x ≤ (max t r)^dim * C) :
    amount μ (wave μ P F t) r x ≤ r^dim * vol₁ * (M*C) := by
  rcases le_total t r with hl|hl
  · rw [max_eq_right hl] at hs
    exact bound_small h hf ht hl hm hp hs
  rw [max_eq_left hl] at hs
  exact bound_large h hf hr hl hm hp hs

end NonLocalLib.Application.G8.Interior
