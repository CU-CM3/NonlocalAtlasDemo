module

public import NonLocalLib.Application.G8EquationNear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interior gradient estimates at a distance comparable to the radius
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.WeightedEq
open MeasureTheory Filter Topology Set Metric
open Module Interior Balls Balls.Variational
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
local notation "dim" => finrank ℝ E
local notation "vol₁" => μ.real (ball (0:E) 1)
variable {γ ρ W : E → ℝ} {ι : Type*} [Fintype ι] {p₀ : ι → E} {g : ι → ℝ}
local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
variable {f : Lp ℝ 2 (μ.restrict Ω) × Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω)}

local notation "O" => Ω \ range p₀
local notation "J" => LinearIsometryEquiv.symm (InnerProductSpace.toDual ℝ E)

variable [Nontrivial E]
variable {D : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E]
    [Nontrivial E] in
theorem smaller_balls (hr : 0 < r) (hd : dist q z = r/2) (hc : c ≤ 1/16)
    (hx : x ∈ ball q (r/8)) :
    closedBall x (2*(c*r)) ⊆ ball q (r/4) ∧ ball x (2*(c*r)) ⊆ ball z r := by
  have he : closedBall x (2*(c*r)) ⊆ ball q (r/4) := by
    intro y hy
    rw [mem_ball]
    linarith [dist_triangle y x q,mem_ball.mp hx,mem_closedBall.mp hy,
      mul_le_mul_of_nonneg_right hc hr.le]
  refine ⟨he,fun y hy => ?_⟩
  rw [mem_ball]
  linarith [dist_triangle y q z,mem_ball.mp (he (ball_subset_closedBall hy))]

theorem rescale (μ : Measure E) [μ.IsAddHaarMeasure] (hD : 0 < D) :
    ∃ M > (0:ℝ), ∀ {u F : E → ℝ} {G : E → E →L[ℝ] ℝ} {z q : E} {r : ℝ},
      0 < r → dist q z = r/2 →
      Weak μ (ball q (r/4)) u G F →
      (∀ᵐ y ∂μ.restrict (ball q (r/4)), ‖F y‖ ≤ 4*D/r * ‖G y‖) →
      ContinuousOn (precise μ G) (ball q (r/8)) →
      ∀ x ∈ ball q (r/8), ‖precise μ G x‖ ≤ M * amount μ G r z / r^dim := by
  obtain ⟨L,hL,δ,hδ,hg⟩ := gradient_bound μ
  let c := min (1/16) (δ/(4*D))
  have hc : 0 < c := by unfold c; positivity
  have he : c * (4*D) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨L / c^dim,by positivity,?_⟩
  intro u F G z q r hr hd hw hf hP
  apply pointwise_on_open (μ:=μ) isOpen_ball hP.norm continuousOn_const
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (average_points hw.grad)] with x hx hx'
  obtain ⟨hi,hj⟩ := smaller_balls hr hd (show c ≤ 1/16 from min_le_left _ _) hx
  have ht : c*r * (4*D/r) ≤ δ := by
    rw [mul_assoc,mul_div_cancel₀ _ hr.ne']
    exact he
  rw [precise_of_tendsto hx']
  apply (hg hw (by positivity) hf hx' (mul_pos hc hr) ht hi).trans
  apply (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (amount_mono hw.grad hj) (by positivity)) hL.le).trans_eq
  rw [mul_pow]
  field_simp

end NonLocalLib.Application.G8.WeightedEq
