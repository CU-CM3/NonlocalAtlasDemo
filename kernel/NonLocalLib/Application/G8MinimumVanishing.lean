module

public import NonLocalLib.Application.G8MinimumTails
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decay of the full price of cutting out one label
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}


open scoped ContDiff
variable {γ : E → ℝ} {a b s L R : ℝ} {ι : Type*} {p : ι → E}

def loss (a r : ℝ) (γ u : E → ℝ) (G : E → E →L[ℝ] ℝ) (x : E) :=
  u x ^ 2 + γ x * ‖G x‖^2 + (r ^ (a+2))⁻¹ * u x ^ 2

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem loss_int (H : Weighted μ Ω γ u G) :
    IntegrableOn (loss a r γ u G) Ω μ :=
  (H.value.integrable_sq.add H.integrable).add (H.value.integrable_sq.const_mul _)

variable [μ.IsAddHaarMeasure] [Nontrivial E]

theorem costs_vanish (ho : IsOpen Ω) (Z : Label μ Ω γ z a L R)
    (H : Weighted μ Ω γ u G) (ha : (finrank ℝ E : ℝ) < a+2) (ht : trace μ u z = 0) :
    Tendsto (fun r => ∫ x in ball z r, loss a r γ u G x ∂μ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hz : z ∈ Ω := Z.interior (mem_ball_self Z.positive)
  have hv := tails ho H.value.integrable_sq hz
  have hg := tails ho H.integrable hz
  have hs := (hv.add hg).add (hg.const_mul (decayC μ a L))
  rw [mul_zero,add_zero,add_zero] at hs
  have he : Iio R ∈ 𝓝[>] (0:ℝ) := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds Z.positive)
  apply squeeze_zero' _ _ hs
  · filter_upwards [self_mem_nhdsWithin,he] with r hr hr'
    have hw := restrict_w H (Z.subset (mem_Iio.mp hr').le)
    apply integral_nonneg_of_ae
    filter_upwards [hw.nonneg] with x hx
    have ht' : 0 < r := hr
    unfold loss
    positivity
  filter_upwards [self_mem_nhdsWithin,he] with r hr hr'
  have hr₀ : 0 < r := hr
  have hR := (mem_Iio.mp hr').le
  have hw := restrict_w H (Z.subset hR)
  have hi : IntegrableOn (fun x => u x ^ 2 + γ x * ‖G x‖^2) (ball z r) μ :=
    hw.value.integrable_sq.add hw.integrable
  unfold loss
  rw [integral_add hi
    (hw.value.integrable_sq.const_mul _),integral_add hw.value.integrable_sq hw.integrable,
    integral_const_mul]
  apply add_le_add le_rfl
  rw [inv_mul_le_iff₀ (Real.rpow_pos_of_pos hr₀ _),← mul_assoc,mul_comm _ (decayC _ _ _)]
  exact local_cost Z H ha ht hr₀ hR

end NonLocalLib.Application.G8.Balls.Variational
