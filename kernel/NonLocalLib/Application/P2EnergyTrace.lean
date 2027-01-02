module

public import NonLocalLib.Application.P2ElasticRate
public import NonLocalLib.Kernel.InitialTraceBalance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P2 · An initial trace criterion for the external work identity
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Energy

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.EdgeKernel NonLocalLib.Kernel.Interaction Function

open NonLocalLib.Application.P2.Body NonLocalLib.Kernel.PairEnergy

variable {μ : Measure Vec3} [IsFiniteMeasure μ]

namespace Path

variable {p : Path μ} {t : ℝ}

def K (p : Path μ) (s : ℝ) := ∫ x, p.motionEnergy s x ∂μ
def Φ (p : Path μ) (s : ℝ) := ∫ x, p.strain s x ∂μ

def Balance (p : Path μ) (t : ℝ) : Prop :=
  (∫ s in (0:ℝ)..t, p.external s) = p.K t + p.Φ t

variable (h : p.Regular)
include h

theorem initial_trace (ht : 0 < t) (hi : IntervalIntegrable p.external volume 0 t) :
    Tendsto p.total (𝓝[>] (0:ℝ)) (𝓝 (p.total t - ∫ s in (0:ℝ)..t, p.external s)) ∧
    ((∫ s in (0:ℝ)..t, p.external s) = p.total t - p.total 0 ↔
      Tendsto p.total (𝓝[>] (0:ℝ)) (𝓝 (p.total 0))) :=
  NonLocalLib.Kernel.InitialTrace.trace_balance ht hi (fun _ hs => total_deriv h hs.1)

theorem zero_data (ht : 0 < t) (hi : IntervalIntegrable p.external volume 0 t)
    (hk : p.K 0 = 0) (hw : p.Φ 0 = 0) :
    p.Balance t ↔ Tendsto p.total (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have he := (initial_trace h ht hi).2
  have h₀ : p.total 0 = 0 := by
    change (∫ x, p.motionEnergy 0 x ∂μ) = 0 at hk
    change (∫ x, p.strain 0 x ∂μ) = 0 at hw
    rw [split h le_rfl,hk,hw,add_zero]
  rw [h₀,sub_zero,split h ht.le] at he
  exact he

theorem energy_bounds {m M : ℝ} (ht : 0 ≤ t)
    (hr : ∀ᵐ x ∂μ, p.ρ x ∈ Icc m M) :
    m/2 * ‖p.V t‖ ^ 2 ≤ p.K t ∧ p.K t ≤ M/2 * ‖p.V t‖ ^ 2 := by
  have he : ‖p.V t‖ ^ 2 = ∫ x, ‖p.v t x‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h.velocity t ht] with x hx
    rw [hx,real_inner_self_eq_norm_sq]
  rw [he,← integral_const_mul,← integral_const_mul]
  have hv := (square h ht).norm.integrable_sq
  constructor
  · apply integral_mono_ae (hv.const_mul _) (kinetic_int h ht)
    filter_upwards [hr] with x hx
    change m/2 * ‖p.v t x‖^2 ≤ p.ρ x * ‖p.v t x‖^2/2
    nlinarith [mul_le_mul_of_nonneg_right hx.1 (sq_nonneg ‖p.v t x‖)]
  · apply integral_mono_ae (kinetic_int h ht) (hv.const_mul _)
    filter_upwards [hr] with x hx
    change p.ρ x * ‖p.v t x‖^2/2 ≤ M/2 * ‖p.v t x‖^2
    nlinarith [mul_le_mul_of_nonneg_right hx.2 (sq_nonneg ‖p.v t x‖)]

end Path

end NonLocalLib.Application.P2.Energy
