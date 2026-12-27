module

public import NonLocalLib.Application.I3MomentProbe
public import NonLocalLib.Application.C10Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every frequency survives sufficiently small test bumps
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I3.Moment
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace FourierTransform
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t : ℝ} {k : ℕ}
local notation "X" => Space n

variable {u g : Space n → ℝ} {w f : Space n → ℂ}
variable {x y v c : Space n} {Ω : Set (Space n)}

open E6Continue.Spectral E6Conservation E12Energy
open scoped ComplexConjugate
variable {σ : ℝ} {ξ z : Space n}

open scoped SchwartzMap ContDiff
open TemperedDistribution
variable {T : TemperedDistribution (Space n) ℂ} {φ : SchwartzMap (Space n) ℂ}

open C10.Average (bump radius)

theorem shrink (n : ℕ) :
    Tendsto (fun k => (bump n k).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem transform_limit (ξ : X) :
    Tendsto (fun k => 𝓕⁻ (probe (bump n k) 0) ξ) atTop (𝓝 1) := by
  let g := fun y => wave ξ (-y)
  have hc : Continuous g := wave_cont.comp (continuous_const.prodMk continuous_neg)
  have hl := ContDiffBump.convolution_tendsto_right_of_continuous
    (μ:=volume) (φ:=bump n) (shrink n) hc 0
  rw [show g 0 = 1 by simp [g,wave]] at hl
  refine hl.congr' (Eventually.of_forall fun k => ?_)
  simp only [SchwartzMap.fourierInv_coe,inverse]
  unfold convolution
  apply integral_congr_ae
  filter_upwards with y
  change (bump n k).normed volume y • g (0-y) = wave ξ y * window (bump n k) 0 y
  simp [g,window,Complex.real_smul,mul_comm]

theorem probe_detects {g : X → ℂ}
    (hz : ∀ᶠ k in atTop, ∀ᵐ ξ : X, g ξ * 𝓕⁻ (probe (bump n k) 0) ξ = 0) :
    g =ᵐ[volume] 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hz
  have h : ∀ k : ℕ, ∀ᵐ ξ : X, N ≤ k → g ξ * 𝓕⁻ (probe (bump n k) 0) ξ = 0 := by
    intro k
    by_cases he : N ≤ k
    · exact (hN k he).mono (fun _ hy _ => hy)
    simp [he]
  filter_upwards [ae_all_iff.mpr h] with ξ hξ
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop N).and
    ((transform_limit ξ).eventually_ne one_ne_zero)).exists
  exact (mul_eq_zero.mp (hξ k hk)).resolve_right hk'

end NonLocalLib.Application.I3.Moment
