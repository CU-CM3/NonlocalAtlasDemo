module

public import NonLocalLib.Application.I3MomentSpectrum
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth compact tests supported in the common open set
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

/-- A bump of integral one translated to the observation point. -/
def window (b : ContDiffBump (0:X)) (x y : X) : ℂ := b.normed volume (y-x)

theorem window_supp (b : ContDiffBump (0:X)) (x : X) :
    Function.support (window b x) ⊆ closedBall x b.rOut := by
  intro y hy
  have hm : y-x ∈ Function.support (b.normed volume) := by
    simpa only [Function.mem_support,window,ne_eq,Complex.ofReal_eq_zero] using hy
  rw [b.support_normed_eq,mem_ball_zero_iff] at hm
  rw [mem_closedBall,dist_eq_norm]
  exact hm.le

theorem window_compact (b : ContDiffBump (0:X)) (x : X) : HasCompactSupport (window b x) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (window_supp b x)

theorem window_smooth (b : ContDiffBump (0:X)) (x : X) : ContDiff ℝ ∞ (window b x) := by
  have h : ContDiff ℝ ∞ (b.normed volume) := b.contDiff_normed
  exact Complex.ofRealCLM.contDiff.comp (h.comp (contDiff_id.sub contDiff_const))

def probe (b : ContDiffBump (0:X)) (x : X) : SchwartzMap X ℂ :=
  (window_compact b x).toSchwartzMap (window_smooth b x)

theorem probe_supp (b : ContDiffBump (0:X)) (x : X) :
    tsupport (probe b x) ⊆ closedBall x b.rOut :=
  closure_minimal (window_supp b x) isClosed_closedBall

theorem probe_inverse (b : ContDiffBump (0:X)) (x ξ : X) :
    𝓕⁻ (probe b x) ξ = wave x ξ * 𝓕⁻ (probe b 0) ξ := by
  simp only [SchwartzMap.fourierInv_coe,inverse]
  rw [← integral_const_mul,← integral_add_left_eq_self (fun y => wave ξ y * probe b x y) x]
  apply integral_congr_ae
  filter_upwards with z
  have he : wave ξ (x+z) = wave x ξ * wave ξ z := by
    rw [show wave ξ (x+z) = wave (x+z) ξ by simp [wave,real_inner_comm],wave_add,
      show wave z ξ = wave ξ z by simp [wave,real_inner_comm]]
  have hw : probe b x (x+z) = probe b 0 z := by
    change window b x (x+z) = window b 0 z
    simp [window]
  rw [he,hw,mul_assoc]

end NonLocalLib.Application.I3.Moment
