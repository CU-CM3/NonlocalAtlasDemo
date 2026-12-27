module

public import NonLocalLib.Application.I3MomentTesting
public import NonLocalLib.Application.I3MomentApproximate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I3 · Simultaneous vanishing for all real Sobolev orders

The Fourier multiplier and the distributional tests follow the published definitions
on pp. 4 and 7. A countable approximate identity avoids an uncountable intersection
of exceptional null sets. The proof uses the calibrated symmetric difference at
positive distance from the support. The original field can have arbitrary Sobolev order.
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

theorem spectrum_zero (h : MemSobolev (-r) 2 T) (hz : spectrum h =ᵐ[volume] 0) : T = 0 := by
  apply DFunLike.ext
  intro φ
  rw [dual h]
  refine (integral_congr_ae (g:=fun _ => (0:ℂ)) ?_).trans (integral_zero _ _)
  filter_upwards [hz] with ξ hξ
  rw [hξ,Pi.zero_apply,zero_mul]

open C10.Average (bump)

-- claim: I3-t1-2@1
/-- Theorem 1.2, PDF p. 5. A distribution in H^(-r) for any real r,
vanishing together with its fractional Laplacian on a nonempty open
set, is zero. Vanishing is tested against all smooth compactly
supported functions there. The negative-order case is reached by
testing with arbitrarily narrow translates, without a global
integrability or smoothness assumption on the distribution. -/
theorem unique_continuation [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (h : MemSobolev (-r) 2 T) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (h₀ : Off T Ω) (h₁ : FractionalOff h s Ω) : T = 0 := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨R,hR,hb⟩ := Metric.isOpen_iff.mp ho x hx
  refine spectrum_zero h (probe_detects ?_)
  filter_upwards [(shrink n).eventually (gt_mem_nhds (half_pos hR))] with k hk
  change (bump n k).rOut < R/2 at hk
  have hV : ∀ y ∈ ball x (R/2), closedBall y (bump n k).rOut ⊆ Ω := by
    intro y hy z hz
    have he := dist_triangle z y x
    rw [mem_ball] at hy
    rw [mem_closedBall] at hz
    exact hb (mem_ball.mpr (by linarith))
  exact probe_zero hs hs' h₀ h₁ isOpen_ball (nonempty_ball.mpr (half_pos hR)) (bump n k) hV

#print axioms unique_continuation

end NonLocalLib.Application.I3.Moment
