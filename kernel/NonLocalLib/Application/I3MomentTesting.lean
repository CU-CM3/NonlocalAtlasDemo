module

public import NonLocalLib.Application.I3MomentRegularize
public import NonLocalLib.Application.I3MomentProbe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint vanishing tested on smooth compactly supported functions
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

/-- Vanishing of a tempered distribution on an open set. -/
def Off (T : TemperedDistribution X ℂ) (Ω : Set X) :=
  ∀ φ : SchwartzMap X ℂ, HasCompactSupport (φ : X → ℂ) → tsupport φ ⊆ Ω → T φ = 0

/-- The action of (-Δ)^s on a Schwartz test. Mathlib uses cycles
instead of angular frequency, so the multiplier is (2π‖ξ‖)^(2s). -/
def fractional (h : MemSobolev (-r) 2 T) (s : ℝ) (φ : SchwartzMap X ℂ) : ℂ :=
  ∫ ξ, weighted (2*s) (regularized h φ) ξ

def FractionalOff (h : MemSobolev (-r) 2 T) (s : ℝ) (Ω : Set X) :=
  ∀ φ : SchwartzMap X ℂ, HasCompactSupport (φ : X → ℂ) →
    tsupport φ ⊆ Ω → fractional h s φ = 0

theorem translated (h : MemSobolev (-r) 2 T) (b : ContDiffBump (0:X)) (x : X) :
    𝓕⁻ (regularized h (probe b 0)) x = T (probe b x) := by
  rw [inverse,dual h]
  simp_rw [regularized,probe_inverse b x]
  apply integral_congr_ae
  filter_upwards with ξ
  ring

theorem translated_frac (h : MemSobolev (-r) 2 T) (s : ℝ) (b : ContDiffBump (0:X)) (x : X) :
    𝓕⁻ (weighted (2*s) (regularized h (probe b 0))) x = fractional h s (probe b x) := by
  rw [inverse,fractional]
  simp_rw [weighted,regularized,probe_inverse b x]
  apply integral_congr_ae
  filter_upwards with ξ
  ring

theorem probe_zero [NeZero n] {h : MemSobolev (-r) 2 T}
    (hs : 0 < s) (hs' : s < 1) (h₀ : Off T Ω) (h₁ : FractionalOff h s Ω)
    {V : Set X} (ho : IsOpen V) (hne : V.Nonempty)
    (b : ContDiffBump (0:X)) (hV : ∀ x ∈ V, closedBall x b.rOut ⊆ Ω) :
    regularized h (probe b 0) =ᵐ[volume] 0 := by
  have ht : 2*s ∈ Ioo (0:ℝ) 2 := ⟨by positivity,by linarith⟩
  have hi := regularized_int h (probe b 0)
  refine separate hi (silent_unique ht hi (regularized_weighted h _ ht) ho hne ?_ ?_)
  · intro x hx
    rw [translated]
    exact h₀ _ (window_compact b x) ((probe_supp b x).trans (hV x hx))
  · intro x hx
    rw [translated_frac]
    exact h₁ _ (window_compact b x) ((probe_supp b x).trans (hV x hx))

end NonLocalLib.Application.I3.Moment
