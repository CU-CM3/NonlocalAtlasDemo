module

public import NonLocalLib.Application.E5ParabolicSampling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oscillation of the actual trajectory on positive-time cylinders
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Parabolic
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open NonLocalLib.Kernel ImplicitFlow
open E6EulerSpatial E6EulerWeakStep
open E6Continue.Linear E6StepMoment
open E6MildTests E6Conservation E12Energy E5Tests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {x y z : E}
    {a b e j s t h k d c p m w l A B C D L M K H α β δ κ θ ε q r R : ℝ}
    {u v f g φ ψ : E → ℝ}
local notation "dim" => finrank ℝ E
local notation "α₁" => exponent E 1
local notation "bond" => jumps μ 1 c
variable {G P T : Energy (jumps μ 1 c)} {D₁ W₀ W₁ : E → ℝ}

variable {U V : ℕ → E → ℝ} {n i l₀ : ℕ} {τ : ℝ}

variable {b' t₀ t₁ α₀ ξ : ℝ}

open E6Mild E6EulerGrid E6EulerConvergence E6EulerContinuity ContractiveExtension
variable {J : Resolver μ} {F : ℝ≥0 → bounded μ → bounded μ} {w₀ : bounded μ}
    {x₀ y₀ : Lp ℝ 1 μ} {X Y : ℕ → Lp ℝ 1 μ} {s₀ s₁ : ℝ≥0}

variable (hf : Flow μ c m J F) (hb : Datum μ B w₀)

variable (hd : Reduction μ q ε δ)
    (hc : Plan μ c K m⁻¹ q (leftMass μ m⁻¹) κ ε)
    (hw : Cutoffs μ c K) (hr : 0 < R)

theorem in_window (hi : (s₀:ℝ) ∈ Icc (t-L/2) t) (hh : stepSize i ≤ L/4) :
    (index s₀ i : ℝ) * stepSize i ∈ Icc (t-L) t := by
  have hs := sample_bounds s₀ i
  exact ⟨by linarith [stepSize_pos i,hi.1,hs.1],hs.2.trans hi.2⟩

namespace Flow
include hf hb hd hc hw hr

theorem oscillation (ht : span m⁻¹ (B^m) κ R ≤ t)
    (hs : (s₀:ℝ) ∈ Icc (t-interval m⁻¹ (B^m) κ R n/2) t)
    (hs' : (s₁:ℝ) ∈ Icc (t-interval m⁻¹ (B^m) κ R n/2) t) :
    Narrow μ z (radius R n) ((1-δ)^n*(B^m))
      (field m (F s₀ w₀).val) (field m (F s₁ w₀).val) := by
  have ha := Real.rpow_pos_of_pos hb.pos m
  have hi := interval_pos m⁻¹ ha hc.length hr n
  refine field_limit hf.power (hf.mesh s₀ w₀) (hf.mesh s₁ w₀) ?_
  filter_upwards [stepSize_zero.eventually
    (gt_mem_nhds (by positivity : 0 < interval m⁻¹ (B^m) κ R n/4))] with i h
  exact discrete_oscillation hd hc hw hr (stepSize_pos i) ha
    (hf.pressure_track hb (stepSize_pos i)) ht h.le (hf.fields hb (stepSize_pos i))
    (in_window hs h.le) (in_window hs' h.le)

#print axioms oscillation
end Flow

end NonLocalLib.Application.E5Parabolic
