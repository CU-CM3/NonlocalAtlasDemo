module

public import NonLocalLib.Application.E5ParabolicGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifting one endpoint of a pressure band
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

variable (hd : Reduction μ q ε δ)

def ceiling (b A δ j : ℝ) := if j = 1 then b else b-δ*A

theorem Side.bounds (hs : Side b A e j) (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hA : 0 < A) (hb : A ≤ b) :
    ceiling b A δ j ∈ Icc (b/2) b ∧ (1-δ)*A ≤ ceiling b A δ j := by
  have h₁ := mul_pos hd hA
  have h₂ := mul_le_mul_of_nonneg_right hd' hA.le
  rcases hs with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num [ceiling] <;> constructor
    <;> try constructor
  all_goals linarith

theorem Side.narrow (hs : Side b A e j) (h : t ∈ Icc (b-A) b)
    (hi : δ*A ≤ j*(t-e)) : t ∈ Icc (ceiling b A δ j-(1-δ)*A) (ceiling b A δ j) := by
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [ceiling] <;>
    constructor <;> linarith [h.1,h.2]

theorem Side.previous {e' j' : ℝ} (hs : Side (ceiling b A δ j) ((1-δ)*A) e' j')
    (hd : 0 < δ) (hA : 0 < A) :
    ∃ a, Side b A a j' ∧ ∀ w : ℝ, j'*(w-a)-δ*A ≤ j'*(w-e') := by
  have h := mul_pos hd hA
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨b-A,.inl ⟨rfl,rfl⟩,fun w => ?_⟩
    unfold ceiling
    split <;> linarith
  refine ⟨b,.inr ⟨rfl,rfl⟩,fun w => ?_⟩
  unfold ceiling
  split <;> linarith

namespace Reduction
include hd
omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem shrink : 1-δ ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith [hd.pos,hd.cap]

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem close_tails (hε : 0 < ε) (hr : 0 < R) (hA : 0 < A) :
    ε * (A/R) + δ*A*(tailC μ/(R/8)) ≤ ε * ((1-δ)*A/(R/8)) := by
  have hx := mul_le_mul_of_nonneg_left hd.cap hε.le
  suffices ε+δ*tailC μ*8 ≤ ε*((1-δ)*8) by
    have h := mul_le_mul_of_nonneg_right this (div_nonneg hA.le hr.le)
    convert h using 1 <;> ring
  linarith only [hε,hx,hd.tails]

end Reduction

end NonLocalLib.Application.E5Parabolic
