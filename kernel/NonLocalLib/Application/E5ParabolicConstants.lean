module

public import NonLocalLib.Application.E5ParabolicInverse
public import NonLocalLib.Application.E5ParabolicOscillationLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed universal constants for every positive-time strip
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

omit [BorelSpace E] [Nontrivial E] in
theorem short_plan (μ : Measure E) [μ.IsAddHaarMeasure] (hc : 0 < c) (hK : 0 < K)
    (hpq : PowerPair p q) (hB : 0 < B) (hM : 0 < M) :
    ∃ κ ε, κ ≤ M ∧ Plan μ c K p q B κ ε := by
  have he := expense_pos μ hc hK
  let κ := min M (B/2/expense μ c K)
  have hk : 0 < κ := by unfold κ; positivity
  obtain ⟨ε,h⟩ := plan_for μ hc hK hpq hB hk ((le_div_iff₀ he).mp (min_le_right _ _))
  exact ⟨κ,ε,min_le_left _ _,h⟩

structure Constants (μ : Measure E) (c m : ℝ) where
  K : ℝ
  κ : ℝ
  q : ℝ
  ε : ℝ
  δ : ℝ
  α : ℝ
  power : 0 < m
  windows : Cutoffs μ c K
  plan : Plan μ c K m⁻¹ q (leftMass μ m⁻¹) κ ε
  reduce : Reduction μ q ε δ
  exponent : α ∈ Ioo (0:ℝ) 1
  decay : 1-δ ≤ fraction m⁻¹ ^ α

theorem constants (μ : Measure E) [μ.IsAddHaarMeasure] (hc : 0 < c) (hm : 0 < m) :
    Nonempty (Constants μ c m) := by
  obtain ⟨K,hK,hW⟩ := cutoffs μ c
  have hp := inv_pos.mpr hm
  obtain ⟨κ,ε,_,hP⟩ := short_plan μ hc hK (pair hp) (leftMass_pos μ hp) one_pos
  obtain ⟨δ,hD⟩ := reduction μ (max 1 (m⁻¹)⁻¹) hP.gain
  obtain ⟨α,ha,h⟩ := select_exponent (fraction_pos m⁻¹) hD.shrink.2
  exact ⟨⟨K,κ,_,ε,δ,α,hm,hW,hP,hD,ha,h⟩⟩

namespace Constants
variable (U₀ : Constants μ c m)

def rate := U₀.α * min m⁻¹ 1

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem rate_mem : U₀.rate ∈ Ioo (0:ℝ) 1 :=
  exponent_mem (inv_pos.mpr U₀.power) U₀.exponent

def lengthScale (A t : ℝ) := t / (U₀.κ*A^(m⁻¹-1))

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem length_pos (hA : 0 < A) (ht : 0 < t) : 0 < U₀.lengthScale A t := by
  have := U₀.plan.length
  unfold lengthScale
  positivity

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem length_exact (hA : 0 < A) :
    span m⁻¹ A U₀.κ (U₀.lengthScale A t) = t :=
  mul_div_cancel₀ _ (mul_pos U₀.plan.length (Real.rpow_pos_of_pos hA _)).ne'

end Constants

end NonLocalLib.Application.E5Parabolic
