module

public import NonLocalLib.Application.E5ParabolicPositive
public import NonLocalLib.Application.E6EulerFlow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularity data for a path restarting from bounded states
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

variable {W : ℝ≥0 → Lp ℝ 1 μ} {P₀ : ℝ≥0 → E → ℝ} {a₀ : ℝ≥0}

def Restarts (μ : Measure E) (F : ℝ≥0 → bounded μ → bounded μ) (W : ℝ≥0 → Lp ℝ 1 μ) : Prop :=
  ∀ a > (0:ℝ≥0), ∃ B w₀, Datum μ B w₀ ∧ ∀ s, W (s+a) = (F s w₀).val

def Values (μ : Measure E) (m : ℝ) (W : ℝ≥0 → Lp ℝ 1 μ) (P₀ : ℝ≥0 → E → ℝ) : Prop :=
  ∀ s > (0:ℝ≥0), Realized μ (field m (W s)) (P₀ s)

namespace Flow
include hf

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem restarted (hw : Restarts μ F W) (ht : 0 < s₀) :
    ∃ B > (0:ℝ), (0 ≤ᵐ[μ] (W s₀ : E → ℝ)) ∧ Cap μ (W s₀) B := by
  obtain ⟨B,w,hb,he⟩ := hw s₀ ht
  rw [← zero_add s₀,he]
  exact ⟨_,hb.pos,hf.bounds hb _⟩

omit [Nontrivial E] [BorelSpace E] in
theorem values (hw : Restarts μ F W) :
    ∃ P₀, Values μ m W P₀ := by
  have hv (s : ℝ≥0) : ∃ v : E → ℝ, 0 < s → Realized μ (field m (W s)) v := by
    by_cases hs : 0 < s
    · obtain ⟨B,_,hx,hb⟩ := hf.restarted hw hs
      obtain ⟨v,hv⟩ := realize (profile_of hf.power hx hb).pressure_bound.1
        (field_range hf.power hx hb)
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun hh => (hs hh).elim⟩
  choose P₀ hP using hv
  exact ⟨P₀,hP⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem identify (hw : Restarts μ F W) (hv : Values μ m W P₀) (ht : 0 < s₀) :
    (fun x => (P₀ s₀ x)^m⁻¹) =ᵐ[μ] W s₀ := by
  obtain ⟨B,_,hx,hb⟩ := hf.restarted hw ht
  filter_upwards [(hv s₀ ht).agree,(profile_of hf.power hx hb).graph] with x hx hy
  rw [hx,hy.2.symm]

end Flow

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem Values.shift (hv : Values μ m W P₀) (ha : 0 < a₀)
    (he : ∀ s, W (s+a₀) = (F s w₀).val) (s : ℝ≥0) :
    Realized μ (field m (F s w₀).val) (P₀ (s+a₀)) := by
  rw [← he]
  exact hv _ (add_pos_of_nonneg_of_pos (by positivity) ha)

end NonLocalLib.Application.E5Parabolic
