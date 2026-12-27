module

public import NonLocalLib.Application.E5ParabolicTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two simultaneous almost-everywhere limits retain the spatial bound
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

variable {F G₀ : E → ℝ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem Narrow.limit
    (hu : ∀ᵐ x ∂μ, Tendsto (fun n => U n x) atTop (𝓝 (u x)))
    (hv : ∀ᵐ x ∂μ, Tendsto (fun n => V n x) atTop (𝓝 (v x)))
    (hn : ∀ᶠ n in atTop, Narrow μ z R L (U n) (V n)) :
    Narrow μ z R L u v := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 hn
  have h (n : ℕ) : ∃ S : Set E, (∀ᵐ x ∂μ, x ∈ S) ∧
      ∀ x ∈ S, x ∈ ball z R → ∀ y ∈ S, y ∈ ball z R →
        dist (U (n+k) x) (V (n+k) y) ≤ L := hk _ (Nat.le_add_left k n)
  choose S hS h₁ using h
  refine ⟨{x | (∀ n, x ∈ S n) ∧ Tendsto (fun n => U n x) atTop (𝓝 (u x)) ∧
    Tendsto (fun n => V n x) atTop (𝓝 (v x))},
    (ae_all_iff.mpr hS).and (hu.and hv),?_⟩
  intro x hx hx' y hy hy'
  have h₂ := (hx.2.1.dist hy.2.2).comp (tendsto_add_atTop_nat k)
  exact le_of_tendsto h₂ (Eventually.of_forall fun n =>
    h₁ n x (hx.1 n) hx' y (hy.1 n) hy')

end NonLocalLib.Application.E5Parabolic
