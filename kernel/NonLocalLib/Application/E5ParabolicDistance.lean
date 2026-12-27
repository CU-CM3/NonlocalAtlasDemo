module

public import NonLocalLib.Application.E5ParabolicConstants
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space-time neighborhoods inside the intrinsic cylinders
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

variable (Z : Constants μ c m) {v₀ v₁ : E → ℝ}

def separation (s₀ s₁ : ℝ≥0) (x y : E) := max |(s₀:ℝ)-s₁| (dist x y)

omit [MeasurableSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem separation_eq (s₀ s₁ : ℝ≥0) (x y : E) :
    separation s₀ s₁ x y = dist (s₀,x) (s₁,y) := by
  rw [Prod.dist_eq]
  rfl

omit [MeasurableSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem separation_nn (s₀ s₁ : ℝ≥0) (x y : E) : 0 ≤ separation s₀ s₁ x y :=
  (abs_nonneg _).trans (le_max_left _ _)

omit [MeasurableSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem separation_zero (hd : separation s₀ s₁ x y = 0) : s₀ = s₁ ∧ x = y := by
  rw [separation_eq,dist_eq_zero,Prod.mk.injEq] at hd
  exact hd

omit [MeasurableSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem nearby (hp : 0 < p) (hr : 0 < R) (ht : span p A κ R = t)
    (hd : separation s₀ s₁ x y ≤ fraction p ^ n * min (R/2) (t/2)) :
    let T := max (s₀:ℝ) (s₁:ℝ)
    (s₀:ℝ) ∈ Icc (T-interval p A κ R n/2) T ∧
    (s₁:ℝ) ∈ Icc (T-interval p A κ R n/2) T ∧ y ∈ ball x (radius R n) := by
  have h₀ := pow_pos (fraction_pos p) n
  have h₁ := (le_max_left _ _).trans hd
  have h₂ := (le_max_right _ _).trans hd
  have h₃ : |(s₀:ℝ)-s₁| ≤ interval p A κ R n/2 := by
    rw [interval,ht,mul_div_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) h₀.le)
  refine ⟨⟨?_,le_max_left _ _⟩,⟨?_,le_max_right _ _⟩,?_⟩
  · rw [sub_le_iff_le_add]
    exact max_le (le_add_of_nonneg_right ((abs_nonneg _).trans h₃))
      (by linarith only [(abs_le.mp h₃).1])
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith only [(abs_le.mp h₃).2])
      (le_add_of_nonneg_right ((abs_nonneg _).trans h₃))
  rw [mem_ball,dist_comm,radius]
  refine (h₂.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) h₀.le)).trans_lt ?_
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (half_lt_self hr) h₀)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (fraction_pos p).le
      (fraction_le hp) n) hr.le)

end NonLocalLib.Application.E5Parabolic
