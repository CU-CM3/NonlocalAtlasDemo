module

public import NonLocalLib.Application.E5ParabolicModulus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive mass seen by a smooth test centered at any given point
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

def observed (φ : E → ℝ) (x₀ : Lp ℝ 1 μ) := E5Tests.dual μ x₀ φ

omit [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem observed_int (hw : Cutoff μ c K R z φ) (x₀ : Lp ℝ 1 μ) :
    Integrable (fun x => x₀ x * φ x) μ :=
  (L1.integrable_coeFn _).mul_bdd hw.smooth.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hw.range x).1]
      exact (hw.range x).2)

omit [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem observed_cont (hw : Cutoff μ c K R z φ) :
    Continuous (observed φ : Lp ℝ 1 μ → ℝ) := by
  refine (show LipschitzWith 1 (observed φ : Lp ℝ 1 μ → ℝ) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [NNReal.coe_one,one_mul,Real.dist_eq,E6EulerComparison.dist_eq,OrderGap.distance,
    observed,observed,E5Tests.dual,E5Tests.dual,← integral_sub (observed_int hw f) (observed_int hw g)]
  refine (abs_integral_le_integral_abs).trans ?_
  apply integral_mono ((observed_int hw f).sub (observed_int hw g)).abs
    ((L1.integrable_coeFn f).sub (L1.integrable_coeFn g)).abs
  intro x
  change |f x * φ x - g x * φ x| ≤ |f x - g x|
  rw [← sub_mul,abs_mul,abs_of_nonneg (hw.range x).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hw.range x).2

omit [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem capture (hw : Cutoffs μ c K) (z : E)
    (hx : 0 ≤ᵐ[μ] (x₀ : E → ℝ)) (hm : 0 < ∫ x, x₀ x ∂μ) :
    ∃ R > (0:ℝ), ∃ φ, Cutoff μ c K R z φ ∧ 0 < observed φ x₀ := by
  by_contra! hn
  choose φ hφ using fun n : ℕ => hw (4*((n:ℝ)+1)) (by positivity) z
  have he (n : ℕ) : ∀ᵐ x ∂μ, x₀ x * φ n x = 0 := by
    have hi : 0 ≤ᵐ[μ] fun x => x₀ x * φ n x :=
      hx.mono fun x hx => mul_nonneg hx ((hφ n).range x).1
    exact (integral_eq_zero_iff_of_nonneg_ae hi (observed_int (hφ n) x₀)).mp
      (le_antisymm (hn _ (by positivity) _ (hφ n)) (integral_nonneg_of_ae hi))
  apply hm.ne'
  apply integral_eq_zero_of_ae
  filter_upwards [ae_all_iff.mpr he] with x hx
  obtain ⟨n,hn⟩ := exists_nat_gt (dist x z)
  specialize hx n
  have h₀ := (hφ n).inside x (by linarith)
  rw [h₀,mul_one] at hx
  exact hx

end NonLocalLib.Application.E5Parabolic
