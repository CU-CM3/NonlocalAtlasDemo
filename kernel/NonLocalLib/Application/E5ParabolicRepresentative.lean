module

public import NonLocalLib.Application.E5ParabolicBounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise representatives with the same smoothing bound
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

variable {T₀ : ContractiveExtension.Flow (bounded μ)}

variable {H₀ : ℝ≥0 → ℝ}

def Representative (μ : Measure E) (x₀ : Lp ℝ 1 μ)
    (W : ℝ≥0 → Lp ℝ 1 μ) (α : ℝ) (H₀ : ℝ≥0 → ℝ) : Prop :=
  ∃ u : ℝ≥0 → E → ℝ,
    (∀ t > (0:ℝ≥0), u t =ᵐ[μ] W t ∧ ∀ x, |u t x| ≤ H₀ t) ∧
    (0 ≤ x₀ → OnStrips α u ∧
      ∀ t > (0:ℝ≥0), ∀ x, 0 ≤ u t x ∧ (x₀ ≠ 0 → 0 < u t x))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem smoothing_cap (hB : 0 ≤ B)
    (h : eLpNorm (⇑x₀) ⊤ μ ≤ ENNReal.ofReal B) : Cap μ x₀ B := by
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)] at h
  filter_upwards [ae_le_eLpNormEssSup (f:=(x₀ : E → ℝ)) (μ:=μ)] with x hx
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hx.trans h)
  rwa [toReal_eNorm,Real.norm_eq_abs,ENNReal.toReal_ofReal hB] at he

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem signed_values (hx : ¬0 ≤ x₀)
    (hB : ∀ t > (0:ℝ≥0), 0 ≤ H₀ t) (h : ∀ t > (0:ℝ≥0), Cap μ (W t) (H₀ t)) :
    Representative μ x₀ W α H₀ := by
  refine ⟨fun t x => if |W t x| ≤ H₀ t then W t x else 0,?_,fun hz => (hx hz).elim⟩
  intro t ht
  constructor
  · filter_upwards [h t ht] with x hx
    exact ite_eq_left hx
  intro x
  change |if |W t x| ≤ H₀ t then W t x else 0| ≤ H₀ t
  split
  · assumption
  rw [abs_zero]
  exact hB t ht

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem lifted_range (hm : 0 < m) (hb : 0 ≤ B) (hs : 0 ≤ᵐ[μ] (x₀ : E → ℝ))
    (hB : Cap μ x₀ B) (hv : Realized μ (field m x₀) v) (x : E) :
    (v x)^m⁻¹ ∈ Icc (0:ℝ) B := by
  have h := hv.range x (field_range hm hs hB)
  exact ⟨Real.rpow_nonneg h.1 _,
    (Real.rpow_le_rpow h.1 h.2 (inv_pos.mpr hm).le).trans_eq (Real.rpow_rpow_inv hb hm.ne')⟩

end NonLocalLib.Application.E5Parabolic
