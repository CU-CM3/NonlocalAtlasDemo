module

public import NonLocalLib.Application.E3MeasureUpper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Change the center of the exterior integral
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.MeasureData
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


variable {g L : ℝ} {J : E → ℝ}

open TestSplit

variable {ρ τ : ℝ}

open E4.Bound
variable {c δ₀ lam U T₀ W P X Y₀ G h z : ℝ}
variable {K₀ : E → E → ℝ}

variable [Nontrivial E]

variable {θ α : ℝ}

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}

omit [NormedSpace ℝ E] in
theorem move_tail (hr : 0 < r) (hx : x ∈ ball o (r/4)) (ha : 0 < a)
    (hu : Remote μ p a u) :
    (∫ y in (ball x (r/2))ᶜ, far p a u x y ∂μ) ≤
      2^a * (∫ y in (ball o (r/4))ᶜ, far p a u o y ∂μ) := by
  have ho : 0 < r/4 := by positivity
  have hi : (ball x (r/2))ᶜ ⊆ (ball o (r/4))ᶜ := by
    apply compl_subset_compl.mpr
    intro y hy
    rw [mem_ball] at hy hx ⊢
    linarith only [hy,hx,dist_triangle_right y x o]
  have hh := hu o _ ho
  have hj := setIntegral_mono_set (show IntegrableOn (far p a u o) _ μ from hh)
    (Eventually.of_forall (far_nn _ _ _ _)) (Eventually.of_forall hi)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hj (by positivity))
  rw [← integral_const_mul]
  have hm := (show IntegrableOn (far p a u o) _ μ from hh).mono_set hi
  apply setIntegral_mono_on (hu x _ (half_pos hr)) (Integrable.const_mul hm _)
    measurableSet_ball.compl
  intro y hy
  have h₀ := dist_out (hi hy)
  have h₁ := dist_out hy
  have h₂ : ‖o-y‖/2 ≤ ‖x-y‖ := by
    rw [← dist_eq_norm,← dist_eq_norm]
    rw [← dist_eq_norm] at h₁
    rw [mem_ball] at hx
    linarith only [hr,h₁,hx,dist_triangle o x y,dist_comm x o]
  have h₃ := rpow_le_rpow_of_nonpos (half_pos (ho.trans_le h₀))
    h₂ (neg_nonpos.mpr ha.le)
  rw [div_rpow (norm_nonneg _) two_pos.le,Real.rpow_neg two_pos.le,div_inv_eq_mul] at h₃
  unfold far radial
  exact (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ |u y|^(p-1))).trans_eq (by ring)

end NonLocalLib.Application.E3.MeasureData
