module

public import NonLocalLib.Application.E3MeasurePotential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Recover the mass cost from a Wolff annulus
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

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}


variable [IsFiniteMeasure ν]
omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem charge_le (hp : 1 < p) (hs : 0 < σ) (hr : 0 < r)
    (h : FiniteW ν p σ o (4*r)) (hl : 0 < l) (hl' : l ≤ 1/4) :
    charge ν p σ o r ≤ (2*enlargement (dim E) p)*
      (wolff ν p σ o (4*r) - wolff ν p σ o (l*(4*r))) := by
  let A := enlargement (dim E) p
  have hA : 0 < A := by unfold A enlargement;positivity
  have h₀ : 0 < 2*r := by positivity
  have h₁ : 2*r ≤ 4*r := by linarith
  have hi : Integrable (density ν p σ o) (volume.restrict (Ioc (2*r) (4*r))) :=
    IntegrableOn.mono_set h (Ioc_subset_Ioc h₀.le le_rfl)
  have hb : ∀ t ∈ Ioc (2*r) (4*r),
      charge ν p σ o r ≤ (A*(4*r))*density ν p σ o t := by
    intro t ht
    have ht₀ := h₀.trans ht.1
    have h₂ := enlarge_packet (show 0 ≤ dim E from Nat.cast_nonneg _)
      hp hs hr ht.1.le ht.2 measureReal_nonneg
      (measureReal_mono (μ := ν) (ball_subset_ball ht.1.le : ball o (2*r) ⊆ ball o t))
    refine h₂.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hA.le
    unfold density
    rw [← mul_div_assoc,le_div_iff₀ ht₀,mul_comm _ t]
    exact mul_le_mul_of_nonneg_right ht.2 (packet_nn _ _ _ ht₀ measureReal_nonneg)
  have h₃ := setIntegral_mono_on (integrable_const (charge ν p σ o r))
    (hi.const_mul _) measurableSet_Ioc hb
  rw [setIntegral_const,smul_eq_mul,volume_real_Ioc,max_eq_left (sub_nonneg.mpr h₁),
    integral_const_mul] at h₃
  have h₄ := h.part (by positivity : 0 ≤ l*(4*r))
    (show l*(4*r) ≤ 2*r by nlinarith) h₁
  apply le_of_mul_le_mul_left _ h₀
  change 2*r*charge ν p σ o r ≤ 2*r*(2*A*_)
  linarith only [h₃,mul_le_mul_of_nonneg_left h₄ (show 0 ≤ A*(4*r) by positivity)]

end NonLocalLib.Application.E3.MeasureData
