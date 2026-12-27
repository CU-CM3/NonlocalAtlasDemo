module

public import NonLocalLib.Application.E3LowerStartTail
public import NonLocalLib.Application.E3LowerStartMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Lower starting level and initial tail of the approximating solution
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Lower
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

omit [Nontrivial E]

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem floor_bound (hp : 1 < p) (hs : 0 < σ) (hP : 0 < P)
    (hh : SubHigh μ p σ L P) (hu : Solution μ Ω p (dim E+σ) L K₀ f u)
    (hf : ∀ x, 0 ≤ f x) (hi : ball o R ⊆ Ω) (hR : 0 < R) (hH : 0 < H)
    (hj : (∫ y in ball o R, minus u y ^ (p-1) ∂μ) ≤ R^(dim E)*H^(p-1))
    (ht : R^σ*outside μ p σ (minus u) o (R/4) ≤ H^(p-1)) :
    (∀ᵐ x ∂μ.restrict (ball o (R/2)), -(P*H) ≤ u x) ∧
    tailSize μ p σ (minus (fun x => u x - -(P*H))) o (R/2) ≤ H := by
  have h₀ : 2*(R/2) = R := by ring
  have h₁ : outer μ p σ (fun x => -u x) o (R/4) =
      outside μ p σ (minus u) o (R/4) := by
    apply integral_congr_ae
    filter_upwards with x
    simp only [side,shell,minus,far,abs_of_nonneg (nonneg _)]
  have h₂ := hh Ω K₀ _ _ o (R/2) H hu.neg (fun x => neg_nonpos.mpr (hf x))
    (by rwa [h₀]) (half_pos hR) hH (by rw [h₀];exact hj) (by rw [h₀,h₁]; exact ht)
  refine ⟨h₂.mono fun x hx => neg_le.mp ((le_max_left _ _).trans hx),?_⟩
  have h₃ := opposite_remote hp hu
  have h₄ : outside μ p σ (minus (fun x => u x - -(P*H))) o (R/2) ≤
      outside μ p σ (minus u) o (R/2) := by
    refine integral_mono_of_nonneg (Eventually.of_forall (far_nn _ _ _ _)) (h₃ _ _ (half_pos hR)) ?_
    filter_upwards with y
    rw [far,far,abs_of_nonneg (show 0 ≤ minus _ _ from nonneg _),
      abs_of_nonneg (show 0 ≤ minus _ _ from nonneg _)]
    refine mul_le_mul_of_nonneg_left (rpow_le_rpow (nonneg _) (max_le_max ?_ le_rfl)
      (sub_nonneg.mpr hp.le)) (rad_nn _ _)
    linarith [mul_pos hP hH]
  by_contra! hn
  apply (rpow_lt_rpow hH.le hn (sub_pos.mpr hp)).not_ge
  rw [tail_power hp (half_pos hR)]
  exact (mul_le_mul (rpow_le_rpow (half_pos hR).le (by linarith) hs.le)
    (h₄.trans (remote_mono h₃ _ (by positivity : 0 < R/4) (by linarith)))
    (outside_nn _ _ _ _ _ _) (by positivity)).trans ht

end NonLocalLib.Application.E3.Lower
