module

public import NonLocalLib.Application.E3LowerStack
public import NonLocalLib.Application.E3LowerAdd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Adding the source estimates and cancelling consecutive tails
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

open E4.Bound hiding rad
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


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

omit [Nontrivial E] in
theorem Pricing.iterate (h : Pricing μ p σ L l C A) (hR : 0 < R)
    (hu : Solution μ Ω p (dim E+σ) L K₀ f u) (hf : Integrable f μ) (hf' : ∀ x, 0 ≤ f x)
    (hi : ball o R ⊆ Ω) (hm : ∀ᵐ x ∂μ.restrict (ball o R), m ≤ u x) (i : ℕ) :
    let P := penalty (dim E) p σ C
    ∃ b : ℝ, (∀ᵐ x ∂μ.restrict (ball o (rad l R i)), b ≤ u x) ∧
      stack (quota μ p σ f o) l R i + P*floorTail μ p σ u o (rad l R i) b ≤
        P*floorTail μ p σ u o R m + P*(1+A)*(b-m) := by
  intro P
  induction i with
  | zero =>
    rw [rad_zero,stack]
    exact ⟨m,hm,by simp⟩
  | succ i ih =>
    obtain ⟨b,hb,he⟩ := ih
    obtain ⟨z,_,hz,hz'⟩ := h.step (h.ratio.pos hR i) hu hf hf'
      ((ball_subset_ball (h.ratio.le hR i)).trans hi) hb
    rw [MeasureData.rad_next,stack]
    refine ⟨z,hz,?_⟩
    unfold P at *
    linarith only [he,hz']

theorem floor_mean (ht : 0 < t) (ht' : t ≤ R) (hu : IntegrableOn u (ball o t) μ)
    (hm : ∀ᵐ x ∂μ.restrict (ball o R), m ≤ u x) :
    m ≤ ballMean μ u o t := by
  rw [ballMean,le_div_iff₀' (vol_pos μ o ht)]
  let _ := finite_ball μ o t
  have h := integral_mono_ae (integrable_const m) hu.integrable
    (ae_mono (Measure.restrict_mono (ball_subset_ball ht') le_rfl) hm)
  rwa [setIntegral_const,smul_eq_mul] at h

theorem Pricing.bound (h : Pricing μ p σ L l C A) (hR : 0 < R)
    (hu : Solution μ Ω p (dim E+σ) L K₀ f u) (hf : Integrable f μ) (hf' : ∀ x, 0 ≤ f x)
    (hi : ball o R ⊆ Ω) (hm : ∀ᵐ x ∂μ.restrict (ball o R), m ≤ u x)
    (ht : 0 < t) (ht' : t ≤ rad l R i) (hu' : IntegrableOn u (ball o t) μ)
    (ht₀ : floorTail μ p σ u o R m ≤ H) :
    let P := penalty (dim E) p σ C
    stack (quota μ p σ f o) l R i ≤ P*H + P*(1+A)*(ballMean μ u o t-m) := by
  intro P
  obtain ⟨b,hb,he⟩ := h.iterate hR hu hf hf' hi hm i
  have hP : 0 < P := mul_pos (by norm_num) (rootCost_pos _ _ _ h.cost)
  have hA := h.extra
  exact (le_add_of_nonneg_right (mul_nonneg hP.le
    (tail_nn _ _ _ _ _ (h.ratio.pos hR i)))).trans (he.trans
      (add_le_add (mul_le_mul_of_nonneg_left ht₀ hP.le)
        (mul_le_mul_of_nonneg_left (sub_le_sub (floor_mean ht ht' hu' hb) le_rfl)
          (by positivity))))

end NonLocalLib.Application.E3.Lower
