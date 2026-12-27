module

public import NonLocalLib.Application.E4ForceAccount
public import NonLocalLib.Application.E4ForceRightSide
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · One globally bounded datum for all inner comparison balls
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Force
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
structure Datum (μ : Measure E) (p σ b F G R U : ℝ) (o : E) (u w : E → ℝ) : Prop where
  global : Space μ p (dim E+σ) w
  bound : ∀ᵐ y ∂μ, |w y| ≤ U
  equal : EqOn w u (ball o (R/2))
  error : Residual μ p (dim E+σ) b F G (ball o (R/4)) w

theorem cutoff (hu : LocalWeak μ Ω p (dim E+σ) Q f u) (hp : 1 < p)
    (ha : 0 ≤ dim E+σ) (hR : 0 < R) (hi : closedBall o R ⊆ Ω) (hq : 1 ≤ Q)
    (hU : 0 ≤ U) (hx : ∀ᵐ x ∂μ.restrict (ball o R), |u x| ≤ U)
    (ht : tailSize μ p σ u o R ≤ U) (hg : Integrable (gain p (dim E+σ)) μ) :
    ∃ w, Datum μ p σ (reciprocal Q) (normOn μ f o R Q)
      (reserve μ p σ * U^(p-1)*R^(-σ)) R U o u w := by
  let φ := hat o R (R/4)
  let w := fun y => u y * φ y
  have hφ : Ramp o R (R/4) φ := ramp _ _ (by positivity)
  have hw : Space μ p (dim E+σ) w :=
    Gain.extend_product (zero_lt_one.trans hp) hφ.cut measurableSet_ball (hu.energy o R hR hi) hg
  have he : EqOn w u (ball o (R/2)) := by
    intro y hy
    have hh := hφ.inner y (ball_subset_ball (show R/2 ≤ R-2*(R/4) by linarith) hy)
    unfold w;rw [hh,mul_one]
  have hle (y : E) : |w y| ≤ |u y| := by
    unfold w;rw [abs_mul,abs_of_nonneg (hφ.pos y)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hφ.top y)
  refine ⟨w,hw,?_,he,?_⟩
  · filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hx] with y hy
    by_cases h : y ∈ ball o R
    · exact (hle y).trans (hy h)
    unfold w;rw [hφ.cut.support y h,mul_zero,abs_zero]
    exact hU
  intro η S d hs hm hS hd hz hη
  have h₀ := hS.trans (ball_subset_ball (show R/4 ≤ R by linarith))
  have h₁ := hS.trans (ball_subset_ball (show R/4 ≤ R/2-R/2/4 by linarith))
  have h₂ := ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball (show R/2 ≤ R by linarith) (x:=o)) hx
  have h₃ := (hu.inner ha hR hi).tail
  have h₄ := half_tail hp ha hR hU hx hg h₃ ht
  obtain ⟨hj,hf⟩ := test_rhs hu hR hi hq hs hm h₀ hd hz hη
  have h := transfer hp ha (half_pos hR) hd hU hm h₁ h₂ hz hη hg h₃ h₄ hj hw he hle hs
  rw [← charge_at_half μ hR]
  exact h.trans ((add_le_add hf le_rfl).trans_eq (by ring))

#print axioms cutoff

end NonLocalLib.Application.E4.Force
