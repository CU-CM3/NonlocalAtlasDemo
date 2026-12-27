module

public import NonLocalLib.Application.E3MeasureTransfer
public import NonLocalLib.Application.E3MeasureFrozen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Only the source mass on the ball is needed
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

omit [Nontrivial E]

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}

def loadOn (μ : Measure E) (f : E → ℝ) (o : E) (R : ℝ) :=
  ∫ x in ball o R, |f x| ∂μ

omit [FiniteDimensional ℝ E] [BorelSpace E] [NormedSpace ℝ E] [μ.IsAddHaarMeasure] in
theorem load_nn (μ : Measure E) (f : E → ℝ) (o : E) (R : ℝ) :
    0 ≤ loadOn μ f o R := integral_nonneg (fun _ => abs_nonneg _)

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem Law.limited (h : Law p a L K₀ Φ) (hp : 1 < p)
    (hu : SmoothData μ Ω K₀ Φ u f) (hf : Integrable f μ) (hi : ball o R ⊆ Ω) :
    Limited μ (ball o R) (frozen p L K₀ Φ u) p u (L*L*loadOn μ f o R) := by
  intro ζ N hN hζ hc ht hh
  rw [h.identity hp hu hζ hc (ht.trans hi),mul_left_comm N]
  apply mul_le_mul_of_nonneg_left _ (mul_self_nonneg _)
  have he (x : E) (hx : x ∉ ball o R) : f x*ζ x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport ζ from fun h' => hx (ht h')),mul_zero]
  have hj := hf.mul_bdd hζ.continuous.measurable.aestronglyMeasurable
    (Eventually.of_forall fun x => show ‖ζ x‖ ≤ N by simpa using hh x)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he (s:=ball o R),loadOn,← integral_const_mul]
  apply integral_mono hj.restrict (hf.abs.restrict.const_mul N)
  intro x
  change f x*ζ x ≤ N*|f x|
  exact (le_abs_self _).trans (by
    rw [abs_mul,mul_comm N]
    exact mul_le_mul_of_nonneg_left (hh x) (abs_nonneg _))

theorem Limited.probe (hw : Limited μ (ball o R) K₀ p u F)
    (hp : 1 < p) (hu : Space μ p a u) (hk : Upper μ a L K₀)
    (hR : 0 < R) (hb : 0 < b) (hβ : 0 < β) (h : Space μ p a w)
    (he : ∀ᵐ x ∂μ, x ∉ ball o (R/2) → w x = 0) :
    ∃ η, E1Admissible.Admissible μ (ball o (R/2)) p a 0 η ∧
      (η =ᵐ[μ] fun x => response b β (w x)) ∧ (∫ z, form K₀ p u η z ∂μ.prod μ) ≤ F := by
  obtain ⟨hη,h₁,h₂,h₃⟩ := probe_ok hp hb hβ h he
  exact ⟨_,hη,h₁,hw.extend isOpen_ball hp hu hk hη.1
    (IsCompact.of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport _) h₂)
    (h₂.trans (closedBall_subset_ball (half_lt_self hR))) h₃⟩

end NonLocalLib.Application.E3.MeasureData
