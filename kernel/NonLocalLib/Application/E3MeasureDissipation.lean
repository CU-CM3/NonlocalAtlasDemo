module

public import NonLocalLib.Application.E3MeasureMass
public import NonLocalLib.Application.E3MeasureReplacement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · The comparison dissipation is paid for by the total variation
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

def loss (K : E → E → ℝ) (p b β : ℝ) (u v : E → ℝ) (z : E × E) :=
  K z.1 z.2 * increment p b β (u z.1-u z.2) (v z.1-v z.2) ((u-v) z.1) ((u-v) z.2)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem loss_nn (hp : 1 < p) (hb : 0 < b) (hβ : 0 < β) (hK : Frame μ a L K₀)
    (u v : E → ℝ) (z : E × E) : 0 ≤ loss K₀ p b β u v z := by
  unfold loss
  exact mul_nonneg (hK.upper.pos _ _) (increment_nn hp hb hβ (by simp only [Pi.sub_apply]; ring))

theorem dissipation (hp : 1 < p) (hR : 0 < R) (hb : 0 < b) (hβ : 0 < β)
    (hK : Frame μ a L K₀) (hu : Space μ p a u)
    (hv : Replacement μ p a K₀ (ball o (R/2)) u v)
    (hs : Limited μ (ball o R) K₀ p u F) :
    Integrable (loss K₀ p b β u v) (μ.prod μ) ∧
    (∫ z, loss K₀ p b β u v z ∂μ.prod μ) ≤ F := by
  have hw : Space μ p a (u-v) := by
    have hh : E1Variation.line u v (-1) = u-v := by
      funext x;simp [E1Variation.line,sub_eq_add_neg]
    rw [← hh]
    exact E1Variation.line_mem hp hu hv.energy _
  have he : ∀ᵐ y ∂μ, y ∉ ball o (R/2) → (u-v) y = 0 := by
    filter_upwards [hv.equal] with y hy
    exact fun h => by rw [Pi.sub_apply,hy h,sub_self]
  obtain ⟨η,hη,h₀,h₁⟩ := hs.probe hp hu hK.upper hR hb hβ hw he
  have hi := test_int hp hu hη.1 hK.upper hu.measurable (fun _ _ => rfl)
  have hj := test_int hp hv.energy hη.1 hK.upper hv.energy.measurable (fun _ _ => rfl)
  have h₂ : (∫ z, form K₀ p v η z ∂μ.prod μ) = 0 := hv.tests η hη
  have h₃ : form K₀ p u η - form K₀ p v η =ᵐ[μ.prod μ] loss K₀ p b β u v := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₀,
      Measure.quasiMeasurePreserving_snd.ae h₀] with z hx hy
    simp only [Pi.sub_apply,form,test,gradient,E1Variation.flux_pressure,hx,hy,loss,increment]
    ring
  refine ⟨(hi.sub hj).congr h₃,?_⟩
  rw [← integral_congr_ae h₃]
  simp only [Pi.sub_apply,form] at h₂ ⊢
  rw [integral_sub hi hj,h₂,sub_zero]
  exact h₁

#print axioms dissipation

end NonLocalLib.Application.E3.MeasureData
