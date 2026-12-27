module

public import NonLocalLib.Application.E3MeasureRow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Local moments and average values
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

structure Moment (μ : Measure E) (q : ℝ) (u : E → ℝ) (o : E) (R A : ℝ) : Prop where
  measurable : Measurable u
  finite : Integrable (fun x => |u x|^q) (μ.restrict (ball o R))
  bound : (∫ x in ball o R, |u x|^q ∂μ) ≤ μ.real (ball o R) * A^q

theorem raw_mean (μ : Measure E) [μ.IsAddHaarMeasure] (u : E → ℝ) (o : E)
    (hR : 0 < R) (hq : 0 < q) :
    (∫ x in ball o R, |u x|^q ∂μ) = μ.real (ball o R) * average μ q u o R ^ q := by
  rw [avg_identity μ u o hR hq,mul_div_cancel₀ _ (vol_pos μ o hR).ne']

theorem Moment.of_average (hu : Measurable u)
    (hi : Integrable (fun x => |u x|^q) (μ.restrict (ball o R)))
    (hR : 0 < R) (hq : 0 < q) (ha : average μ q u o R ≤ A) :
    Moment μ q u o R A := by
  refine ⟨hu,hi,?_⟩
  rw [raw_mean μ u o hR hq]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (avg_nn _ _ _ _ _) ha hq.le)
    (vol_pos μ o hR).le

omit [BorelSpace E] [Nontrivial E] in
theorem Moment.less (h : Moment μ q u o R A) (hA : 0 < A) (hb : 0 < b) (hb' : b ≤ q) :
    Integrable (fun x => |u x|^b) (μ.restrict (ball o R)) ∧
    (∫ x in ball o R, |u x|^b ∂μ) ≤ 2*μ.real (ball o R)*A^b := by
  let _ := finite_ball μ o R
  obtain ⟨hi,he⟩ := smaller_moment h.measurable hb hb' hA h.finite
  refine ⟨hi,he.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left h.bound (by positivity))).trans_eq ?_)⟩
  rw [Measure.real,Measure.restrict_apply_univ,← Measure.real]
  field_simp
  ring

omit [BorelSpace E] [Nontrivial E] in
theorem Moment.first (h : Moment μ q u o R A) (hA : 0 < A) (hq : 1 ≤ q) :
    IntegrableOn u (ball o R) μ ∧
    (∫ x in ball o R, |u x| ∂μ) ≤ 2*μ.real (ball o R)*A := by
  obtain ⟨hi,he⟩ := h.less hA one_pos hq
  simp only [rpow_one] at hi he
  exact ⟨hi.mono' h.measurable.aestronglyMeasurable (Eventually.of_forall fun _ => le_rfl),he⟩

end NonLocalLib.Application.E3.MeasureData
