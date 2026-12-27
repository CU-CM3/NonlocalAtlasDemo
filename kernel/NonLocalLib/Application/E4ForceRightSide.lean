module

public import NonLocalLib.Application.E4ForceProximity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · The source term depends only on the measure of the active set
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
omit [BorelSpace E] in
theorem test_rhs (hu : LocalWeak μ Ω p a Q f u) (hR : 0 < R) (hi : closedBall o R ⊆ Ω)
    (hq : 1 ≤ Q) (hs : Space μ p a η) (hm : MeasurableSet S) (hS : S ⊆ ball o R)
    (hd : 0 < d) (hz : ∀ x ∉ S, η x = 0) (hη : ∀ x, |η x| ≤ d) :
    Integrable (action p a u η) (μ.prod μ) ∧
      (∫ z, action p a u η z ∂μ.prod μ) ≤ d * (normOn μ f o R Q * (μ.real S)^(1-reciprocal Q)) := by
  let ν := μ.restrict (ball o R)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have ht : tsupport η ⊆ closedBall o R := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    exact ball_subset_closedBall (hS (by_contra fun h => hx (hz x h)))
  have hc : HasCompactSupport η :=
    IsCompact.of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport _) ht
  obtain ⟨hj,he⟩ := hu.weak η (E1.Osc.localize hs Ω) hc (ht.trans hi)
  have hf : Source ν (reciprocal Q) (normOn μ f o R Q) f :=
    source_of_lp hq (hu.data o R hR hi)
  have hz' (x : E) (hx : x ∉ S) : f x * η x = 0 := by rw [hz x hx,mul_zero]
  have hz'' (x : E) (hx : x ∉ Ω) : f x * η x = 0 :=
    hz' x (fun h => hx (hi (ball_subset_closedBall (hS h))))
  have hi₁ : Integrable (fun x => f x*η x) (ν.restrict S) :=
    hf.finite.restrict.mul_bdd hs.measurable.aestronglyMeasurable
      (Eventually.of_forall fun x => show ‖η x‖ ≤ d by simpa using hη x)
  have hi₂ := hf.finite.abs.restrict (s := S)
  refine ⟨hj,?_⟩
  rw [he,setIntegral_eq_integral_of_forall_compl_eq_zero hz'',
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz' (s := S)]
  have hm' : ν.restrict S = μ.restrict S := by
    unfold ν;rw [Measure.restrict_restrict hm,inter_eq_left.mpr hS]
  have he' : ν.real S = μ.real S := by
    unfold ν Measure.real;rw [Measure.restrict_apply hm,inter_eq_left.mpr hS]
  rw [← hm',← he']
  refine (integral_mono hi₁ (hi₂.const_mul d) ?_).trans ?_
  · intro x
    refine (le_abs_self _).trans ?_
    change |f x*η x| ≤ d * |f x|
    rw [abs_mul,mul_comm d]
    exact mul_le_mul_of_nonneg_left (hη x) (abs_nonneg _)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hf.estimate S) hd.le

end NonLocalLib.Application.E4.Force
