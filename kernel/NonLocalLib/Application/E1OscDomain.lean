module

public import NonLocalLib.Application.E1OscEssential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Local weak solutions as in Definition 2.9
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1.Osc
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

variable {Q : ℝ≥0∞}

/-- The integrals in (2.7) are finite. Only global representatives of
the test functions supported in the domain are used. Local Sobolev
and data-class conditions are tested on compactly contained balls. -/
structure LocalWeak (μ : Measure E) (Ω : Set E) (p a : ℝ) (Q : ℝ≥0∞)
    (f u : E → ℝ) : Prop where
  meas : Measurable f
  measurable : Measurable u
  data : ∀ o r, 0 < r → closedBall o r ⊆ Ω → MemLp f Q (μ.restrict (ball o r))
  energy : ∀ o r, 0 < r → closedBall o r ⊆ Ω → Space (μ.restrict (ball o r)) p a u
  tail : InTail μ p a u
  weak : ∀ η, Space (μ.restrict Ω) p a η → HasCompactSupport η → tsupport η ⊆ Ω →
    Integrable (action p a u η) (μ.prod μ) ∧
    (∫ z, action p a u η z ∂μ.prod μ) = ∫ x in Ω, f x * η x ∂μ

omit [Nontrivial E] in
theorem LocalWeak.inner (hu : LocalWeak μ Ω p a Q f u) (ha : 0 ≤ a)
    (hr : 0 < r) (hi : closedBall o r ⊆ Ω) :
    Solution μ (ball o r) p a 1 (kernel a) f u := by
  refine ⟨le_rfl,radial_bounds μ a,hu.meas,hu.measurable,
    fun _ _ hin => restrict_space (hu.energy o r hr hi) hin,
    fun x R hR => far_integrable ha hR hu.measurable hu.tail x,?_⟩
  intro η hη hc ht _
  have ht' := ht.trans (ball_subset_closedBall.trans hi)
  obtain ⟨hj,he⟩ := hu.weak η (localize hη Ω) hc ht'
  have hz : ∀ x, x ∉ Ω → f x * η x = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport η from fun ht => hx (ht' ht)),mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz] at he
  exact ⟨hj,he⟩

end NonLocalLib.Application.E1.Osc
