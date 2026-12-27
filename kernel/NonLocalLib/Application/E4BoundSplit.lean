module

public import NonLocalLib.Application.E4BoundTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Separating the interior term and the pairs crossing the cutoff ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Bound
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

def cross (p a : ℝ) (u w : E → ℝ) := crossing (kernel a) (gradient p u) w

theorem Dirichlet.split (hu : Dirichlet μ Ω Ω' p a f u) (hp : 1 < p)
    (hin : ball o r ⊆ Ω) (hη : Space (μ.restrict Ω') p a η)
    (hz : ∀ x ∉ ball o r, η x = 0) :
    let ν := μ.restrict (ball o r)
    let τ := μ.restrict (ball o r)ᶜ
    Integrable (action p a u η) (ν.prod ν) ∧
    Integrable (cross p a u η) (ν.prod τ) ∧
    (∫ z, action p a u η z ∂ν.prod ν) + (∫ z, cross p a u η z ∂ν.prod τ) =
      ∫ x in ball o r, f x * η x ∂μ := by
  let B := ball o r
  have hm : MeasurableSet B := measurableSet_ball
  obtain ⟨hi,he⟩ := hu.weak η (compact_class hp hin hu.incl hη hz)
  have hn : ∀ᵐ y ∂μ.restrict Bᶜ, η y = 0 := by
    filter_upwards [ae_restrict_mem hm.compl] with y hy
    exact hz _ hy
  have hh : ∀ x y, gradient p u y x = -gradient p u x y := fun x y => swap _ _ _
  have h₁ : ∀ x ∉ B, f x * η x = 0 := fun x hx => by rw [hz _ hx,mul_zero]
  have h₂ : ∀ x ∉ Ω, f x * η x = 0 := fun x hx => h₁ _ fun h => hx (hin h)
  obtain ⟨h₃,h₄,h₅⟩ := TestSplit.parts (μ := μ.restrict B) (k := kernel a) hh hn
    (by rw [Measure.restrict_add_restrict_compl hm]; exact hi)
  rw [Measure.restrict_add_restrict_compl hm] at h₅
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h₂] at he
  refine ⟨h₃,h₄,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h₁]
  exact h₅.symm.trans he

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem pointwise (hp : 1 < p) (hφ : ∀ x, 0 ≤ φ x)
    (t a : ℝ) (u : E → ℝ) (z : E × E) :
    density p a (product (above u t) φ) z ≤
      2^p * (2 * action p a u (multiplier p (above u t) φ) z +
        constant p * residual p a (above u t) φ z) := by
  rcases z with ⟨x,y⟩
  have c := PowerTest.clipped hp (u x-t) (u y-t) (hφ x) (hφ y)
  have h₁ := mul_le_mul_of_nonneg_left c (rad_nn a (x-y))
  have h₂ := mul_le_mul_of_nonneg_left (max_clip p (u x-t) (u y-t))
    (show 0 ≤ (2:ℝ)^p * constant p * radial a (x-y) * |φ x-φ y|^p by
      have := rad_nn a (x-y)
      unfold constant
      positivity)
  simp only [density,product,above,action,test,kernel,gradient,multiplier,
    E12Energy.residual,flux,sub_sub_sub_cancel_right] at h₁ ⊢
  linarith only [h₁,h₂]

end NonLocalLib.Application.E4.Bound
