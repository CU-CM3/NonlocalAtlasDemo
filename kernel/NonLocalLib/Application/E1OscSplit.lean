module

public import NonLocalLib.Application.E1OscEquation
public import NonLocalLib.Application.E1OscGlue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Testing the local equation with the truncated function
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

theorem Solution.divide (hu : Solution μ Ω p (dim E+σ) L K₀ f u)
    (hp : 1 < p) (ht : 0 ≤ t) (hg : 0 < g) (hc : Ramp o r g φ)
    (hin : ball o r ⊆ Ω) (hgain : Integrable (gain p (dim E+σ)) μ) :
    let ν := μ.restrict (ball o r)
    let τ := μ.restrict (ball o r)ᶜ
    let η := multiplier p (above u t) φ
    Integrable (test K₀ (gradient p u) η) (ν.prod ν) ∧
    Integrable (crossing K₀ (gradient p u) η) (ν.prod τ) ∧
    (∫ z, test K₀ (gradient p u) η z ∂ν.prod ν) +
      (∫ z, crossing K₀ (gradient p u) η z ∂ν.prod τ) =
      ∫ x in ball o r, f x * η x ∂μ := by
  let B := ball o r
  let η := multiplier p (above u t) φ
  have hm : MeasurableSet B := measurableSet_ball
  have hz : ∀ x ∉ B, η x = 0 := fun x hx => mult_zero hp t u (hc.cut.support _ hx)
  have hsub : tsupport η ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    exact subset_tsupport φ (show φ x ≠ 0 from fun h => hx (mult_zero hp t u h))
  have htst := (test_space hp ht hg hc (hu.inside _ _ hin) hgain).2
  have hi' : Space μ p (dim E+σ) η :=
    glue htst hm hg hz (zero_lt_one.trans hp)
      (fun x hx => hc.innerGap _ (fun h => hx (mult_zero hp t u h))) (scale_gain hg hgain).1
  have hcmp := IsCompact.of_isClosed_subset hc.compact (isClosed_tsupport _) hsub
  obtain ⟨hi,he⟩ := hu.weak η hi' hcmp (hsub.trans (hc.inside.trans hin))
    (fun x => mul_nonneg (nonneg _) (rpow_nonneg (hc.pos x) _))
  have hn : ∀ᵐ y ∂μ.restrict Bᶜ, η y = 0 := by
    filter_upwards [ae_restrict_mem hm.compl] with y hy
    exact hz _ hy
  have hh : ∀ x y, gradient p u y x = -gradient p u x y := fun x y => swap _ _ _
  have h₁ : ∀ x ∉ B, f x * η x = 0 := fun x hx => by rw [hz _ hx,mul_zero]
  obtain ⟨h₃,h₄,h₅⟩ := TestSplit.parts (μ := μ.restrict B) (k := K₀) hh hn
    (by rw [Measure.restrict_add_restrict_compl hm]; exact hi)
  rw [Measure.restrict_add_restrict_compl hm] at h₅
  refine ⟨h₃,h₄,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h₁]
  exact h₅.symm.trans he

#print axioms Solution.divide

end NonLocalLib.Application.E1.Osc
