module

public import NonLocalLib.Application.E4GainShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Translation invariance of the signed equation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Gain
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

open E1.Osc E3.Excess
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

omit [Nontrivial E]
def TestedOn (μ : Measure E) (p a : ℝ) (u : E → ℝ) (S : Set E) : Prop :=
  ∀ η : E → ℝ, Space μ p a η → HasCompactSupport η → tsupport η ⊆ S →
    Integrable (action p a u η) (μ.prod μ) ∧ (∫ z, action p a u η z ∂μ.prod μ) = 0

structure Patch (μ : Measure E) (p σ : ℝ) (u : E → ℝ) (r A : ℝ) : Prop where
  inside : Space (μ.restrict (ball 0 r)) p (dim E+σ) u
  cap : ∀ᵐ x ∂μ.restrict (ball (0:E) r), |u x| ≤ 1
  remote : Remote μ p (dim E+σ) u
  tail : outside μ p σ u 0 r ≤ A
  weak : TestedOn μ p (dim E+σ) u (ball 0 r)

structure Normal (μ : Measure E) (p σ : ℝ) (u : E → ℝ) : Prop extends Patch μ p σ u 1 1 where
  energy : (∫ z, density p (dim E+σ) u z ∂(μ.restrict (ball (0:E) 1)).prod
    (μ.restrict (ball (0:E) 1))) ≤ 1

theorem TestedOn.move (hu : TestedOn μ p a u Ω) (h : ∀ x ∈ S, x+ξ ∈ Ω) :
    TestedOn μ p a (moveBy u ξ) S := by
  intro η hη hf ht
  let ψ := moveBy η (-ξ)
  have hψ := space_move (measurePreserving_add_right μ (-ξ)) hη
  have hh : tsupport ψ ⊆ Ω := by
    change tsupport (η ∘ Homeomorph.addRight (-ξ)) ⊆ Ω
    rw [tsupport_comp_eq_preimage]
    intro x hx
    have hx' : x+ -ξ ∈ tsupport η := hx
    simpa only [neg_add_cancel_right] using h _ (ht hx')
  obtain ⟨hi,he⟩ := hu ψ hψ (hf.comp_homeomorph (Homeomorph.addRight (-ξ))) hh
  have hj : action p a (moveBy u ξ) η = fun z => action p a u ψ (z+(ξ,ξ)) := by
    funext z
    simp only [action,test,kernel,gradient,ψ,moveBy,Prod.fst_add,Prod.snd_add,
      add_sub_add_right_eq_sub,add_neg_cancel_right]
  rw [hj,integral_add_right_eq_self]
  exact ⟨hi.comp_add_right _,he⟩

omit [BorelSpace E] in
theorem Patch.sol (hu : Patch μ p σ u r A) :
    Solution μ (ball (0:E) r) p (dim E+σ) 1 (kernel (dim E+σ)) 0 u := by
  refine ⟨le_rfl,radial_bounds μ _,measurable_const,hu.inside.measurable,
    fun _ _ hi => restrict_space hu.inside hi,hu.remote,?_⟩
  intro η hη hf ht _
  obtain ⟨hi,he⟩ := hu.weak η hη hf ht
  exact ⟨hi,by simpa only [Pi.zero_apply,zero_mul,integral_zero,action] using he⟩

end NonLocalLib.Application.E4.Gain
