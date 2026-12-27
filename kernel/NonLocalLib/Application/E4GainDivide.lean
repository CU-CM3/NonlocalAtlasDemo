module

public import NonLocalLib.Application.E4GainPatch
public import NonLocalLib.Application.E4GainAdmissible
public import NonLocalLib.Application.E4GainAbsorb
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Subtracting the two local equations before splitting the integral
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
def variation (p : ℝ) (u v : E → ℝ) := fun x y => gradient p u x y - gradient p v x y
def core (p a β : ℝ) (u v φ : E → ℝ) := test (kernel a) (variation p u v) (probe β u v φ)
def edge (p a β : ℝ) (u v φ : E → ℝ) := crossing (kernel a) (variation p u v) (probe β u v φ)

theorem subtract_tests (hp : 1 < p) (hβ : 1 ≤ β)
    (hu : Patch μ p σ u r A) (hv : Patch μ p σ v r A)
    (hφ : Ramp 0 r g φ) (hg : Integrable (gain p (dim E+σ)) μ) :
    let ν := μ.restrict (ball (0:E) r)
    let τ := μ.restrict (ball (0:E) r)ᶜ
    let a := dim E+σ
    Integrable (core p a β u v φ) (ν.prod ν) ∧ Integrable (edge p a β u v φ) (ν.prod τ) ∧
      (∫ z, core p a β u v φ z ∂ν.prod ν) = -(∫ z, edge p a β u v φ z ∂ν.prod τ) := by
  let η := probe β u v φ
  let B := ball (0:E) r
  have hm : MeasurableSet B := measurableSet_ball
  obtain ⟨hs,hc,ht⟩ := probe_space hp hβ hu.inside hv.inside hu.cap hv.cap hφ hg
  obtain ⟨hi,he⟩ := hu.weak η hs hc ht
  obtain ⟨hj,hf⟩ := hv.weak η hs hc ht
  have hh : ∀ x y, variation p u v y x = -variation p u v x y := by
    intro x y
    unfold variation gradient
    rw [PowerTest.swap _ (u x),PowerTest.swap _ (v x)]
    ring
  have hn : ∀ᵐ y ∂μ.restrict Bᶜ, η y = 0 := by
    filter_upwards [ae_restrict_mem hm.compl] with y hy
    exact not_ne_iff.mp (fun h => hy (ht (subset_tsupport η h)))
  have eq : test (kernel (dim E+σ)) (variation p u v) η =
      fun z => action p (dim E+σ) u η z - action p (dim E+σ) v η z := by
    funext z
    simp only [action,test,variation]
    ring
  obtain ⟨ha,hb,hc⟩ := TestSplit.parts (μ := μ.restrict B) (k := kernel (dim E+σ)) hh hn
    (by rw [Measure.restrict_add_restrict_compl hm,eq];exact hi.sub hj)
  rw [Measure.restrict_add_restrict_compl hm,eq,integral_sub hi hj,he,hf,sub_zero,← eq] at hc
  exact ⟨ha,hb,eq_neg_of_add_eq_zero_left hc.symm⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
theorem core_pair (p a β : ℝ) (u v φ : E → ℝ) (x y : E) :
    core p a β u v φ (x,y) = radial a (x-y) *
      tiltedPair p β (u x-u y) (v x-v y) (u x-v x) (u y-v y) (φ x) (φ y) := by
  simp only [core,variation,test,kernel,probe,gradient,E1Variation.flux_pressure,tiltedPair,mul_assoc]

end NonLocalLib.Application.E4.Gain
