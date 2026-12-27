module

public import NonLocalLib.Application.E2HarnackTheorem
public import NonLocalLib.Application.E3Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F2 · Linear form of the quadratic energy operator
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F2.Harmonic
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

open E2.Harnack E3Transfer
open scoped ContDiff Convolution Pointwise
variable {ψ κ : E → ℝ} {z₀ ξ : E}

omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
theorem linear_flux (u v : ℝ) : flux 2 u v = u-v := by
  rcases le_total v u with h|h
  · rw [positive (by norm_num : (1:ℝ) < 2) h]
    norm_num
  rw [PowerTest.swap,positive (by norm_num : (1:ℝ) < 2) h]
  norm_num

omit [MeasurableSpace E] [NormedSpace ℝ E] in
theorem action_eq (a : ℝ) (u η : E → ℝ) (x y : E) :
    action 2 a u η (x,y) = radial a (x-y) * (u x-u y) * (η x-η y) := by
  simp only [action,test,kernel,gradient,linear_flux]

omit [MeasurableSpace E] [NormedSpace ℝ E] in
theorem action_comm (a : ℝ) (u η : E → ℝ) (x y : E) :
    action 2 a u η (y,x) = action 2 a u η (x,y) := by
  rw [action_eq,action_eq,radial,radial,norm_sub_rev]
  ring

omit [NormedSpace ℝ E] in
theorem action_meas [SecondCountableTopology E] (hu : Measurable u) (he : Measurable η) (a : ℝ) :
    Measurable (action 2 a u η) := by
  change Measurable (fun z : E × E => action 2 a u η (z.1,z.2))
  simp only [action_eq,radial]
  fun_prop

end NonLocalLib.Application.F2.Harmonic
