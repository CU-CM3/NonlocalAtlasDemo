module

public import NonLocalLib.Application.E4BoundSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · The interior part of the inhomogeneous energy inequality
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

def debt (μ : Measure E) (p σ g : ℝ) :=
  constant p * (2 * (g^(-σ) * price μ p σ))

theorem interior_estimate (hp : 1 < p) (hk : 0 ≤ k) (ht : k ≤ t) (hg : 0 < g)
    (hc : Ramp o r g φ) (hu : Space (μ.restrict (ball o r)) p (dim E+σ) u)
    (hgain : Integrable (gain p (dim E+σ)) μ)
    (hi : Integrable (action p (dim E+σ) u (multiplier p (above u t) φ))
      ((μ.restrict (ball o r)).prod (μ.restrict (ball o r)))) :
    let ν := μ.restrict (ball o r)
    let v := product (above u t) φ
    let w := multiplier p (above u t) φ
    amount ν p σ v ≤ 2^p * (2 * (∫ z, action p (dim E+σ) u w z ∂ν.prod ν) +
      debt μ p σ g * moment μ (ball o r) p k u) := by
  have hp' := zero_lt_one.trans hp
  have hv := (test_space hp (hk.trans ht) hg hc hu hgain).1
  obtain ⟨hj,he⟩ := cutoff_error hp' hk ht hg zero_le_one
    (by simpa using hc.control) hc.cut.meas hu hgain
  rw [Real.one_rpow,one_mul] at he
  have hj' := hj.const_mul (constant p)
  have hi' := hi.const_mul (2:ℝ)
  have h := integral_mono hv.seminorm ((hi'.add hj').const_mul ((2:ℝ)^p))
    (pointwise hp hc.pos t (dim E+σ) u)
  rw [integral_const_mul, Pi.add_def, integral_add hi' hj',integral_const_mul,
    integral_const_mul] at h
  have h₀ : 0 ≤ constant p := by unfold constant; positivity
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
  unfold debt
  rw [mul_assoc (constant p)]
  exact mul_le_mul_of_nonneg_left he h₀

#print axioms interior_estimate

end NonLocalLib.Application.E4.Bound
