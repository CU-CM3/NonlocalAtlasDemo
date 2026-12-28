module

public import NonLocalLib.Application.H7FifthDomination
public import NonLocalLib.Application.H7FifthResolver

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Continuity of the discrete transform on the strip
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}
variable {j s : ℝ} {x y : ℂ} {μ : Measure ℝ}

def discreteBase (x : ℂ) := (tick x)⁻¹+1

theorem base_ne (h : tick x ≠ 0) : discreteBase x ≠ 0 := by
  have he : tick x * discreteBase x = Complex.exp x := by
    rw [discreteBase,mul_add,mul_inv_cancel₀ h,mul_one,tick,add_sub_cancel]
  intro e
  rw [e,mul_zero] at he
  exact Complex.exp_ne_zero _ he.symm

theorem tick_cont : Continuous tick := Complex.continuous_exp.sub continuous_const

theorem relax_meas : Measurable relax := (Real.continuous_exp.measurable.sub measurable_const).inv

theorem digit_cont {τ : ℝ} {ζ : ℂ} (h : Strip ((τ:ℂ)*ζ) d j)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hs : ∀ᵐ s ∂μ, 0 < s)
    (hi : Integrable (sampled ((τ:ℂ)*ζ)) μ) :
    ContinuousAt (digit μ τ) ζ := by
  have ht := tick_ne h.nonzero h.size
  have hc : ContinuousAt discreteBase ((τ:ℂ)*ζ) :=
    (tick_cont.continuousAt.inv₀ ht).add continuousAt_const
  have hb := tick_cone h.direction h.sign hd h.imag ht
  have hh := reciprocal_continuous hc (base_ne ht) hb (by rw [abs_neg,h.sign]) hd hd'
    (hs.mono (fun s e => relax_pos e)) relax_meas hi
  exact hh.comp (f := fun z => (τ:ℂ)*z) (continuousAt_const.mul continuousAt_id)

theorem clock_cont {τ : ℝ} {ζ : ℂ} (h : Strip ((τ:ℂ)*ζ) d j) :
    ContinuousAt (fun z => clock z τ) ζ := by
  have ht := tick_ne h.nonzero h.size
  have hc := tick_cont.continuousAt.comp (x := ζ)
    (f := fun z => (τ:ℂ)*z) (continuousAt_const.mul continuousAt_id)
  exact continuousAt_const.mul (hc.inv₀ ht)

#print axioms digit_cont

end NonLocalLib.Application.H7.Fifth
