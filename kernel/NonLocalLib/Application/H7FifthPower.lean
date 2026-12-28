module

public import NonLocalLib.Application.H7FifthDensity
public import NonLocalLib.Application.H7FifthStieltjes
public import NonLocalLib.Application.H7FifthDomination

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The continuous transform of the fractional memory measure
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open Real Filter Topology Set MeasureTheory
open scoped NNReal ENNReal
variable {α τ t s r p : ℝ} {x y z : ℂ} {μ : Measure ℝ}
open NonLocalLib.Application.H7.OneSided

theorem power_times (hs : 0 < s) (α : ℝ) : s^(α-2)*s = s^(α-1) := by
  rw [← Real.rpow_add_one hs.ne',show α-2+1 = α-1 by ring]

theorem memory_fraction (hx : x ∈ Complex.slitPlane) (hs : 0 < s) :
    memory x s = x*(s:ℂ)/(x+(s:ℂ)) := by
  have hn := Complex.slitPlane_ne_zero hx
  have hn' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [memory,Complex.ofReal_inv,
    show x⁻¹+(s:ℂ)⁻¹ = (x+(s:ℂ))/(x*(s:ℂ)) by field_simp; ring,
    inv_div]

theorem weighted_memory (hx : x ∈ Complex.slitPlane) (α τ : ℝ) (s : ℝ) (hs : 0 < s) :
    density α τ s • memory x s =
      ((normalization α τ):ℂ)*x*fraction α x s := by
  rw [Complex.real_smul,density,Complex.ofReal_mul,memory_fraction hx hs,fraction,
    ← power_times hs,Complex.ofReal_mul]
  ring

theorem memory_integrable (ha : 0 < α) (ha' : α < 1) (ht : 0 < τ)
    (hx : x ∈ Complex.slitPlane) : Integrable (memory x) (spectrum α τ) :=
  spectrum_integrable ha ha' ht
    ((fraction_integrable ha ha' hx).const_mul ((normalization α τ:ℂ)*x))
    (weighted_memory hx α τ)

theorem memory_transform (ha : 0 < α) (ha' : α < 1) (ht : 0 < τ)
    (hx : x ∈ Complex.slitPlane) :
    (∫ s, memory x s ∂spectrum α τ) = x^(α:ℂ) / ((τ^α:ℝ):ℂ) := by
  rw [spectrum_integral ha ha' ht (weighted_memory hx α τ),integral_const_mul,
    stieltjes_complex ha ha' hx,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero hx),Complex.cpow_one,
    normalization,Complex.ofReal_inv,Complex.ofReal_mul]
  have hn := Complex.slitPlane_ne_zero hx
  have hb : (betaNorm α:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (betaNorm_pos ha ha').ne'
  have hτ : ((τ^α:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht α).ne'
  field_simp

theorem memory_exact (ha : 0 < α) (ha' : α < 1) (ht : 0 < τ)
    (hx : (τ:ℂ)*z ∈ Complex.slitPlane) :
    (∫ s, memory ((τ:ℂ)*z) s ∂spectrum α τ) = z^(α:ℂ) := by
  rw [memory_transform ha ha' ht hx,Complex.ofReal_mul_cpow ht.le,
    ← Complex.ofReal_cpow ht.le]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht α).ne')

#print axioms memory_integrable
#print axioms memory_exact

end NonLocalLib.Application.H7.Fifth
