module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G7FluxLocal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · Integrating the normalized Taylor remainder
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Flux

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.PowerFlux
open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7ConsistencyEvent NonLocalLib.Application.G7Radial

variable {d : ℕ} {Φ : ℝ → ℝ} {B p F h β : ℝ} {f u : Vec d → ℝ}

def main (Φ : ℝ → ℝ) (p : ℝ) (o : Fin d) (f u : Vec d → ℝ) :=
  constant Φ p o / (2*f 0) * divergence p f u

def bound (Φ : ℝ → ℝ) (d : ℕ) (p β F : ℝ) := weightedLoss p β F * (κ d Φ).real univ

theorem remainder (hp : 3 ≤ p) (R : Radial Φ B) (o : Fin d)
    (hh : 0 < h) (ht : h ≤ 1) (hf : DensityBound f h F) (h0 : 0 < f 0) (hu : Cubic u h β) :
    ∃ r : ℝ, |r| ≤ bound Φ d p β F ∧
      ∫ z, scaled p h f u z ∂κ d Φ = h*main Φ p o f u - h^2*r := by
  let _ := finite R d
  obtain ⟨h1,h2,h3⟩ := continuous_terms hp hf.smooth.continuous hu.smooth.continuous h
  let S z := scaled p h f u z - (constantOrder p f u z + h * leading p f u z)
  have he : ∀ᵐ z ∂κ d Φ, ‖S z‖ ≤ weightedLoss p β F * h^2 := by
    filter_upwards [support Φ d] with z hz
    rw [mem_ball,dist_zero_right] at hz
    rw [Real.norm_eq_abs]
    exact local_bound hp hh ht hf hu hz
  have hb := norm_integral_le_of_norm_le_const he
  have ht' : (∫ z, S z ∂κ d Φ) =
      (∫ z, scaled p h f u z ∂κ d Φ) - h*main Φ p o f u := by
    unfold S
    have ht'' : Integrable (fun z => constantOrder p f u z + h*leading p f u z) (κ d Φ) :=
      (integrable R h2).add ((integrable R h3).const_mul h)
    rw [integral_sub (integrable R h1) ht'',
      integral_add (integrable R h2) ((integrable R h3).const_mul h),integral_const_mul,
      vanishes R,zero_add,integral_div hp R o hf.smooth hu.smooth h0]
    rfl
  refine ⟨-(∫ z, S z ∂κ d Φ)/h^2,?_,?_⟩
  · rw [abs_div,abs_neg,abs_of_pos (by positivity : 0 < h^2),div_le_iff₀ (by positivity),bound]
    rw [Real.norm_eq_abs] at hb
    exact hb.trans (le_of_eq (by ring))
  rw [mul_div_cancel₀ _ (by positivity : h^2 ≠ 0),ht']
  ring

end NonLocalLib.Application.G7.Flux
