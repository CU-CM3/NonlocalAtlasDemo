module

public import NonLocalLib.Kernel.PowerFluxIncrement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A uniform error constant for multiplication by a smooth density
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PowerFlux

open Filter Topology Metric Set Real
open scoped Classical

variable {p β F h a b w r g f : ℝ}

def weightedLoss (p β F : ℝ) :=
  F * loss p β + 2*F*( (8*β)^(p-2)*(2*β)) + 2*F*(slopeBound p (8*β)*(2*β))

theorem weighted (hp : 3 ≤ p) (hβ : 0 ≤ β) (hf : 0 ≤ F) (hh : 0 < h) (ht : h ≤ 1)
    (ha : |a| ≤ 2*β) (hb : |b| ≤ 2*β) (he : |w-a-h*b| ≤ 4*β*h^2)
    (hr : |r| ≤ F) (ho : |r-f| ≤ 2*F*h) (hg : |r-(f+h*g)| ≤ 2*F*h^2) :
    |psi p w*r - (psi p a*f + h*(psi p a*g + dp p a*b*f))| ≤ weightedLoss p β F * h^2 := by
  have hc : |a| ≤ 8*β := by linarith
  have hi := mul_le_mul_of_nonneg_left (increment hp hβ hh ht ha hb he) hf
  have h1 := (mul_le_mul_of_nonneg_right hr (abs_nonneg (psi p w-psi p a-h*(dp p a*b)))).trans hi
  have hp' : |psi p a| ≤ (8*β)^(p-2)*(2*β) := by
    rw [psi,abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) (p-2))]
    exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hc (by linarith)) ha
      (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul hg hp' (abs_nonneg _) (by positivity)
  have hd := mul_le_mul (dp_bound hp hc) hb (abs_nonneg _) (slope_nonneg hp (by positivity))
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul ho hd
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)) hh.le
  rw [← abs_mul] at h1 h2
  rw [← abs_mul,← abs_mul,← abs_of_pos hh,← abs_mul,abs_of_pos hh] at h3
  rw [show psi p w*r - (psi p a*f+h*(psi p a*g+dp p a*b*f)) =
    r*(psi p w-psi p a-h*(dp p a*b)) + (r-(f+h*g))*psi p a +
    h*((r-f)*(dp p a*b)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3).trans ?_)
  unfold weightedLoss
  exact le_of_eq (by ring)

end NonLocalLib.Kernel.PowerFlux
