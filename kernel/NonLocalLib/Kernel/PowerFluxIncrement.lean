module

public import NonLocalLib.Kernel.PowerFluxTaylor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Taylor control of a normalized nonlinear difference quotient
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PowerFlux

open Filter Topology Metric Set Real
open scoped Classical

variable {p β h a b w : ℝ}

def loss (p β : ℝ) := lip p (8*β)*(6*β)^2 + slopeBound p (8*β)*(4*β)

theorem step_bound (hβ : 0 ≤ β) (hh : 0 < h) (ht : h ≤ 1)
    (hb : |b| ≤ 2*β) (he : |w-a-h*b| ≤ 4*β*h^2) : |w-a| ≤ (6*β)*h := by
  have hn : h^2 ≤ h := by nlinarith
  have hc : |h*b| ≤ h*(2*β) := by
    rw [abs_mul,abs_of_pos hh]; exact mul_le_mul_of_nonneg_left hb hh.le
  have hq := abs_add_le (w-a-h*b) (h*b)
  rw [sub_add_cancel] at hq
  linarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ 4*β by positivity)]

theorem increment (hp : 3 ≤ p) (hβ : 0 ≤ β) (hh : 0 < h) (ht : h ≤ 1)
    (ha : |a| ≤ 2*β) (hb : |b| ≤ 2*β) (he : |w-a-h*b| ≤ 4*β*h^2) :
    |psi p w - psi p a - h*(dp p a*b)| ≤ loss p β * h^2 := by
  have hs := step_bound hβ hh ht hb he
  have hc : |a| ≤ 8*β := by linarith
  have hw : |w| ≤ 8*β := by
    have hv := abs_add_le (w-a) a
    rw [sub_add_cancel] at hv
    nlinarith
  have hx := (quadratic hp hc hw).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) hs 2) (lip_nonneg hp (by positivity)))
  have hy := mul_le_mul (dp_bound hp hc) he (abs_nonneg _) (slope_nonneg hp (by positivity))
  rw [← abs_mul] at hy
  rw [show psi p w - psi p a - h*(dp p a*b) =
    (psi p w-psi p a-dp p a*(w-a)) + dp p a*(w-a-h*b) by ring]
  refine (abs_add_le _ _).trans ((add_le_add hx hy).trans ?_)
  unfold loss
  exact le_of_eq (by ring)

end NonLocalLib.Kernel.PowerFlux
