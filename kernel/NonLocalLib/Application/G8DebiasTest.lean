module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G8DebiasTrace
public import NonLocalLib.Application.G8DebiasWeight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · Separate scales for the coefficient and the test near a center
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Debias

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {x : Vec d} {v φ f γ : Vec d → ℝ} {h δ K : ℝ}
    {g p : Fin d → ℝ} {Q : Fin d → Fin d → ℝ} {A L R T J U : ℝ}

structure Multiplier (x : Vec d) (h : ℝ) (v : Vec d → ℝ) (g : Fin d → ℝ) (A L R : ℝ) : Prop where
  pos : 0 ≤ A ∧ 0 ≤ L ∧ 0 ≤ R
  val : |v x| ≤ A
  grad : ∀ i, |g i| ≤ L
  first : ∀ y, dist y x < 2*h → |linear g (delta h x y)| ≤ L
  approx : ∀ y, dist y x < 2*h →
    |v y-v x-h*linear g (delta h x y)| ≤ R*h

structure Test (x : Vec d) (h : ℝ) (φ : Vec d → ℝ) (p : Fin d → ℝ)
    (Q : Fin d → Fin d → ℝ) (T J U : ℝ) : Prop where
  pos : 0 ≤ T ∧ 0 ≤ J ∧ 0 ≤ U
  grad : ∀ i, |p i| ≤ T
  hess : ∀ i j, |Q i j| ≤ J
  osc : ∀ y, dist y x < 2*h → |φ y-φ x| ≤ T*h
  second : ∀ y, dist y x < 2*h → |φ y-φ x-h*linear p (delta h x y)| ≤ J*h^2
  third : ∀ y, dist y x < 2*h →
    |φ y-φ x-h*linear p (delta h x y)-h^2/2*NonLocalLib.Application.G7Tests.quad Q (delta h x y)| ≤ U*h^3

def product (v φ : Vec d → ℝ) (x y : Vec d) := v y*(φ y-φ x)

def drift (a : ℝ) (p : Fin d → ℝ) (i : Fin d) := a*p i

def tensor (a : ℝ) (g p : Fin d → ℝ) (Q : Fin d → Fin d → ℝ) (i j : Fin d) :=
  a * Q i j + 2*g i*p j

theorem drift_bound (hv : Multiplier x h v g A L R) (hφ : Test x h φ p Q T J U) (i : Fin d) :
    |drift (v x) p i| ≤ A*T := by
  rw [drift,abs_mul]
  exact mul_le_mul hv.val (hφ.grad i) (abs_nonneg _) hv.pos.1

theorem tensor_bound (hv : Multiplier x h v g A L R) (hφ : Test x h φ p Q T J U)
    (i j : Fin d) : |tensor (v x) g p Q i j| ≤ A*J+2*L*T := by
  unfold tensor
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact add_le_add (mul_le_mul hv.val (hφ.hess i j) (abs_nonneg _) hv.pos.1)
    (mul_le_mul (mul_le_mul_of_nonneg_left (hv.grad i) (by norm_num))
      (hφ.grad j) (abs_nonneg _) (mul_nonneg (by norm_num) hv.pos.2.1))

end NonLocalLib.Application.G8.Debias
