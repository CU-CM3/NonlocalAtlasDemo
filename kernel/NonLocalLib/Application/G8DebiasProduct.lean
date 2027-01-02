module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G8DebiasTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · Sharp separation of first and second order coefficient errors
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

open NonLocalLib.Application.G7Tests (quad)

theorem tensor_eval (a : ℝ) (g p : Fin d → ℝ) (Q : Fin d → Fin d → ℝ) (z : Vec d) :
    quad (tensor a g p Q) z = a*quad Q z + 2*linear g z*linear p z := by
  unfold quad linear
  rw [mul_assoc 2,Finset.sum_mul]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold tensor
  ring

theorem drift_eval (a : ℝ) (p : Fin d → ℝ) (z : Vec d) :
    linear (drift a p) z = a * linear p z := by
  simp [linear,drift,Finset.mul_sum,mul_assoc]

def residualCost (h A L R T J U : ℝ) := A*U*h+L*J*h+R*T

theorem cost_pos (hh : 0 < h) (hv : Multiplier x h v g A L R) (hφ : Test x h φ p Q T J U) :
    0 ≤ residualCost h A L R T J U := by
  obtain ⟨ha,hl,hr⟩ := hv.pos
  obtain ⟨ht,hj,hu⟩ := hφ.pos
  unfold residualCost
  positivity

theorem local_error (hh : 0 < h) (hv : Multiplier x h v g A L R) (hφ : Test x h φ p Q T J U)
    (y : Vec d) (hy : dist y x < 2*h) :
    |product v φ x y - product v φ x x - h * linear (drift (v x) p) (delta h x y) -
      h^2/2 * quad (tensor (v x) g p Q) (delta h x y)| ≤ residualCost h A L R T J U*h^2 := by
  have h1 := mul_le_mul hv.val (hφ.third y hy) (abs_nonneg _) hv.pos.1
  have h2 := mul_le_mul (hv.first y hy) (hφ.second y hy) (abs_nonneg _) hv.pos.2.1
  have h3 := mul_le_mul (hv.approx y hy) (hφ.osc y hy) (abs_nonneg _) (mul_nonneg hv.pos.2.2 hh.le)
  rw [← abs_mul] at h1 h2 h3
  have h2' := mul_le_mul_of_nonneg_left h2 hh.le
  rw [← abs_of_pos hh,← abs_mul,abs_of_pos hh] at h2'
  rw [drift_eval,tensor_eval,product,product,sub_self,mul_zero,sub_zero]
  have he := add_le_add (add_le_add h1 h2') h3
  exact (le_trans (le_of_eq (congrArg abs (by ring)))
    ((abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans
    (he.trans (le_of_eq (by unfold residualCost; ring))))))

end NonLocalLib.Application.G8.Debias
