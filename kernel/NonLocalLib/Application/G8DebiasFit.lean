module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G8DebiasEvent
public import NonLocalLib.Application.G8DebiasProduct
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · From one moment event to all local tests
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

variable {b B : ℝ} {S : Set (Vec d)} {η : ℝ → ℝ} {n : ℕ} {z : Fin n → Vec d} {i : Fin n}

def estimate (d : ℕ) (K h δ A L R T J U : ℝ) :=
  discrepancy d K h δ (A*T) (A*J+2*L*T) (residualCost h A L R T J U)

def trace (a : ℝ) (g p : Fin d → ℝ) (Q : Fin d → Fin d → ℝ) :=
  a * (∑ k, Q k k) + 2*∑ k, g k * p k

theorem trace_eq (a : ℝ) (g p : Fin d → ℝ) (Q : Fin d → Fin d → ℝ) :
    (∑ k, tensor a g p Q k k) = trace a g p Q := by
  simp [tensor,trace,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem fit (H : Patch f S b h) (hh : 0 < h) (hη : Radial η B) (o : Fin d)
    (he : Unbiased (chart H hh hη o) z i K δ)
    (hv : Multiplier (z i) h v g A L R) (hφ : Test (z i) h φ p Q T J U) :
    |NonLocalLib.Application.G7Tests.laplacian (chart H hh hη o) z i (product v φ (z i)) -
      moment η o * trace (v (z i)) g p Q| ≤ estimate d K h δ A L R T J U := by
  rw [← trace_eq]
  apply fitted he hh (drift_bound hv hφ) (tensor_bound hv hφ) (cost_pos hh hv hφ)
  intro y hy
  have hn : η ‖delta h (z i) y‖ ≠ 0 := by
    intro h0
    apply hy
    simp [chart,importance,h0]
  have hc : dist y (z i) < 2*h := by
    have hr : ‖delta h (z i) y‖ < 2 := lt_of_not_ge (fun hc => hn (hη.cutoff _ hc))
    rwa [norm_delta hh,div_lt_iff₀ hh] at hr
  exact local_error hh hv hφ y hc

end NonLocalLib.Application.G8.Debias
