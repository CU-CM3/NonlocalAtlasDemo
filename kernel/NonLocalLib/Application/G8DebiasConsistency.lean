module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G8DebiasOperator
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · A quantitative interior consistency estimate for local Taylor data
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

variable {F D : ℝ} {q : Fin d → ℝ}

def error (d : ℕ) (K h δ A L R F D T J U : ℝ) :=
  estimate d K h δ (A*F) (firstBound A L F) (productError A L R F D h) T J U

def limit (a b : ℝ) (g q p : Fin d → ℝ) (Q : Fin d → Fin d → ℝ) :=
  a*b*(∑ k, Q k k) + 2*a*(∑ k, q k*p k) + b*(∑ k, g k*p k)

theorem limit_eq (a b : ℝ) (g q p : Fin d → ℝ) (Q : Fin d → Fin d → ℝ) :
    trace (a*b) (direction a b g q) p Q = limit a b g q p Q := by
  simp only [trace,direction,limit,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem consistency (H : Patch f S b h) (hh : 0 < h) (hη : Radial η B) (o : Fin d)
    (hx : z i ∈ S) (he : Unbiased (chart H hh hη o) z i K δ)
    (hγ : Multiplier (z i) h γ g A L R) (hf : Multiplier (z i) h f q F F D)
    (hφ : Test (z i) h φ p Q T J U) :
    |graph z η h γ φ (z i) - moment η o * limit (γ (z i)) (f (z i)) g q p Q| ≤
      error d K h δ A L R F D T J U := by
  have hv := fit H hh hη o he (symmetric_factor hh hγ hf) hφ
  rw [identity H hh hη o hx,factorAt,add_self_div_two,limit_eq] at hv
  exact hv

theorem error_pos (hd : 0 < h) (hδ : 0 < δ) (hk : 0 < K)
    (hγ : Multiplier x h γ g A L R) (hf : Multiplier x h f q F F D)
    (hφ : Test x h φ p Q T J U) (d : ℕ) : 0 ≤ error d K h δ A L R F D T J U := by
  obtain ⟨ha,hl,hr⟩ := hγ.pos
  obtain ⟨hf',_,hd'⟩ := hf.pos
  obtain ⟨ht,hj,hu⟩ := hφ.pos
  unfold error estimate discrepancy firstBound productError residualCost
  positivity

end NonLocalLib.Application.G8.Debias
