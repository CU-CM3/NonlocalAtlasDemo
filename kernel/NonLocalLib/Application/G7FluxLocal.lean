module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G7FluxQuotient
public import NonLocalLib.Application.G7FluxDivergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · Taylor bound in a scaled flat chart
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

def scaled (p h : ℝ) (f u : Vec d → ℝ) (z : Vec d) :=
  psi p (diffq h u z) * f (h • z)

def constantOrder (p : ℝ) (f u : Vec d → ℝ) (z : Vec d) := psi p (D u 0 z)*f 0

theorem local_bound (hp : 3 ≤ p) (hh : 0 < h) (ht : h ≤ 1) (hf : DensityBound f h F)
    (hu : Cubic u h β) {z : Vec d} (hz : ‖z‖ < 2) :
    |scaled p h f u z - (constantOrder p f u z + h*leading p f u z)| ≤
      weightedLoss p β F * h^2 := by
  have hg := density_second hh hf hz
  rw [← first] at hg
  exact weighted hp hu.nonneg hf.pos.le hh ht (first_control hu hz) (curvature hu hz)
    (quotient hh hu hz) (hf.val (h • z) (displacement hh hz)) (density_order hh hf hz) hg

theorem continuous_terms (hp : 3 ≤ p) (hf : Continuous f) (hu : Continuous u) (h : ℝ) :
    Continuous (scaled p h f u) ∧ Continuous (constantOrder p f u) ∧ Continuous (leading p f u) := by
  have h1 := continuous_psi hp
  have h2 := continuous_dp hp
  unfold scaled diffq constantOrder leading
  exact ⟨by fun_prop,by fun_prop,by fun_prop⟩

theorem vanishes (R : Radial Φ B) (p : ℝ) (f u : Vec d → ℝ) :
    (∫ z, constantOrder p f u z ∂κ d Φ) = 0 := by
  have he := invariant R (LinearIsometryEquiv.neg ℝ (E:=Vec d)) (constantOrder p f u)
  change (∫ z, constantOrder p f u (-z) ∂κ d Φ) = _ at he
  simp only [constantOrder,map_neg,NonLocalLib.Kernel.PowerFlux.odd,neg_mul,integral_neg] at he
  unfold constantOrder
  linarith

end NonLocalLib.Application.G7.Flux
