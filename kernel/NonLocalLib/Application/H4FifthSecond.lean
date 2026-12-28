module

public import NonLocalLib.Application.H4FifthWeakPDE
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The second spatial coefficient vector at half order
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β a t : ℝ}
open Real
namespace Modes
variable {D : Type*} [TopologicalSpace D] {x : D → V} {μ : ℕ → ℝ}
    {f : ℕ → D → ℝ} {u : D → ℝ}

namespace Data

variable (d : Data μ f)

def second (d : Data μ f) (P : Measure Ω) (U : Ω → ℝ → ℝ) (t : ℝ) (z : D) :=
  slope P U (1/2) (orbit (heatFlow μ d.nonneg) (d.field z)) t -
    kernel (1/2) t • d.field z

theorem second_cont (H : Stable P U (1/2)) (t : ℝ) : Continuous (d.second P U t) := by
  let v := fun w : ℝ × V => tilt P U (orbit (heatFlow μ d.nonneg) w.2) w.1
  have hc : Continuous v := tilt_joint H d.nonneg
  have hh : Continuous (fun z => v (t^((1:ℝ)/2),d.field z)) :=
    hc.comp (continuous_const.prodMk d.field_cont)
  exact (hh.const_smul ((1:ℝ)/2*t^((1:ℝ)/2-1))).sub
    (d.field_cont.const_smul (kernel (1/2) t))

theorem second_at (H : Stable P U (1/2)) (ht : 0 < t) (n : ℕ) (z : D) :
    d.second P U t z n = -μ n * (-μ n * (relax P U (μ n) t * f n z)) := by
  have hg := H.square (action d.nonneg) (d.graph_at z) ht
  have hh : d.second P U t z n = -μ n * d.first P U t z n :=
    (generator d.nonneg _ _).mp hg n
  rw [hh,d.first_at H t n z]

theorem total_second (P : Measure Ω) (U : Ω → ℝ → ℝ) (t : ℝ) (z : D) :
    total (d.second P U t z) = d.twice P U (t,z) := by
  rw [second,map_sub,map_smul,smul_eq_mul]
  rfl

#print axioms second_at

end Data
end Modes

end NonLocalLib.Application.H4.Fifth
