module

public import NonLocalLib.Application.H4FifthIntervalClass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The iterated differential expression of the interval solution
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
open Real Modes
namespace Interval
variable {a b z : ℝ} {ρ : ℝ → ℝ} {μ : ℕ → ℝ} {f : ℕ → Icc a b → ℝ}

/-- With a(x) = 1/ρ(x), this is the one-dimensional divergence operator. -/
def L (ρ u : ℝ → ℝ) := deriv (fun z => deriv u z / ρ z)

theorem L_eq {u v : ℝ → ℝ} (h : ClassicalOn a b ρ u v) (hz : z ∈ Ioo a b) :
    L ρ u z = v z := (h.operator hz).deriv

theorem L_congr {u v : ℝ → ℝ} (he : u =ᶠ[𝓝 z] v) :
    L ρ u z = L ρ v z := by
  have hh : (fun r => deriv u r / ρ r) =ᶠ[𝓝 z] fun r => deriv v r / ρ r := by
    filter_upwards [he.deriv] with r hr
    rw [hr]
  exact hh.deriv_eq

theorem laplace_eq (u : ℝ → ℝ) : L (fun _ => 1) u = deriv (deriv u) := by
  simp only [L,div_one]

namespace Expansion
variable (d : Expansion a b ρ μ f)

theorem once (H : Stable P U β) (t : ℝ) (hz : z ∈ Ioo a b) :
    L ρ (d.solution P U t) z = d.applied P U t z :=
  L_eq (d.first_classical H t) hz

theorem iterated (H : Stable P U (1/2)) (ht : 0 < t) (hz : z ∈ Ioo a b) :
    L ρ (L ρ (d.solution P U t)) z = d.twice P U t z := by
  have he : L ρ (d.solution P U t) =ᶠ[𝓝 z] d.applied P U t :=
    by filter_upwards [Ioo_mem_nhds hz.1 hz.2] with r hr; exact d.once H t hr
  exact (L_congr he).trans (L_eq (d.second_classical H ht) hz)

#print axioms iterated

end Expansion
end Interval

end NonLocalLib.Application.H4.Fifth
