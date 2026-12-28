module

public import NonLocalLib.Application.H4FifthHalf
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Testing bounded evolutions against a separating system
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real
namespace Unique
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u v d e : ℝ → E} {β a t : ℝ} {μ : ℕ → ℝ} {J : ℕ → E →L[ℝ] ℝ}

/-- Separation by a complete system of spatial modes. -/
def Separates (J : ℕ → E →L[ℝ] ℝ) :=
  ∀ x y : E, (∀ n, J n x = J n y) → x = y

/-- A derivative can be singular at the initial time. -/
structure Time (u d : ℝ → E) : Prop where
  state : Curve u
  field : Good d
  derivative : ∀ s > 0, HasDerivAt u (d s) s

omit [CompleteSpace E] in
theorem probe_good (L : E →L[ℝ] ℝ) (hu : Good u) : Good (fun t => L (u t)) := by
  intro a ha
  refine (L.integrable_comp (hu a ha)).congr (Eventually.of_forall fun t => ?_)
  exact map_smul L _ _

theorem probe_lap (L : E →L[ℝ] ℝ) (hu : Good u) (ha : 0 < a) :
    lap a (fun t => L (u t)) = L (lap a u) := by
  rw [lap,lap,← L.integral_comp_comm (hu a ha)]
  simp only [weighted,map_smul]

theorem probe_eigen (L : E →L[ℝ] ℝ) (hu : Good u) (hv : Good v)
    {k : ℝ} (he : ∀ t > 0, L (v t) = k * L (u t)) (ha : 0 < a) :
    L (lap a v) = k * L (lap a u) := by
  rw [← probe_lap L hu ha,← probe_lap L hv ha,← smul_eq_mul,← scale_lap k]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  rw [weighted,weighted,he _ ht,smul_eq_mul k]

theorem recover (L : E →L[ℝ] ℝ) (hu : Curve u) (hv : Curve v)
    (he : ∀ a > 0, L (lap a u) = L (lap a v)) (ht : 0 < t) : L (u t) = L (v t) := by
  refine H6Laplace.unique (probe_good L hu.good) (probe_good L hv.good)
    (L.continuous.comp hu.cont) (L.continuous.comp hv.cont) ?_ ht
  intro a ha
  rw [probe_lap L hu.good ha,probe_lap L hv.good ha,he _ ha]

#print axioms recover

end Unique

end NonLocalLib.Application.H4.Fifth
