module

public import NonLocalLib.Application.C13CompactTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small probability cost of the upper levels of a finite kernel
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C13.Compact
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open NonLocalLib.Kernel
open C9 C9.Scale C9.Dirichlet C9.Rotation C9.Embedding
open scoped ContDiff RealInnerProductSpace

variable {n : ℕ} {s t r p q a b c C ε δ : ℝ}
local notation "X" => Space n
variable {u v f k : Space n → ℝ} {Ω : Set (Space n)}

variable [Fact (1 ≤ ENNReal.ofReal p)]

open C10.Average
variable {D S : Set (Space n)} {ν : Measure (Space n)} {B : ℝ}
  {w : ℕ → LpR n p}

def zone (s : ℝ) (m : ℕ) : Set X := {z | g s z ≤ (m:ℝ)}

theorem zone_meas (n : ℕ) (s : ℝ) (m : ℕ) : MeasurableSet (zone (n:=n) s m) :=
  measurableSet_le (g_meas n s) measurable_const

theorem small (ν : Measure X) [IsFiniteMeasure ν] (s : ℝ) :
    Tendsto (fun m => ν.real (zone s m)ᶜ) atTop (𝓝 0) := by
  let F := fun m => (zone (n:=n) s m)ᶜ.indicator (fun _ => (1:ℝ))
  have hm (i) : AEStronglyMeasurable (F i) ν :=
    (measurable_const.indicator (zone_meas n s i).compl).aestronglyMeasurable
  have hb (i) : ∀ᵐ x ∂ν, ‖F i x‖ ≤ 1 := by
    filter_upwards with x
    by_cases hx : x ∈ zone s i <;> simp [F,hx]
  have lim : ∀ᵐ x ∂ν, Tendsto (fun i => F i x) atTop (𝓝 0) := by
    filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (g s x))]
      with i hi
    exact (indicator_of_notMem (not_not.mpr (show x ∈ zone s i from hi)) _).symm
  have u := tendsto_integral_of_dominated_convergence _ hm (integrable_const _) hb lim
  rw [integral_zero] at u
  refine u.congr' (Eventually.of_forall fun i => ?_)
  rw [show F i = _ from rfl,integral_indicator (zone_meas n s i).compl,
      setIntegral_const,smul_eq_mul,mul_one]

theorem capped (hs : 0 < s) (ha : 1 < a) (m : ℕ) :
    InP a ((zone s m).indicator (g (n:=n) s)) := by
  refine Variation.from_bound ha ((g_int n hs).indicator (zone_meas n s m)) (K:=m) ?_
  intro x
  by_cases hx : x ∈ zone s m
  · rw [indicator_of_mem hx,Real.norm_of_nonneg (g_pos hs _)]
    exact hx
  simp [hx]

end NonLocalLib.Application.C13.Compact
