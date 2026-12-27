module

public import NonLocalLib.Application.F5LimitRegularity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering finite energy and a Borel representative from the stated minimum
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Passage
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))

variable [NeZero n]

theorem representative (hs : 0 < s) (hs' : s < 1) (he : NullMeasurableSet E vol)
    (hm : ∀ F : Set X, NullMeasurableSet F vol →
      (∀ z ∉ ball (0:X) 1, z ∈ F ↔ z ∈ E) →
      perimeter s (ball 0 1) E ≤ perimeter s (ball 0 1) F) :
    ∃ F, MeasurableSet F ∧ Minimal s (ball 0 1) F ∧ edge E = edge F := by
  let F := toMeasurable vol E
  let U := ball (0:X) 1
  have hf : MeasurableSet F := measurableSet_toMeasurable _ _
  have eq : ∀ᵐ z ∂vol, z ∈ E ↔ z ∈ F := he.toMeasurable_ae_eq.symm
  refine ⟨F,hf,unit_finite hs hs' hf ?_,edge_common eq⟩
  intro G hg
  let A := G ∩ U ∪ E \ U
  have ha : NullMeasurableSet A vol :=
    (hg.1.inter measurableSet_ball).nullMeasurableSet.union
      (he.diff measurableSet_ball.nullMeasurableSet)
  have hv : ∀ᵐ z ∂vol, z ∈ A ↔ z ∈ G := by
    filter_upwards [eq] with z hz
    by_cases ht : z ∈ U
    · simp [A,ht]
    simp [A,ht,hz,hg.2 z ht]
  change perimeter s U F ≤ perimeter s U G
  rw [← energy_eq s U eq,← energy_eq s U hv]
  exact hm A ha (fun z hz => by change z ∉ U at hz; simp [A,hz])

end NonLocalLib.Application.F5.Passage
