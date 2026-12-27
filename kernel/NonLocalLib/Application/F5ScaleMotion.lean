module

public import NonLocalLib.Application.F5ContinuePropagation
public import NonLocalLib.Application.F5ContinueCurvature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recentering perimeter competitors at an arbitrary contact point
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.FlatScale
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ : ℝ} {E Ω F : Set (Space n)}
    {e x y p q : Space n} {i j k m : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol


def recenter (q : X) (E : Set X) := (fun z => q + z) ⁻¹' E

theorem recenter_meas (q : X) (he : MeasurableSet E) : MeasurableSet (recenter q E) :=
  he.preimage (by fun_prop)

theorem recenter_ball (q : X) (r : ℝ) : recenter q (ball q r) = ball 0 r := by
  ext z
  simp [recenter,dist_eq_norm]

theorem recenter_undo (q : X) (E : Set X) : recenter q (recenter (-q) E) = E := by
  ext z
  simp [recenter]

theorem energy_at (s : ℝ) (q : X) (Ω E : Set X) :
    perimeter s (recenter q Ω) (recenter q E) = perimeter s Ω E := by
  unfold perimeter
  rw [← lintegral_add_left_eq_self (pairs s Ω E) (q,q)]
  refine lintegral_congr fun z => ?_
  simp [pairs,recenter,indicator]

theorem minimal_at (q : X) (h : Minimal s Ω E) :
    Minimal s (recenter q Ω) (recenter q E) := by
  refine ⟨by rw [energy_at]; exact h.1,?_⟩
  intro A hA
  have hg : recenter (-q) A ∈ admissible Ω E := by
    refine ⟨recenter_meas _ hA.1,fun z hz => ?_⟩
    have h' := hA.2 (-q + z) (by simpa [recenter] using hz)
    simpa [recenter] using h'
  change perimeter s (recenter q Ω) (recenter q E) ≤ perimeter s (recenter q Ω) A
  rw [energy_at,← recenter_undo q A,energy_at]
  exact h.2 hg

theorem edge_at (h : q ∈ edge E) : (0:X) ∈ edge (recenter q E) := by
  intro t ht
  rw [← recenter_ball q t]
  change 0 < vol (recenter q (E ∩ ball q t)) ∧ 0 < vol (recenter q (Eᶜ ∩ ball q t))
  unfold recenter
  rw [measure_preimage_add,measure_preimage_add]
  exact h t ht

theorem value_at (s t : ℝ) (q : X) (E : Set X) :
    truncated s t (recenter q E) 0 = truncated s t E q := by
  unfold truncated
  rw [← integral_add_left_eq_self (fun y => Curvature.phase E y * cut s t (y-q)) q]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp [Curvature.phase,recenter]

end NonLocalLib.Application.F5.FlatScale
