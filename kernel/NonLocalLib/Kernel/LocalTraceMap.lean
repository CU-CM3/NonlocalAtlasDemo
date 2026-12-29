module
public import NonLocalLib.Kernel.TraceLinear
public import NonLocalLib.Kernel.LocalTraces
public import NonLocalLib.Kernel.UniqueCap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mapping one-sided mean traces under a Lipschitz transformation on an open set
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {F : Type*} [NormedAddCommGroup F] {G : Type*} [NormedAddCommGroup G]
    {u : E → F} {g : F → G} {c : F} {K : ℝ≥0}

theorem capTrace.map_on (h : capTrace u x n c)
    (ho : IsOpen D) (hx : x ∈ D) (hu : IntegrableOn u D) (hg : LipschitzWith K g) :
    capTrace (fun y => g (u y)) x n (g c) := by
  have he : u =ᵐ[volume.restrict D] D.indicator u :=
    (ae_restrict_mem ho.measurableSet).mono fun _ h' => (indicator_of_mem h' u).symm
  have hm := (h.congr_on ho hx he).map (hu.integrable_indicator ho.measurableSet) hg
  exact hm.congr_on ho hx (he.symm.mono fun _ h' => congrArg g h')

theorem capTrace.unique_on (ho : IsOpen D) (hx : x ∈ D) (hu : IntegrableOn u D)
    {b : F} (hc : capTrace u x n c) (hb : capTrace u x n b) (hn : ‖n‖ = 1) :
    c = b := by
  have he : u =ᵐ[volume.restrict D] D.indicator u :=
    (ae_restrict_mem ho.measurableSet).mono fun _ h' => (indicator_of_mem h' u).symm
  exact capTrace.unique_same (hu.integrable_indicator ho.measurableSet)
    (hc.congr_on ho hx he) (hb.congr_on ho hx he) hn

#print axioms capTrace.map_on
#print axioms capTrace.unique_on

end NonLocalLib.Kernel.Slicing
