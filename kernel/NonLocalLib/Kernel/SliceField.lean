module

public import NonLocalLib.Kernel.SliceAmbient
public import NonLocalLib.Kernel.Trajectory
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Zero extensions of L² displacements and convergence on the body -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {d : ℕ}
variable {J : ℝ → ℝ} {K C : ℝ} {U : Set (Body d)}

open NonLocalLib.Kernel.Trajectory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  {q : Body d} {δ : ℕ → ℝ}

abbrev SliceField (U : Set (Body d)) (V : Type*) [NormedAddCommGroup V] :=
  Lp V 2 (volume.restrict U)

def zeroOutside (u : SliceField U V) := U.indicator (⇑u)

omit [InnerProductSpace ℝ V] [CompleteSpace V] [SecondCountableTopology V] in
theorem zero_meas (hU : IsOpen U) (u : SliceField U V) : Measurable (zeroOutside u) :=
  (Lp.stronglyMeasurable u).measurable.indicator hU.measurableSet

omit [InnerProductSpace ℝ V] [CompleteSpace V] [SecondCountableTopology V]
  [MeasurableSpace V] [BorelSpace V] in
theorem zero_inside (hU : IsOpen U) (u : SliceField U V) :
    zeroOutside u =ᵐ[volume.restrict U] ⇑u := by
  filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
  exact Set.indicator_of_mem hy _

omit [InnerProductSpace ℝ V] [CompleteSpace V] [SecondCountableTopology V]
  [MeasurableSpace V] [BorelSpace V] in
theorem zero_limit (hU : IsOpen U) {u : ℕ → SliceField U V} {x : SliceField U V}
    (h : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => eLpNorm (zeroOutside (u n)-⇑x) 2 (volume.restrict U)) atTop (𝓝 0) := by
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp h).congr' (Eventually.of_forall fun n => ?_)
  exact eLpNorm_congr_ae ((zero_inside hU (u n)).symm.sub EventuallyEq.rfl)

#print axioms zero_meas
#print axioms zero_inside
#print axioms zero_limit
end NonLocalLib.Kernel.SliceLimit
