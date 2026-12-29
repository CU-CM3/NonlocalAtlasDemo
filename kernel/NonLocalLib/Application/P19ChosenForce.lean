module
public import NonLocalLib.Application.P19Calibration
public import NonLocalLib.Application.P19UniformFracture
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Flows for prescribed dimension-dependent fracture constants
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {d k : ℕ} {D U O : Set (Body d)} {w u : Body d → Body d}
variable {q e : Body d} {W f : ℝ → ℝ} {K a β M ε : ℝ} {δ : ℕ → ℝ}
open NonLocalLib.Application.P19.BoundedDeformation NonLocalLib.Application.P19
open NonLocalLib.Application.P18P19.BondFlow NonLocalLib.Kernel.Trajectory
variable {x u₀ v₀ : SliceField U (Body d)} {ρ T B C : ℝ} {load dload y : ℝ → SliceField U (Body d)}
variable {l : Radial} {p : Profile} {g : ℕ → Radial} {X V : ℕ → ℝ → SliceField U (Body d)}
open NonLocalLib.Application.P19.Calibration

def specified {w : Body d → Body d} (s : Deformation k U w) (μ G : ℝ) :=
  ENNReal.ofReal μ * strainMass (axes d) U s.strain +
    ENNReal.ofReal G * surface k (Body d) (jumpSet U w)

def unitBond {ε : ℝ} (he : 0 < ε) : Radial :=
  ⟨ε,he,1,zero_lt_one,cutoff,cutoff_meas,1,fun t _ => cutoff_range t⟩

theorem profile_flows (dim : 2 ≤ d) (hU : IsOpen U) (hρ : 0 < ρ) (hT : 0 ≤ T)
    (hload : ContinuousOn load (Icc 0 T)) {C : ℝ≥0} (hp : LipschitzWith C p.d)
    (u₀ v₀ : SliceField U (Body d)) (hδ : ∀ n, 0 < δ n) :
    ∃ X V : ℕ → ℝ → SliceField U (Body d), ∀ n,
      NonLocalLib.Application.P18P19.BondFlow.Classical ρ T load
        (Cohesive.gradient dim (unitBond (hδ n)) hU.measurableSet p) u₀ v₀ (X n) (V n) := by
  have he := fun n => (Cohesive.existence dim (unitBond (hδ n)) hU.measurableSet
    p hp hT hload ρ hρ u₀ v₀).1
  unfold WellPosed at he
  choose X V h using he
  exact ⟨X,V,fun n => (h n).1⟩

#print axioms profile_flows

end NonLocalLib.Application.P19.IntegralGeometry
