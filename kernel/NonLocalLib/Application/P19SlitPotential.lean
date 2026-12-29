module
public import NonLocalLib.Application.P19RealPrice
public import NonLocalLib.Kernel.TransportField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · An energy cannot detect removal of a volume-null set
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

theorem slit_potential [NeZero d] (L : Material W f K a β)
    (hU : IsOpen U) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hi : U ⊆ D) (h : U =ᵐ[volume] D) (he : 0 < ε) (z : SliceField U (Body d)) :
    ENNReal.ofReal (Horizon.PD ε W f z) =
    ENNReal.ofReal (Horizon.PD ε W f (transportField (Measure.restrict_congr_set h) z)) := by
  have hq := (axes d).norm_eq_one 0
  rw [physical_slice L hq hU (hb.subset hi) he,physical_slice L hq hD hb he]
  exact (longitudinal hq).null_change hU hD h z L.meas L.profile.measurable he _

theorem slit_bound (h : U =ᵐ[volume] D) (hx : ∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M) :
    ∀ᵐ y ∂volume.restrict D, ‖transportField (Measure.restrict_congr_set h) x y‖ ≤ M := by
  simp only [transport_rep]
  rw [← Measure.restrict_congr_set h]
  exact hx

#print axioms slit_potential
#print axioms slit_bound

end NonLocalLib.Application.P19.IntegralGeometry
