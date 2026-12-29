module
public import NonLocalLib.Application.P19Secant
public import NonLocalLib.Kernel.StressLimit
public import NonLocalLib.Kernel.DisplacementError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · The two estimates for the stress functional from the physical energies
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
open NonLocalLib.Kernel.BondPassage
variable {ξ : Body d} {L : Body d → ℝ} {μ : Measure (Body d)}
    {φ : Body d → Body d} {df : ℝ → ℝ}
variable {z : ℕ → SliceField U (Body d)} {t : ℝ}

theorem body_bound (H : Law f df a β) (R : Material W f K a β) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hq : ‖q‖ = 1) (hδ : ∀ n, 0 < δ n) (hC : 0 ≤ C)
    (he : ∀ n, Horizon.PD (δ n) W f (z n) ≤ C) :
    Bound (longitudinal hq) (bondMeasure d (normalization d) W) f δ
      (fun n => zeroOutside (z n)) (2*C) := by
  refine bound_from_body _ H.toPotential (longitudinal_even hq) hU.measurableSet R.meas hδ
    (fun n => zero_meas hU _) (fun n x hx => indicator_of_notMem hx _) hC ?_
  intro n
  rw [← physical_slice R hq hU hb (hδ n)]
  exact ENNReal.ofReal_le_ofReal (he n)

theorem Deformation.rate_mem [NeZero d] (s : Deformation k U w) (hq : ‖q‖ = 1)
    (R : Material W f K a β) (hr : 0 < radialMass d W)
    (he : fractureEnergy s (axes d) a β W < ∞) :
    MemLp (longRate q s.strain) 2
      ((bondMeasure d (normalization d) W).prod (volume.restrict U)) := by
  refine long_mem (axes d) s.density ?_ R.meas R.nonneg R.bound hr (normalization_nonneg d) hq
  have ha := R.initial
  have hc : ENNReal.ofReal (a * radialMass d W / (d+2:ℝ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  by_contra! h
  rw [fractureEnergy,top_unique h,ENNReal.mul_top hc,top_add] at he
  exact lt_irrefl _ he

#print axioms body_bound
#print axioms Deformation.rate_mem

end NonLocalLib.Application.P19.IntegralGeometry
