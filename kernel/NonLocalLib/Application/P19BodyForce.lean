module
public import NonLocalLib.Application.P19ExteriorWork
public import NonLocalLib.Application.P19RealLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · comparison of the exact two energies at every horizon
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

/-- This comparison uses both orientations for the energy whose gradient
appears in the equation. It also applies to data with a nonzero trace. -/
theorem body_force_bounds [NeZero d] (L : Material W f K a β)
    (dim : 2 ≤ d) (hp : ∀ r, p.value r = f (r^2)) (hl : l.J = W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (x : SliceField U (Body d)) :
    Horizon.PD l.ε W f x ≤ Cohesive.potential dim l p x ∧
    Cohesive.potential dim l p x ≤ 2 * Horizon.PD l.ε W f x := by
  let q := axes d 0
  have hq : ‖q‖ = 1 := (axes d).norm_eq_one _
  have hn : 0 ≤ Cohesive.potential dim l p x := integral_nonneg fun _ => p.nonneg _
  have ha := force_price L hq dim hp hl hU x
  constructor
  · rw [← ENNReal.ofReal_le_ofReal_iff hn, ha, physical_slice L hq hU hb l.radius]
    unfold exteriorPrice Projection.potential
    exact lintegral_mono_set (subset_univ U)
  · have he := mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (pd_nonnegative L hU hb l.radius x)
    rw [← ENNReal.ofReal_le_ofReal_iff he, ha, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_ofNat, ← exact_count L hq hU hb l.radius x]
    exact le_self_add

#print axioms body_force_bounds

end NonLocalLib.Application.P19.IntegralGeometry
