module
public import NonLocalLib.Application.P19GradientLimit
public import NonLocalLib.Application.P19BodyForce
public import NonLocalLib.Kernel.InteriorDense
public import NonLocalLib.Kernel.ForceTests
public import NonLocalLib.Kernel.ContinuousWork
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Uniform control of the tested vector accelerations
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
open NonLocalLib.Kernel.TimeProbes
variable {Ψ dΨ d₂Ψ : ℝ → SliceField U (Body d)} {Φ : ℝ → Body d → Body d}
  {G : ℝ → Body d → Body d →L[ℝ] Body d} {F : ℝ × Body d → Body d}

theorem tested_motion [NeZero d] (L : Material W f K a β) (H : Law f df a β)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hq : ‖q‖ = 1)
    (dim : 2 ≤ d) (hp : ∀ r, p.value r = f (r^2)) (hρ : 0 < ρ)
    (hload : ContinuousOn load (Icc 0 T)) (hg : ∀ n, (g n).J = W)
    (hs : ∀ n, NonLocalLib.Application.P18P19.BondFlow.Classical ρ T load
      (Cohesive.gradient dim (g n) hU.measurableSet p) u₀ v₀ (X n) (V n))
    (hC : 0 ≤ C) (he : ∀ n, ∀ t ∈ Icc 0 T,
      NonLocalLib.Kernel.Trajectory.total ρ (Cohesive.potential dim (g n) p) (X n) (V n) t ≤ C) :
    TestedBound T (fun n t => ρ⁻¹ • (load t -
      Cohesive.gradient dim (g n) hU.measurableSet p (X n t))) (innerTests U (Body d)) := by
  have hm := fun n => Cohesive.motion dim hU.measurableSet hρ (hs n)
  refine testedAcceleration hρ hload hm ?_
  rintro x ⟨φ,hφ,hk,ht,hx⟩
  obtain ⟨N,hN⟩ := (hk.fderiv ℝ).exists_bound_of_continuous (hφ.continuous_fderiv one_ne_zero)
  refine ⟨4*a*(2*C) + 2*(∫ y, insideCost U N y ∂(bondMeasure d (normalization d) W).prod volume),?_⟩
  intro n t ht'
  have hc (j) : Horizon.PD (g j).ε W f (X j t) ≤ C :=
    (body_force_bounds L dim hp (hg j) hU hb _).1.trans
      ((le_add_of_nonneg_right (mul_nonneg (half_pos hρ).le (sq_nonneg _))).trans (he j t ht'))
  exact gradient_budget dim L H hp hU hb hq hg hC hc hφ ht hN hx n

#print axioms tested_motion

end NonLocalLib.Application.P19.IntegralGeometry
