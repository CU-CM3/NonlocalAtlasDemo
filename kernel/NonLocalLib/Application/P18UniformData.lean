module
public import NonLocalLib.Application.P18PlanarData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Choose the energy constant before the shrinking horizons or evolving family
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.FractureScale
variable {U : Set (Body 2)}
variable {f J : ℝ → ℝ} {a b K : ℝ}
open NonLocalLib.Kernel.Trajectory
variable {ρ T : ℝ} {load : ℝ → SliceField U ℝ} {q : Body 2}
    {u v A₀ g : ℕ → ℝ → SliceField U ℝ} {δ : ℕ → ℝ}
open NonLocalLib.Application.P18Translations NonLocalLib.Kernel.Slicing

theorem data_bound
    (hq : ‖q‖ = 1) (hK : 0 ≤ K) (hj : Measurable J) (hrm : 0 < radialMass 2 J)
    (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ∈ Icc 0 K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hconv : Convex ℝ U) (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T))
    (u₀ v₀ : SliceField U ℝ)
    (h₀ : PlanarData U (zeroOutside u₀) a b J) :
    ∃ R : ℝ, 0 < R ∧
    ∀ (ε : ℝ), 0 < ε → ∀ u v A g : ℝ → SliceField U ℝ,
      Motion ρ T load (stored U J f ε) u v A g → u 0 = u₀ → v 0 = v₀ →
      ∀ t ∈ Icc 0 T, NonLocalLib.Kernel.Trajectory.total ρ (stored U J f ε) u v t ≤ R := by
  obtain ⟨s,_,hinit⟩ := planar_data hU hb h₀
  obtain ⟨B,hB⟩ := planar_initial_bound s hq hK hj hJ hrm hc hf ha hr ht hconv hb hinit
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hload
  let C := B + ρ/2 * ‖v₀‖^2
  refine ⟨(Real.sqrt (1+2*C) + L / Real.sqrt ρ * T)^2/2 + 1,by positivity,?_⟩
  intro ε hε u v A g h hu hv t ht'
  have hi : NonLocalLib.Kernel.Trajectory.total ρ (stored U J f ε) u v 0 ≤ C := by
    rw [NonLocalLib.Kernel.Trajectory.total,hu,hv]
    exact add_le_add (hB _ hε) le_rfl
  exact (h.energy_bound hρ hL hi ht').trans (le_add_of_nonneg_right zero_le_one)

#print axioms data_bound

end NonLocalLib.Application.P18.ScalarSections
