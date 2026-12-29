module
public import NonLocalLib.Application.P19SharpComparison
public import NonLocalLib.Application.P19BodyForce
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · A radius-independent bound from the extension of the initial field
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

/-- Initial energy on a neighbourhood suffices for any bounded open U.
The constant is uniform over all choices of radius. -/
theorem time_from_extension [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hM : 0 ≤ M) (hx : ∀ᵐ z ∂volume.restrict U, ‖u₀ z‖ ≤ M)
    (hfin : lefm k O (zeroOutside u₀) a β W < ∞)
    (dim : 2 ≤ d) (hp : ∀ r, p.value r = f (r^2))
    (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T)) (v₀ : SliceField U (Body d)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : Radial), l.J = W → ∀ X V : ℝ → SliceField U (Body d),
      NonLocalLib.Application.P18P19.BondFlow.Classical ρ T load
        (Cohesive.gradient dim l hU.measurableSet p) u₀ v₀ X V →
        ∀ t ∈ Icc 0 T, Horizon.PD l.ε W f (X t) ≤ C ∧
          NonLocalLib.Kernel.Trajectory.total ρ (Cohesive.potential dim l p) X V t ≤ C := by
  let q := axes d 0
  have hq : ‖q‖ = 1 := (axes d).norm_eq_one _
  obtain ⟨F,hF⟩ := isCompact_Icc.exists_bound_of_continuousOn hload
  let E := (lefm k O (zeroOutside u₀) a β W).toReal + ρ / 2 * ‖v₀‖ ^ 2
  refine ⟨(√(1 + 2 * E) + F / √ρ * T)^2 / 2 + 1, by positivity, ?_⟩
  intro l hg X V h t ht
  have hm := Cohesive.motion dim hU.measurableSet hρ h
  have h₀ : NonLocalLib.Kernel.Trajectory.total ρ (Cohesive.potential dim l p) X V 0 ≤ E := by
    unfold NonLocalLib.Kernel.Trajectory.total E
    rw [h.1, h.2.1]
    have hle := sharp_exterior hd hk hq L hin hU hb hO hB hi hM hx l.radius
    rw [← force_price L hq dim hp hg hU u₀] at hle
    have hn : 0 ≤ Cohesive.potential dim l p u₀ := integral_nonneg fun _ => p.nonneg _
    have hle' := ENNReal.toReal_mono hfin.ne hle
    rw [ENNReal.toReal_ofReal hn] at hle'
    exact add_le_add hle' le_rfl
  have he := (hm.energy_bound hρ hF h₀ ht).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨(body_force_bounds L dim hp hg hU hb (X t)).1.trans (le_trans ?_ he),he⟩
  exact le_add_of_nonneg_right (by positivity)

#print axioms time_from_extension

end NonLocalLib.Application.P19.IntegralGeometry
