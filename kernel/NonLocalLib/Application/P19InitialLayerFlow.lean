module
public import NonLocalLib.Application.P19LayerData
public import NonLocalLib.Application.P19BodyForce
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · one bound determined before choosing the motion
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

/-- The spatial cost is finite before its real part is taken. Only the
initial fracture energy, layer size and material constants enter. -/
theorem force_initial [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hl : ThinLayer U B)
    (s : Deformation k U (⇑u₀)) (hfin : fractureEnergy s (axes d) a β W < ∞)
    (dim : 2 ≤ d) (hp : ∀ r, p.value r = f (r^2)) (hg : l.J = W) :
    Cohesive.potential dim l p u₀ ≤ 2 * (fractureEnergy s (axes d) a β W +
      allowance d K β B).toReal := by
  have hf := ENNReal.add_ne_top.mpr ⟨hfin.ne, allowance_finite d K β B⟩
  refine (body_force_bounds L dim hp hg hU hb u₀).2.trans (mul_le_mul_of_nonneg_left ?_
    (by norm_num))
  have h := ENNReal.toReal_mono hf (pd_initial hd hk L hin hU hb hl s l.radius)
  rwa [ENNReal.toReal_ofReal (pd_nonnegative L hU hb l.radius _)] at h

/-- The common energy bound is chosen before the horizon, its trajectory
or the limiting displacement. It controls both potential and kinetic energy. -/
theorem time_from_layer [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hl : ThinLayer U B)
    (s : Deformation k U (⇑u₀)) (hfin : fractureEnergy s (axes d) a β W < ∞)
    (dim : 2 ≤ d) (hp : ∀ r, p.value r = f (r^2))
    (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T)) (v₀ : SliceField U (Body d)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : Radial), l.J = W → ∀ X V : ℝ → SliceField U (Body d),
      NonLocalLib.Application.P18P19.BondFlow.Classical ρ T load
        (Cohesive.gradient dim l hU.measurableSet p) u₀ v₀ X V →
        ∀ t ∈ Icc 0 T, Horizon.PD l.ε W f (X t) ≤ C ∧
          NonLocalLib.Kernel.Trajectory.total ρ (Cohesive.potential dim l p) X V t ≤ C := by
  obtain ⟨F,hF⟩ := isCompact_Icc.exists_bound_of_continuousOn hload
  let E := 2 * (fractureEnergy s (axes d) a β W + allowance d K β B).toReal +
    ρ / 2 * ‖v₀‖ ^ 2
  refine ⟨(√(1 + 2 * E) + F / √ρ * T)^2 / 2 + 1, by positivity, ?_⟩
  intro l hg X V h t ht
  have hm := Cohesive.motion dim hU.measurableSet hρ h
  have hi : NonLocalLib.Kernel.Trajectory.total ρ (Cohesive.potential dim l p) X V 0 ≤ E := by
    unfold NonLocalLib.Kernel.Trajectory.total E
    rw [h.1, h.2.1]
    exact add_le_add (force_initial hd hk L hin hU hb hl s hfin dim hp hg) le_rfl
  have he := (hm.energy_bound hρ hF hi ht).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨(body_force_bounds L dim hp hg hU hb (X t)).1.trans (le_trans ?_ he),he⟩
  exact le_add_of_nonneg_right (by positivity)

#print axioms force_initial
#print axioms time_from_layer

end NonLocalLib.Application.P19.IntegralGeometry
