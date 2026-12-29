module
public import NonLocalLib.Application.P19InitialCriterion
public import NonLocalLib.Application.P19TraceWork
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Identifying the initial and evolving work terms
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

theorem surrounding (hb : Bornology.IsBounded U) :
    ∃ O, IsOpen O ∧ Bornology.IsBounded O ∧ closure U ⊆ O := by
  obtain ⟨R,hR⟩ := hb.closure.exists_norm_le
  exact ⟨ball 0 (R+1),isOpen_ball,Metric.isBounded_ball,fun x hx =>
    mem_ball_zero_iff.mpr ((hR x hx).trans_lt (lt_add_one _))⟩

theorem charged_finite [NeZero d] (hd : d = k + 1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hl : ThinLayer U B) (hM : 0 ≤ M) (hx : ∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M) :
    charged k x a β W < ∞ ↔ lefm k U (⇑x) a β W < ∞ := by
  obtain ⟨O,ho,ho',hi⟩ := surrounding hb
  obtain ⟨w,hw⟩ := has_version hU hM hx
  rw [← extension_identity hd hk hq L hin hU hb ho ho' hi hl hM hx]
  exact extension_iff hd hk hq L hin hU hb ho ho' hi hl hM hw

/-- A weak velocity tested against arbitrary time differentiable
Hilbert-space probes vanishing at the endpoints. -/
def velocityOf (T : ℝ) (y : ℝ → SliceField U (Body d))
    (z : NonLocalLib.Kernel.Trajectory.Path T (SliceField U (Body d))) : Prop :=
  ∀ ψ dψ : ℝ → SliceField U (Body d), ContinuousOn dψ (Icc 0 T) →
    (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (dψ t) (Icc 0 T) t) → ψ 0 = 0 → ψ T = 0 →
    (∫ t in Icc (0 : ℝ) T, ⟪z t, ψ t⟫) = -(∫ t in Icc (0 : ℝ) T, ⟪y t, dψ t⟫)

#print axioms surrounding
#print axioms charged_finite

end NonLocalLib.Application.P19.IntegralGeometry
