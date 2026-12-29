module
public import NonLocalLib.Application.P19DataVersion
public import NonLocalLib.Application.P19MeanPrice
public import NonLocalLib.Kernel.LayerEstimate
public import NonLocalLib.Kernel.ConvexLayer
public import NonLocalLib.Application.P19PhysicalLower
public import NonLocalLib.Application.P19RealLower
public import NonLocalLib.Application.P19ExteriorWork
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · initial energy from the actual deformation and the boundary layer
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

/-- A uniform allowance for starts within one horizon of the exterior. -/
def allowance (d : ℕ) (K β B : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (normalization d * K * β * B) * volume (ball (0 : Body d) 1)

theorem allowance_finite (d : ℕ) (K β B : ℝ) : allowance d K β B ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne

/-- The upper estimate takes the exact bulk and jump cost on the open body.
It does not discard bonds with their second endpoint outside the body. -/
theorem pd_initial [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hl : ThinLayer U B)
    (s : Deformation k U (⇑x)) (he : 0 < ε) :
    ENNReal.ofReal (Horizon.PD ε W f x) ≤ fractureEnergy s (axes d) a β W +
      allowance d K β B := by
  let q := axes d 0
  have hq : ‖q‖ = 1 := (axes d).norm_eq_one _
  obtain ⟨t,ht⟩ := s.same_energy (zero_inside hU x).symm (axes d) a β W
  have hh := t.price_le hd hk (axes d) hq L
    ((positive_moment_iff L.meas L.nonneg L.bound).mpr hin)
  rw [physical_slice L hq hU hb he, ← ht]
  exact ((longitudinal hq).layer_bound hq (normalization_nonneg d) L.cap L.meas L.bound
    L.nonneg L.concave L.continuous L.initial L.start L.stop hU hb (zero_meas hU x)
    (MemLp.ae_eq (zero_inside hU x).symm (Lp.memLp x)) hl he).trans (add_le_add hh le_rfl)

#print axioms allowance_finite
#print axioms pd_initial

end NonLocalLib.Application.P19.IntegralGeometry
