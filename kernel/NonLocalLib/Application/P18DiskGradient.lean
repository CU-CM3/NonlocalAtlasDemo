module
public import NonLocalLib.Application.P18ScaledForce
public import NonLocalLib.Application.P18DiskScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · The backward difference in (1.13) as the actual L² first variation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondPassage
open NonLocalLib.Kernel.FractureScale NonLocalLib.Kernel.Trajectory
open NonLocalLib.Application.P18P19.BondFlow
variable {U S : Set (Body 2)} {φ : Body 2 → ℝ} {G : Body 2 → Body 2} {q : Body 2}
variable {f p J : ℝ → ℝ} {a b K C M B ε T ρ t : ℝ} {δ : ℕ → ℝ}
variable {u v g : SliceField U ℝ} {z : ℕ → SliceField U ℝ}

/-- The scaled expression (1.13). With S = univ the stress is evaluated
on the zero extension at both origins. With S = U the start-point
mask is applied before the backward difference, as in the variation of (1.5). -/
def diskGradient (S : Set (Body 2)) (J p : ℝ → ℝ) (ε : ℝ)
    (w : Body 2 → ℝ) (x : Body 2) :=
  ∫ ξ in ball (0:Body 2) 1, ‖ξ‖ * J ‖ξ‖ *
    ((directed S p ε w ξ (x-ε • ξ) - directed S p ε w ξ x) / (ε*‖ξ‖))

theorem endpoint_scaled (S : Set (Body 2)) (H : Law f p a b) (k : Radial)
    (u : SliceField U ℝ) (x : Body 2) :
    endpointForce (Antiplane.bonds k).m (selected S H k u) x =
      diskGradient S k.J p k.ε (zeroOutside u) x := by
  rw [endpointForce,disk_scale,diskGradient]
  apply setIntegral_congr_fun measurableSet_ball
  intro ξ _
  dsimp only
  rw [sub_div,scaled_force,scaled_force]
  by_cases h : ξ = 0
  · simp [h]
  have he := k.radius
  have hn := norm_pos_iff.mpr h
  field_simp

theorem disk_first_variation (hU : IsOpen U) (hS : MeasurableSet S)
    (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K) (he : 0 < ε)
    (hg : ⇑g =ᵐ[volume.restrict U] diskGradient S J p ε (zeroOutside u)) :
    HasFDerivAt (physicalEnergy U S J f ε) (innerSL ℝ g) u := by
  let k := sample he hj hJ
  have h : g = reaction hU S H k u := by
    refine ext_inner_right ℝ fun v => ?_
    rw [← selected_pair hU hS H k u v,L2.inner_def]
    calc
      _ = ∫ x in U, endpointForce (Antiplane.bonds k).m (selected S H k u) x * v x := by
        refine integral_congr_ae ?_
        filter_upwards [hg] with x hx
        rw [Real.inner_apply,hx,endpoint_scaled]
        rfl
      _ = _ := by
        rw [← integral_indicator hU.measurableSet]
        refine integral_congr_ae (.of_forall fun x => ?_)
        by_cases h : x ∈ U <;> simp [zeroOutside,h]
  rw [h]
  exact physical_derivative hU S H k u

#print axioms endpoint_scaled
#print axioms disk_first_variation

end NonLocalLib.Application.P18.ScalarSections
