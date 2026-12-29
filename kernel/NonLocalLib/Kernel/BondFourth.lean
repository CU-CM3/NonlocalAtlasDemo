module
public import NonLocalLib.Kernel.NormalizedWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The fourth angular moment for unscaled bond data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.SliceLimit
variable {d k : ℕ} {q n : Body d} {C K : ℝ} {W : ℝ → ℝ}
variable {J : Set (Body d)} {N b : Body d → Body d}

open NonLocalLib.Kernel.Isotropic

def product4 (x y u v z : Body d) := ⟪x,z⟫ * ⟪y,z⟫ * ⟪u,z⟫ * ⟪v,z⟫

theorem four_weight (q x y u v ξ : Body d) (W : ℝ → ℝ) :
    (ball 0 1).indicator (fun z => W ‖z‖ * ‖z‖ * product4 x y u v (direction q z)) ξ =
      four (quotient W) x y u v ξ := by
  by_cases hz : ξ = 0
  · simp [hz,four]
  have hn := norm_pos_iff.mpr hz
  by_cases hx : ‖ξ‖ < 1
  · rw [indicator_of_mem (show ξ ∈ ball 0 1 by simpa using hx)]
    simp only [four,quotient,ite_eq_left hx,product4,direction,ite_eq_right hz,real_inner_smul_right]
    field_simp
  simp [hx,four,quotient]

theorem bond_fourth [NeZero d] (hj : Measurable W) (hp : ∀ r ∈ Ico (0:ℝ) 1, 0 ≤ W r)
    (hW : ∀ r ∈ Ico (0:ℝ) 1, W r ≤ K) (hr : 0 < radialMass d W) (hC : 0 ≤ C)
    (q x y u v : Body d) :
    (∫ ξ, product4 x y u v (direction q ξ) ∂bondMeasure d C W) =
      C * (omega d * radialMass d W) / (d+2:ℝ) *
        (⟪x,y⟫ * ⟪u,v⟫ + ⟪x,u⟫ * ⟪y,v⟫ + ⟪y,u⟫ * ⟪x,v⟫) := by
  have h := (normalize_weight hj hp hW hr).fourth x y u v
  rw [finrank_euclideanSpace_fin] at h
  have hx := omega_pos d
  have he := calc
    (∫ ξ, product4 x y u v (direction q ξ) ∂bondMeasure d C W) =
        C * ∫ ξ in ball 0 1, W ‖ξ‖ * ‖ξ‖ * product4 x y u v (direction q ξ) := by
      rw [bondMeasure,integral_withDensity_eq_integral_toReal_smul (weight_meas C hj)
        (Eventually.of_forall fun ξ => ENNReal.ofReal_lt_top),← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_ball
      intro ξ hξ
      rw [mem_ball,dist_zero_right] at hξ
      simp only [weight]
      rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hC
        (hp _ ⟨norm_nonneg _,hξ⟩)) (norm_nonneg _)),smul_eq_mul]
      ring
    _ = C * (omega d * radialMass d W) * ∫ ξ, four (radialProfile d W) x y u v ξ := by
      rw [← integral_indicator measurableSet_ball,← integral_const_mul,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ξ
      rw [four_weight, four, four, radialProfile]
      ring_nf
      field_simp
  rw [he,← h]
  field_simp

#print axioms four_weight
#print axioms bond_fourth

end NonLocalLib.Kernel.Slicing
