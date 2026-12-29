module
public import NonLocalLib.Application.P19OuterLimit
public import NonLocalLib.Application.P19Fracture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From physical offsets in the cohesive force to scaled bonds
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19Slicing
open scoped RealInnerProductSpace
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit
open scoped ENNReal
open NonLocalLib.Application.P19

variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {f J : ℝ → ℝ} {a b M K ε : ℝ} {δ : ℕ → ℝ}
variable {x : SliceField U (Body d)} {w : Body d → Body d}

open NonLocalLib.Application.P18P19.BondFlow
open NonLocalLib.Kernel.Trajectory
variable {k : Radial} {p : Profile} {dim : 2 ≤ d}

theorem reference_volume (dim : 2 ≤ d) (k : Radial) :
    Cohesive.volumeFactor d k = k.ε * (k.ε^d * Horizon.omega d) := by
  have : NeZero d := ⟨by omega⟩
  rw [Cohesive.volumeFactor,Measure.real,Measure.addHaar_ball volume _ k.radius.le,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg k.radius.le _),
    show Module.finrank ℝ (Space d) = d by simp [Space]]
  rfl

theorem offset_strain (dim : 2 ≤ d) (k : Radial) (u : SliceField U (Body d))
    (ξ y : Body d) :
    (Cohesive.bonds dim k).strain u (k.ε • ξ,y) ^ 2 =
      axial k.ε (zeroOutside u) (ξ,y)^2 / (k.ε * ‖ξ‖) := by
  have e : Cohesive.direction (k.ε • ξ) = Cohesive.direction ξ := by
    rw [Cohesive.direction,norm_smul,Real.norm_of_nonneg k.radius.le,smul_smul,
      mul_inv_rev,mul_assoc,inv_mul_cancel₀ k.radius.ne',mul_one]
    rfl
  change (⟪Cohesive.direction (k.ε • ξ),zeroOutside u (y+k.ε • ξ) -
    zeroOutside u y⟫ / Real.sqrt ‖k.ε • ξ‖) ^ 2 = _
  rw [div_pow,Real.sq_sqrt (norm_nonneg _),e,norm_smul,Real.norm_of_nonneg k.radius.le,
    real_inner_comm]
  rfl

theorem offset_row (dim : 2 ≤ d) (k : Radial)
    (hp : ∀ r, p.value r = f (r^2)) (u : SliceField U (Body d)) (y : Body d) :
    (∫ z, p.value ((Cohesive.bonds dim k).strain u (z,y)) ∂(Cohesive.bonds dim k).m) =
      (∫ ξ in ball (0:Body d) 1, k.J ‖ξ‖ * Horizon.fee k.ε f (zeroOutside u) ξ y) /
        (k.ε * Horizon.omega d) := by
  let m := Cohesive.radial d k
  let v := fun z => p.value ((Cohesive.bonds dim k).strain u (z,y))
  let g := fun z => (m.density (Space d) z).toReal * v z
  change (∫ z, v z ∂m.measure (Space d)) = _
  rw [Radial.measure,integral_withDensity_eq_integral_toReal_smul (m.measurable _)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  change (∫ z in ball (0:Body d) k.ε, g z) = _
  have h := Horizon.scaled_ball k.radius g (0:Body d)
  simp only [zero_add] at h
  have eq : (∫ ξ in ball (0:Body d) 1, g (k.ε • ξ)) =
      (Cohesive.volumeFactor d k)⁻¹ *
        ∫ ξ in ball (0:Body d) 1, k.J ‖ξ‖ * Horizon.fee k.ε f (zeroOutside u) ξ y := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_ball
    intro ξ hξ
    have hj := (k.magnitude ‖ξ‖ ⟨norm_nonneg _,(mem_ball_zero_iff.mp hξ).le⟩).1
    change (ENNReal.ofReal ((Cohesive.volumeFactor d k)⁻¹ *
      k.J (‖k.ε • ξ‖ / k.ε))).toReal * p.value
        ((Cohesive.bonds dim k).strain u (k.ε • ξ,y)) = _
    rw [norm_smul,Real.norm_of_nonneg k.radius.le,mul_div_cancel_left₀ _ k.radius.ne',
      ENNReal.toReal_ofReal (mul_nonneg (inv_pos.mpr (Cohesive.volumePos d k)).le hj),
      hp,offset_strain,mul_assoc]
    rfl
  rw [eq,reference_volume dim] at h
  have he := k.radius
  have ho := Horizon.omega_pos d
  field_simp at h ⊢
  linarith

#print axioms reference_volume
#print axioms offset_strain
#print axioms offset_row

end NonLocalLib.Application.P19Slicing
