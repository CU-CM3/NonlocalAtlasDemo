module
public import NonLocalLib.Kernel.RadialCosine
public import NonLocalLib.Kernel.SliceRadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The absolute normal moment of a radial bond measure
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.SliceLimit
variable {d k : ℕ} {q n : Body d} {C K : ℝ} {W : ℝ → ℝ}
variable {J : Set (Body d)} {N b : Body d → Body d}

theorem radial_nonneg (d : ℕ) (hp : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ W t) :
    0 ≤ radialMass d W :=
  integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (pow_nonneg ht.1.le _) (hp t ⟨ht.1.le,ht.2⟩))

theorem moment_weight (q n : Body d) (W : ℝ → ℝ) (C : ℝ) (x : Body d) :
    (ball 0 1).indicator (fun y => weight C W y * ENNReal.ofReal |⟪n,direction q y⟫|) x =
      ENNReal.ofReal (C * moment W n x) := by
  by_cases hx : x ∈ ball 0 1
  · rw [indicator_of_mem hx,moment,observable,indicator_of_mem hx,weight,
      ← ENNReal.ofReal_mul' (abs_nonneg _)]
    by_cases h : x = 0
    · simp [h]
    have h0 := norm_pos_iff.mpr h
    rw [direction,ite_eq_right h,real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr h0)]
    congr 1
    field_simp
  simp [hx,moment,observable]

theorem bond_cosine (hd : d = k+1) (hk : 0 < k) (hn : ‖n‖ = 1)
    (q : Body d) (hC : 0 ≤ C) (hj : Measurable W)
    (hp : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ W t) (hW : ∀ t ∈ Ico (0:ℝ) 1, W t ≤ K) :
    (∫⁻ ξ, ENNReal.ofReal |⟪n,direction q ξ⟫| ∂bondMeasure d C W) =
      ENNReal.ofReal (C * (radialMass d W * (2 * omega k))) := by
  have hA : ∀ t ∈ Ico (0:ℝ) 1, |W t| ≤ K := fun t ht =>
    (abs_of_nonneg (hp t ht)).le.trans (hW t ht)
  have hm : Measurable (fun ξ => ENNReal.ofReal |⟪n,direction q ξ⟫|) :=
    ((show Continuous (fun x => |⟪n,x⟫|) by fun_prop).measurable.comp
      (direction_meas q)).ennreal_ofReal
  rw [bondMeasure,lintegral_withDensity_eq_lintegral_mul _ (weight_meas C hj) hm,
    ← lintegral_indicator measurableSet_ball,← weighted_moment hd hk hn hj hA,← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal ((moment_integrable hj hA n).const_mul C)]
  · exact lintegral_congr (moment_weight q n W C)
  filter_upwards with x
  apply mul_nonneg hC
  by_cases hx : x ∈ ball 0 1
  · rw [moment,observable,indicator_of_mem hx]
    rw [mem_ball,dist_zero_right] at hx
    exact mul_nonneg (hp _ ⟨norm_nonneg _,hx⟩) (abs_nonneg _)
  simp [moment,observable,hx]

#print axioms radial_nonneg
#print axioms moment_weight
#print axioms bond_cosine

end NonLocalLib.Kernel.Slicing
