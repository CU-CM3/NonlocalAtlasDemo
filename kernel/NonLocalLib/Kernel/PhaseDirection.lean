module
public import NonLocalLib.Kernel.PhaseTranslation
public import NonLocalLib.Kernel.SliceReadings
public import NonLocalLib.Kernel.SliceKernelMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directional bound for a truncated quadratic probe
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.PhaseField
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {d k : ℕ} {U : Set (Body d)} {q ξ : Body d} {ε : ℝ}
    {u v : Body d → ℝ} {G F : Body d → Body d}

def capped (s : ℝ) := min s 1
def unitWeight (_ : ℝ) := (1 : ℝ)

theorem WeakField.bound_one_direction (H : WeakField u G) (V : WeakField v F)
    (hd : d = k + 1) (hq : ‖q‖ = 1) (he : 0 < ε)
    (hv : ∀ᵐ x ∂volume, v x ∈ Icc (0:ℝ) 1) (hξ : ξ ∈ ball (0:Body d) 1) (U : Set (Body d)) :
    (∫⁻ x in U, ENNReal.ofReal (1 * unitWeight ‖ξ‖ / ε *
      capped ((u (x+ε • ξ) - u x)^2 / (ε*‖ξ‖)))) ≤ ENNReal.ofReal (diffuseBound v F G ε) := by
  by_cases hx : ξ = 0
  · simp [hx,capped]
  let e := direction q ξ
  let h := ε * ‖ξ‖
  have h₁ : ‖e‖ = 1 := dir_unit hq ξ
  have h₂ : 0 < h := mul_pos he (norm_pos_iff.mpr hx)
  have h₃ : h ≤ ε := mul_le_of_le_one_right he.le (mem_ball_zero_iff.mp hξ).le
  have h₄ : h • e = ε • ξ := by simpa [h,e,radius,hx] using radial_step hx q ε
  have ht : finrank ℝ (Body d) = k+1 := (finrank_euclideanSpace_fin ..).trans hd
  have hb := H.translation_gap V ht h₁ h₂ h₃ hv
  have hi := (H.gap_int e h₂).const_mul (1/ε)
  have hz : ∀ᵐ x ∂volume, 0 ≤ 1/ε * gap u e h x :=
    .of_forall fun _ => mul_nonneg (by positivity) (le_min (by positivity) zero_le_one)
  have ha : (∫⁻ x, ENNReal.ofReal (1/ε * gap u e h x)) ≤ ENNReal.ofReal (diffuseBound v F G ε) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi hz,integral_const_mul,one_div]
    exact ENNReal.ofReal_le_ofReal ((inv_mul_le_iff₀ he).mpr hb)
  refine (lintegral_mono_set (subset_univ U)).trans ?_
  rw [Measure.restrict_univ]
  simpa only [gap,h₄,h,capped,unitWeight,mul_one] using ha

#print axioms WeakField.bound_one_direction

end NonLocalLib.Kernel.PhaseField
