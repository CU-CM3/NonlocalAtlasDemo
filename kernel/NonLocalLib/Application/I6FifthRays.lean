module

public import NonLocalLib.Application.I6FifthOrdinary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A one-dimensional boundary layer estimate along inward rays
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d : ℕ} {t b : ℝ}

theorem scaled_integral {g : ℝ → ℝ} (hc : Continuous g) (hp : ∀ x, 0 ≤ g x)
    (ht : t ∈ Icc (0:ℝ) 1) :
    t^2 * (∫ r in Icc (0:ℝ) 1, g (t*r)) ≤ ∫ r in Icc (0:ℝ) 1, g r := by
  have he := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1) g t
  rw [smul_eq_mul,mul_zero,mul_one,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc] at he
  rw [pow_two,mul_assoc,he]
  apply (mul_le_of_le_one_left (integral_nonneg fun r => hp r) ht.2).trans
  exact setIntegral_mono_set hc.continuousOn.integrableOn_Icc
    (Eventually.of_forall hp) (Eventually.of_forall (Icc_subset_Icc_right ht.2))

abbrev Ray (d : ℕ) := Plane d × Plane d

def walk (z : Ray d) (t : ℝ) := z.1 + t • z.2

def sample (g : Plane d → ℝ) (z : Ray d) := ∫ t in Icc (0:ℝ) 1, g (walk z t)

theorem walk_cont (z : Ray d) : Continuous (walk z) := by unfold walk; fun_prop

theorem walk_derivative (z : Ray d) (t r : ℝ) :
    HasDerivAt (fun a => walk z (t*a)) (t • z.2) r := by
  simpa only [walk,mul_one] using! (((hasDerivAt_id' r).const_mul t).smul_const z.2).const_add z.1

theorem ray_dist (f : Field d) (z : Ray d) (hb : ‖z.2‖ ≤ b)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ‖f.u z.1 - f.u (walk z t)‖^2 ≤ b^2 * sample (fun x => ‖f.grad x‖^2) z := by
  let g := fun r => ‖f.grad (walk z r)‖^2
  have hc : Continuous g := ((f.cgrad.comp (walk_cont z)).norm.pow 2)
  have hd (r : ℝ) (_ : r ∈ Ioo (0:ℝ) 1) :
      ∃ v, HasDerivAt (fun a => f.u (walk z (t*a))) v r ∧ ‖v‖^2 ≤ b^2 * t^2 * g (t*r) := by
    refine ⟨_,(f.first _).comp_hasDerivAt r (walk_derivative z t r),?_⟩
    let u := f.grad (walk z (t*r))
    have hm : ‖⟪u,t • z.2⟫‖ ≤ ‖u‖ * (t*b) := by
      apply (norm_inner_le_norm _ _).trans
      rw [norm_smul_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb ht.1) (norm_nonneg _)
    apply (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans_eq
    change (‖u‖ * (t*b))^2 = b^2 * t^2 * ‖u‖^2
    ring
  have he := Region.curve_bound
    (f := fun a => f.u (walk z (t*a))) (g := fun a => b^2 * t^2 * g (t*a))
    (f.cont.comp ((walk_cont z).comp (continuous_const.mul continuous_id)))
    (continuous_const.mul (hc.comp (continuous_const.mul continuous_id))) hd
  have hz : walk z 0 = z.1 := by simp [walk]
  rw [mul_zero,mul_one,hz,integral_const_mul,mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_left (scaled_integral hc (fun _ => sq_nonneg _) ht)
    (sq_nonneg b))

#print axioms ray_dist

end NonLocalLib.Application.I6.Graded.Fifth
