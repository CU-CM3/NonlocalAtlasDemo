module

public import NonLocalLib.Application.E6CylinderField
public import NonLocalLib.Kernel.Interaction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weighted trace inequality along an oblique ray
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Gradient

open E5Harmonic E6Continue.Column

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Set E} {σ : ℝ}

noncomputable def factor (σ : ℝ) : ℝ := 1 + ∫ t in Ioc (0:ℝ) 1, t^(σ-1)

theorem factor_pos (σ : ℝ) : 0 < factor σ :=
  add_pos_of_pos_of_nonneg one_pos
    (setIntegral_nonneg measurableSet_Ioc fun _ h => Real.rpow_nonneg h.1.le _)

theorem along_ray {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 2) (d : ℝ → ℝ) (hd : Continuous d) :
    (∫ t in Ioc (0:ℝ) 1, d t)^2 ≤
      factor σ * ∫ t in Ioc (0:ℝ) 1, t^(1-σ) * d t ^ 2 := by
  let w := fun t : ℝ => |t|^(1-σ)
  let g := fun t : ℝ => t^(σ-1)
  have hw (t : ℝ) : 0 ≤ w t := Real.rpow_nonneg (abs_nonneg _) _
  have h₁ : IntegrableOn (fun t : ℝ => t^(1-σ)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith [hσ.2]))
  have h₂ : IntegrableOn g (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith [hσ.1]))
  have h₃ : IntegrableOn d (Ioc 0 1) := hd.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h₄ : IntegrableOn (fun t => t^(1-σ) * d t ^ 2) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h₁).mul_continuousOn
        (hd.pow 2).continuousOn)
  have he (t : ℝ) (hp : 0 < t) : w t * g t = 1 := by
    rw [show w t = t^(1-σ) by simp [w,abs_of_pos hp],show g t = t^(σ-1) by rfl,
      ← Real.rpow_add hp,show 1-σ+(σ-1)=0 by ring,Real.rpow_zero]
  have h₅ : (fun t => w t * d t ^ 2) =ᵐ[volume.restrict (Ioc 0 1)]
      fun t => t^(1-σ)*d t ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    simp only [w,abs_of_pos h.1]
  have h₆ : (fun t => w t * g t ^ 2) =ᵐ[volume.restrict (Ioc 0 1)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    rw [sq,← mul_assoc,he t h.1,one_mul]
  have h₇ : (fun t => w t * (d t * g t)) =ᵐ[volume.restrict (Ioc 0 1)] d := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    rw [mul_comm (d t),← mul_assoc,he t h.1,one_mul]
  have hb := NonLocalLib.Kernel.Interaction.weighted_square_bound
    (factor_pos σ) hw (h₄.congr h₅.symm) (h₂.congr h₆.symm) (h₃.congr h₇.symm)
    (by rw [integral_congr_ae h₆]; exact le_add_of_nonneg_left zero_le_one)
  rwa [integral_congr_ae h₇,integral_congr_ae h₅] at hb

def slope (v : E) : Space E := WithLp.toLp 2 (v,1)
def rayPoint (x v : E) (t : ℝ) : Space E := base x + t • slope v

omit [FiniteDimensional ℝ E] in
theorem ray_formula (x v : E) (t : ℝ) :
    rayPoint x v t = WithLp.toLp 2 (x+t • v,t) := by
  apply WithLp.ofLp_injective 2
  simp [rayPoint,base,slope]

theorem segment (hσ : σ ∈ Ioo (0:ℝ) 2) {u : Space E → ℝ} (hu : Core Ω u)
    (x v : E) (hx : x+v ∉ Ω) :
    foot u x ^ 2 ≤ factor σ * ‖slope v‖^2 *
      ∫ t in Ioc (0:ℝ) 1, ‖field σ u (x+t • v,t)‖^2 := by
  let d := fun t => ⟪∇ u (rayPoint x v t),slope v⟫
  have hc : Continuous (rayPoint x v) := continuous_const.add (continuous_id.smul continuous_const)
  have hd : Continuous d := (hu.grad_cont.comp hc).inner continuous_const
  have h₁ (t) : HasDerivAt (rayPoint x v) (slope v) t := by
    have hh := ((hasDerivAt_id' t).smul_const (slope v)).const_add (base x)
    rw [one_smul] at hh
    exact hh
  have h₂ (t) : HasDerivAt (fun s => u (rayPoint x v s)) (d t) t :=
    (hu.diff _).hasGradientAt.hasFDerivAt.comp_hasDerivAt t (h₁ t)
  have h₃ : u (rayPoint x v 1) = 0 := by
    by_contra hh
    have h := hu.lateral _ (subset_tsupport u hh)
    rw [ray_formula,one_smul] at h
    exact hx h
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => u (rayPoint x v t))
    (fun t _ => h₂ t) (hd.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one,h₃,zero_sub,
    show rayPoint x v 0 = base x by simp [rayPoint]] at he
  have hs := along_ray hσ d hd
  rw [he,neg_sq] at hs
  refine hs.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (factor_pos σ).le
  rw [← integral_const_mul]
  have hw (f : ℝ → ℝ) (hf : Continuous f) :
      IntegrableOn (fun t : ℝ => t^(1-σ) * f t ^ 2) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith [hσ.2])).mul_continuousOn
        (hf.pow 2).continuousOn)
  have hv : (fun t => ‖field σ u (x+t • v,t)‖^2) =ᵐ[volume.restrict (Ioc 0 1)]
      fun t => t^(1-σ) * ‖∇ u (rayPoint x v t)‖^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [ray_formula,field,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    exact congrArg (fun s => s * ‖∇ u (WithLp.toLp 2 (x+t • v,t))‖^2)
      (Real.sq_sqrt (Real.rpow_nonneg ht.1.le _))
  have hi := hw _ (hu.grad_cont.comp hc).norm
  apply integral_mono_ae (hw d hd) ((hi.congr hv.symm).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hv] with t ht heq
  rw [heq,mul_left_comm,mul_comm (‖slope v‖^2),← mul_pow]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((abs_real_inner_le_norm _ _).trans
    (le_abs_self _))) (Real.rpow_nonneg ht.1.le _)

end NonLocalLib.Application.E6Cylinder
