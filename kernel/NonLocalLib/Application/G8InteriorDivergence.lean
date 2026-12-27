module

public import NonLocalLib.Application.G8InteriorRadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curl symmetry and the divergence identity for the comparison field
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Interior
open MeasureTheory Filter Topology Set Metric
open Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}

local notation "dim" => finrank ℝ E

theorem norm_derivative (hx : x ≠ 0) :
    HasFDerivAt (fun z : E => ‖z‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hn := norm_pos_iff.mpr hx
  have h := ((hasFDerivAt_id (𝕜:=ℝ) x).norm_sq).sqrt (by simpa using hn.ne')
  have he : (fun z : E => √(‖id z‖^2)) = fun z : E => ‖z‖ := by
    ext z
    simp
  rw [he] at h
  convert h using 1
  ext z
  simp [smul_eq_mul]
  field_simp

theorem coef_derivative (x v : E) :
    fderiv ℝ coef x v = deriv (primitive dim) ‖x‖ * ‖x‖⁻¹ * ⟪x,v⟫ := by
  by_cases hx : x = 0
  · subst x
    have h : coef =ᶠ[𝓝 (0:E)] fun _ => 0 := by
      filter_upwards [ball_mem_nhds (0:E) (by norm_num : (0:ℝ)<1/4)] with z hz
      exact (vanish_small (mem_ball_zero_iff.mp hz)).2
    simp [h.fderiv_eq]
  have h := ((primitive_smooth dim).differentiable (by simp) ‖x‖).hasDerivAt.comp_hasFDerivAt
    x (norm_derivative hx)
  rw [show coef (E:=E) = primitive dim ∘ (fun z => ‖z‖) from rfl,h.fderiv]
  simp [smul_eq_mul,mul_assoc]

theorem field_derivative (x v w : E) :
    fderiv ℝ field x v w = coef x * ⟪v,w⟫ +
      (deriv (primitive dim) ‖x‖ * ‖x‖⁻¹) * ⟪x,v⟫ * ⟪x,w⟫ := by
  have h := (coef_smooth.differentiable (by simp) x).hasFDerivAt.smul
    ((innerSL ℝ (E:=E)).hasFDerivAt (x:=x))
  change fderiv ℝ ((coef (E:=E)) • ⇑(innerSL ℝ (E:=E)) : E → E →L[ℝ] ℝ) x v w = _
  rw [h.fderiv]
  simp [coef_derivative,smul_eq_mul]
  rfl

theorem field_symmetric (x v w : E) : fderiv ℝ field x v w = fderiv ℝ field x w v := by
  rw [field_derivative,field_derivative,real_inner_comm v w]
  ring

theorem telescope (b : OrthonormalBasis (Fin dim) ℝ E) (x : E) :
    ∑ i, fderiv ℝ field x (b i) (b i) = weight x - 2^dim * weight ((2:ℝ) • x) := by
  by_cases hx : x = 0
  · subst x
    have h := vanish_small (show ‖(0:E)‖ < 1/4 by norm_num)
    simp [field_derivative,h.1,h.2]
  have hn := norm_pos_iff.mpr hx
  have h₁ : ∑ i, ⟪x,b i⟫ * ⟪x,b i⟫ = ‖x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl (fun i _ => by rw [real_inner_comm (b i) x])
  simp only [field_derivative,real_inner_self_eq_norm_sq,b.norm_eq_one,one_pow,mul_one,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp_rw [mul_assoc (deriv _ _ * ‖x‖⁻¹),← Finset.mul_sum,h₁]
  rw [weight,weight,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2),← profile_id dim hn]
  unfold coef
  field_simp

end NonLocalLib.Application.G8.Interior
