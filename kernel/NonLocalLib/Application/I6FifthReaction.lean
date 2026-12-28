module

public import NonLocalLib.Application.I6FifthInjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The reaction operator for a bounded, nonnegative potential
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
namespace Form
variable (D : Form T B A)

def isotropic := ∀ᵐ x ∂baseVol T, ∀ v : Plane d, ⟪v,D.diffusion x v⟫ = ‖v‖^2

variable (u v : Lp ℝ 2 (baseVol T))

theorem pot_mem : MemLp (fun x => D.reaction x * u x) 2 (baseVol T) := by
  apply (Lp.memLp u).of_le_mul (c := A) (D.measurable.mul (Lp.aestronglyMeasurable u))
  filter_upwards [D.nonnegative] with x hx
  rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg hx.1]
  exact mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _)

def pot := (D.pot_mem u).toLp _

theorem pot_ae : ∀ᵐ x ∂baseVol T, D.pot u x = D.reaction x * u x :=
  (D.pot_mem u).coeFn_toLp

theorem pot_add : D.pot (u+v) = D.pot u + D.pot v := by
  apply Lp.ext
  filter_upwards [D.pot_ae (u+v),D.pot_ae u,D.pot_ae v,Lp.coeFn_add u v,
    Lp.coeFn_add (D.pot u) (D.pot v)] with x h₀ h₁ h₂ h₃ h₄
  rw [h₀,h₃,h₄,Pi.add_apply,Pi.add_apply,h₁,h₂,mul_add]

theorem pot_symm : ⟪D.pot u,v⟫ = ⟪D.pot v,u⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [D.pot_ae u,D.pot_ae v] with x h₁ h₂
  rw [Real.inner_apply,Real.inner_apply,h₁,h₂]
  ring

theorem pot_cost : ‖D.pot u‖^2 ≤ A * ⟪D.pot u,u⟫ := by
  rw [norm_sq_int,L2.inner_def,← integral_const_mul]
  apply integral_mono_ae (l2_sq _) ((L2.integrable_inner _ _).const_mul _)
  filter_upwards [D.pot_ae u,D.nonnegative] with x hv hn
  rw [hv,Real.inner_apply,Real.norm_eq_abs,sq_abs]
  nlinarith only [mul_nonneg (mul_nonneg hn.1 (sub_nonneg.mpr hn.2)) (sq_nonneg (u x))]

theorem residual_cost : ‖A • u - D.pot u‖^2 + A * ⟪D.pot u,u⟫ ≤ A^2 * ‖u‖^2 := by
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_comm (D.pot u),norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs]
  linarith only [D.pot_cost u]

theorem split_energy (hi : D.isotropic) (w : F) :
    ‖w‖^2 = ‖D.grad w‖^2 + ⟪D.pot (B.inc w),B.inc w⟫ := by
  rw [D.energy,norm_sq_int,L2.inner_def,← integral_add (l2_sq _) (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [hi,D.pot_ae (B.inc w)] with x hx hv
  rw [hx,hv,Real.inner_apply]
  ring

theorem mixed (hi : D.isotropic) (w r : F) :
    ⟪w,r⟫ = ⟪D.grad w,D.grad r⟫ + ⟪D.pot (B.inc w),B.inc r⟫ := by
  have he := D.split_energy hi (w+r)
  rw [map_add,map_add,D.pot_add,inner_add_left,inner_add_right,inner_add_right,
    D.pot_symm (B.inc r) (B.inc w),norm_add_sq_real,norm_add_sq_real] at he
  linarith only [he,D.split_energy hi w,D.split_energy hi r]

#print axioms mixed
#print axioms residual_cost

end Form

end NonLocalLib.Application.I6.Graded.Fifth
