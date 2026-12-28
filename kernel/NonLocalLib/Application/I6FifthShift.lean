module

public import NonLocalLib.Application.I6FifthReaction
public import NonLocalLib.Application.I6FifthContraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dense-range reduction for the bounded reaction term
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

def agrees (x : Lp ℝ 2 (baseVol T)) (v : F) :=
  ∀ w : F, ⟪x,B.inc w⟫ = ⟪D.grad v,D.grad w⟫ + A * ⟪B.inc v,B.inc w⟫

def shifted : Submodule ℝ (Lp ℝ 2 (baseVol T)) where
  carrier := {x | ∃ v ∈ D.strong, D.agrees x v}
  zero_mem' := ⟨0,D.strong.zero_mem,by intro w; simp⟩
  add_mem' := by
    rintro x y ⟨v,hv,hx⟩ ⟨w,hw,hy⟩
    refine ⟨v+w,D.strong.add_mem hv hw,?_⟩
    intro z
    rw [map_add,map_add,inner_add_left,inner_add_left,inner_add_left,hx z,hy z]
    ring
  smul_mem' := by
    rintro r x ⟨v,hv,hx⟩
    refine ⟨r • v,D.strong.smul_mem _ hv,?_⟩
    intro z
    rw [map_smul,map_smul,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,hx z]
    ring

def residual (v : F) := A • B.inc v - D.pot (B.inc v)

theorem gap (hi : D.isotropic) (ha : 1 ≤ A) {v : F} {x : Lp ℝ 2 (baseVol T)}
    (hx : D.agrees x v) : ‖D.residual v‖^2 + A * ‖v‖^2 ≤ ‖x‖^2 := by
  have h₀ := hx v
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h₀
  have h₁ := sq_nonneg ‖x-A • B.inc v‖
  rw [norm_sub_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_right,h₀] at h₁
  rw [D.split_energy hi,residual]
  linarith only [h₁,D.residual_cost (B.inc v),
    mul_nonneg (zero_le_one.trans ha) (sq_nonneg ‖D.grad v‖)]

theorem ratio (v : F) :
    ‖D.residual v‖^2 ≤ (A*‖B.inc‖)^2 * ‖v‖^2 := by
  have h₀ := D.pot_cost (B.inc v)
  have h₁ := D.residual_cost (B.inc v)
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (B.inc.le_opNorm v) 2
  rw [mul_pow,mul_assoc,← mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))
  unfold residual
  linarith only [h₀,h₁,sq_nonneg ‖D.pot (B.inc v)‖]

variable [CompleteSpace F]

def loads := D.strong.comap B.inc.adjoint.toLinearMap

theorem transfer (hi : D.isotropic) (ha : 1 ≤ A) (dense : Dense (D.shifted : Set (Lp ℝ 2 (baseVol T)))) :
    Dense (D.loads : Set (Lp ℝ 2 (baseVol T))) := by
  have hp : 0 < A := zero_lt_one.trans_le ha
  apply dense_transfer D.loads D.shifted hp (sq_nonneg (A*‖B.inc‖)) dense
  rintro x ⟨v,hv,hx⟩
  have he : B.inc.adjoint (x-D.residual v) = v := by
    apply ext_inner_right ℝ
    intro w
    rw [B.inc.adjoint_inner_left,inner_sub_left,D.mixed hi,hx w,residual,
      inner_sub_left,real_inner_smul_left]
    ring
  refine ⟨x-D.residual v,show B.inc.adjoint (x-D.residual v) ∈ D.strong from he.symm ▸ hv,?_⟩
  rw [sub_sub_cancel]
  have h₀ := mul_le_mul_of_nonneg_left (D.gap hi ha hx) (sq_nonneg (A*‖B.inc‖))
  have h₁ := mul_le_mul_of_nonneg_left (D.ratio v) hp.le
  linarith only [h₀,h₁]

#print axioms transfer

end Form

end NonLocalLib.Application.I6.Graded.Fifth
