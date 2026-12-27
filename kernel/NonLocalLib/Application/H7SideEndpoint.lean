module

public import NonLocalLib.Application.H7SideFlux
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A normalized endpoint profile for the one-sided Dirichlet problem

Here k in the active coordinate is the function x^(p−1). Its mass and overlap quantities
are written as scalar integrals. The correction coefficient enforces zero mean.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
    {B R W h β δ s α : ℝ} {m : X →ₗ[ℝ] X}
variable [CompleteSpace H] {t p q : ℝ}
variable {L : Direction i m} {Rgt : Direction i (LinearMap.id-m)} {c F : ℝ}
variable {n : X →ₗ[ℝ] X} {T : Direction i n} {P : Response a i V} {e k : H}
open Slide

structure Power (L : Direction i m) (e k : H) (p : ℝ) : Prop where
  order : p ∈ Ioo (1/2:ℝ) 1
  mass : ⟪k,e⟫ = 1/p
  primitive : L.S.potential p e = L.S.potential 1 k
  weighted : L.x k = p • L.S.potential p e
  overlap : ∀ t ∈ Icc (0:ℝ) 1, ⟪L.S.move t k,k⟫ =
    ∫ r in t..1, kernel p (r-t) * kernel p r

namespace Power

omit [CompleteSpace H] in
theorem range (Z : Power L e k p) : p ∈ Ioo (0:ℝ) 1 :=
  ⟨lt_trans (by norm_num) Z.order.1,Z.order.2⟩

def coeff (S : Slide H) (p : ℝ) (e f : H) := p * ⟪S.potential p f,e⟫

def adjusted (S : Slide H) (p : ℝ) (e k f : H) :=
  coeff S p e f • k - S.potential p f

omit [CompleteSpace H] in
theorem adjust_zero (Z : Power L e k p) (f : H) :
    ⟪adjusted L.S p e k f,e⟫ = 0 := by
  have hp := Z.range.1
  rw [adjusted,inner_sub_left,real_inner_smul_left,Z.mass,coeff]
  field_simp
  ring

omit [CompleteSpace H] in
theorem coeff_bound (D : Ends L T e) (hp : 0 < p) (f : H) :
    |coeff L.S p e f| ≤ ‖f‖ := by
  rw [coeff,abs_mul,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (L.S.potential_bound hp f) (norm_nonneg _))) hp.le).trans_eq ?_
  rw [D.unit]
  field_simp

theorem adjust_integral (Z : Power L e k p) (f : H) :
    L.S.potential (1-p) (adjusted L.S p e k f) =
      betaValue (1-p) p • (coeff L.S p e f • e - L.S.potential 1 f) := by
  have hq := sub_pos.mpr Z.range.2
  change L.S.op hq (adjusted L.S p e k f) = _
  rw [adjusted,map_sub,map_smul,op_eq,op_eq,L.S.endpoint Z.range Z.primitive,
    L.S.compose hq Z.range.1,sub_add_cancel,smul_sub,smul_comm (coeff _ _ _ _)]

end Power

end NonLocalLib.Application.H7.OneSided
