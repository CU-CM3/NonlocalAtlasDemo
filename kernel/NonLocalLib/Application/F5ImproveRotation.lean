module

public import NonLocalLib.Application.F5ImproveNormal
public import NonLocalLib.Application.F5ImproveRadii
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# F5, normalization and orthogonal change of coordinates
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

open scoped InnerProductSpace

def unitNormal (v : X) := ‖v‖⁻¹ • v

theorem unormal (hp : 0 < ‖v‖) : ‖unitNormal v‖ = 1 := by
  rw [unitNormal,norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']

theorem shrink_estimate (hD : 0 < D) (hP : 0 < P) (hε : 0 ≤ ε)
    (hn : P/2 ≤ ‖v‖) (hx : ‖x‖ ≤ shrinkRadius D)
    (hs : |⟪v,x⟫| ≤ D * ε * ‖x‖^2 * P + 2*ε*(shrinkRadius D * P/16)) :
    |⟪unitNormal v,x⟫| ≤ (1/2:ℝ)*shrinkRadius D*ε := by
  have hh := shrink_bounds hD
  have hp := (half_pos hP).trans_le hn
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2)
    (show 0 ≤ D*ε*P by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hh.2.2
    (mul_nonneg (mul_nonneg hε hP.le) hh.1.le)
  have h₃ := mul_le_mul_of_nonneg_right hn (mul_nonneg hε hh.1.le)
  rw [unitNormal,real_inner_smul_left,abs_mul,abs_of_pos (by positivity : 0 < ‖v‖⁻¹),
    inv_mul_le_iff₀ hp]
  linarith

theorem rotated (hu : ‖e‖ = 1) (hv : ‖v‖ = 1) :
    ∃ U : X ≃ₗᵢ[ℝ] X, U e = v := by
  exact ⟨(Submodule.span ℝ ({e-v} : Set X))ᗮ.reflection,Submodule.reflection_sub (hu.trans hv.symm)⟩

#print axioms shrink_estimate

end NonLocalLib.Application.F5.ClassicalArea
