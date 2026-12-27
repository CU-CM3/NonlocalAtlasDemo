module

public import NonLocalLib.Application.H7SideInjective
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Commuting two integrations and identifying the endpoint power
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

namespace Slide
variable (S : Slide H)

theorem beta_symm (p q : ℝ) : betaValue p q = betaValue q p := by
  have h := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1)
    (fun r => kernel p r * kernel q (1-r)) 1
  rw [sub_self,sub_zero] at h
  simpa only [sub_sub_cancel,mul_comm,betaValue] using h.symm

theorem commute (hp : 0 < p) (hq : 0 < q) (u : H) :
    S.potential p (S.potential q u) = S.potential q (S.potential p u) := by
  rw [S.compose hp hq,S.compose hq hp,beta_symm p q,add_comm p q]

omit [CompleteSpace H] in
theorem potential_smul (hp : 0 < p) (r : ℝ) (u : H) :
    S.potential p (r • u) = r • S.potential p u :=
  (S.op hp).map_smul r u

theorem endpoint (hp : p ∈ Ioo (0:ℝ) 1) {e k : H}
    (hk : S.potential p e = S.potential 1 k) :
    S.potential (1-p) k = betaValue (1-p) p • e := by
  apply S.first_injective
  rw [S.commute one_pos (sub_pos.mpr hp.2),← hk,S.compose (sub_pos.mpr hp.2) hp.1,
    sub_add_cancel,S.potential_smul one_pos]

#print axioms endpoint

end Slide

end NonLocalLib.Application.H7.OneSided
