module

public import NonLocalLib.Application.H7SideAbel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional shift estimate without assuming an inverse estimate on the trial space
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

open Slide
namespace Direction
variable (L : Direction i m)

theorem recover (hs : s ∈ Ioo (0:ℝ) 1) (u : X) :
    L.S.potential s (L.frac hs.2 u) = betaValue s (1-s) • i u := by
  rw [frac_eq,L.S.compose hs.1 (sub_pos.mpr hs.2),show s+(1-s)=1 by ring,L.primitive]

def shiftFactor (s : ℝ) := 2/s/betaValue s (1-s)

theorem shiftFactor_pos (hs : s ∈ Ioo (0:ℝ) 1) : 0 < shiftFactor s :=
  div_pos (div_pos (by norm_num) hs.1) (beta_pos ⟨hs.1,hs.2.le⟩ ⟨sub_pos.mpr hs.2,sub_le_self _ hs.1.le⟩)

theorem fractional_shift (hs : s ∈ Ioo (0:ℝ) 1) (u : X) (ht : 0 ≤ t) :
    ‖L.S.move t (i u) - i u‖ ≤ shiftFactor s * t^s * ‖L.frac hs.2 u‖ := by
  have h := L.S.potential_shift ⟨hs.1,hs.2.le⟩ ht (L.frac hs.2 u)
  rw [L.recover hs,map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (beta_pos ⟨hs.1,hs.2.le⟩ ⟨sub_pos.mpr hs.2,sub_le_self _ hs.1.le⟩).le] at h
  apply (mul_le_mul_iff_right₀ (beta_pos ⟨hs.1,hs.2.le⟩ ⟨sub_pos.mpr hs.2,sub_le_self _ hs.1.le⟩)).mp
  refine h.trans_eq ?_
  unfold shiftFactor
  have h₁ := beta_pos ⟨hs.1,hs.2.le⟩ ⟨sub_pos.mpr hs.2,sub_le_self _ hs.1.le⟩
  field_simp

#print axioms fractional_shift

end Direction

end NonLocalLib.Application.H7.OneSided
