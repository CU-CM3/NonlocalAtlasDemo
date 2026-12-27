module

public import NonLocalLib.Application.H7SideInverseShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cancellation of a one-sided potential by primitive differentiation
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

theorem first_split (hh : 0 ≤ h) (u : H) : S.potential 1 u =
    (∫ t in (0:ℝ)..h, S.move t u) + S.move h (S.potential 1 u) := by
  have he : S.move h (S.potential 1 u) = ∫ t in (0:ℝ)..1, S.move (t+h) u := by
    rw [potential,← (S.move h).intervalIntegral_comp_comm (S.field_int one_pos u _ _)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    simp only [field,kernel,sub_self,Real.rpow_zero,one_smul,S.add h t hh ht.1,add_comm h t]
  rw [he]
  simpa only [potential,field,kernel,sub_self,Real.rpow_zero,one_smul] using
    S.field_split one_pos hh u

theorem first_injective : Function.Injective (S.potential 1) := by
  intro u v h
  have e : EqOn (fun x => ∫ r in (0:ℝ)..x, S.move r u)
      (fun x => ∫ r in (0:ℝ)..x, S.move r v) (Ici 0) := by
    intro x hx
    exact add_right_cancel (b:=S.move x (S.potential 1 v)) (by
      conv => lhs; rhs; rw [← h]
      rw [← S.first_split hx u,← S.first_split hx v,h])
  have hd (f : H) : HasDerivWithinAt (fun x => ∫ r in (0:ℝ)..x, S.move r f) f (Ici 0) 0 := by
    have hc := S.cont f
    have hh := intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 0) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    rw [S.zero] at hh
    exact hh.hasDerivWithinAt
  have h' := (hd v).congr e (e self_mem_Ici)
  exact ((hd u).derivWithin (uniqueDiffOn_Ici _ _ self_mem_Ici)).symm.trans
    (h'.derivWithin (uniqueDiffOn_Ici _ _ self_mem_Ici))

theorem injective (hp : p ∈ Ioo (0:ℝ) 1) : Function.Injective (S.potential p) := by
  intro u v he
  have h := congrArg (S.potential (1-p)) he
  have hq : 1-p ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr hp.2,sub_le_self _ hp.1.le⟩
  simp only [S.compose hq.1 hp.1,sub_add_cancel] at h
  exact S.first_injective ((smul_right_injective H (beta_pos hq ⟨hp.1,hp.2.le⟩).ne') h)

end Slide

end NonLocalLib.Application.H7.OneSided
