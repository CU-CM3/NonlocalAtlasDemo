module

public import NonLocalLib.Application.B7FlowOperators
public import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Extend the load on a range and represent it in the time Hilbert space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ}


theorem represent {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (Q : Y →ₗ[ℝ] V) (F : Y →ₗ[ℝ] ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ w, |F w| ≤ B * ‖Q w‖) :
    ∃ u : V, ‖u‖ ≤ B ∧ ∀ w, ⟪u,Q w⟫ = F w := by
  obtain ⟨S,hS⟩ := LinearMap.exists_rightInverse_of_surjective Q.rangeRestrict
    Q.range_rangeRestrict
  have hs (x : LinearMap.range Q) : Q (S x) = x.val := by
    have he : Q.rangeRestrict (S x) = x :=
      DFunLike.congr_fun hS x
    exact congrArg Subtype.val he
  let G := F.comp S
  have hg : ∀ x, ‖G x‖ ≤ B * ‖x‖ := by
    intro x
    have h := hb (S x)
    rw [hs x] at h
    exact h
  let A := G.mkContinuous B hg
  obtain ⟨a,ha,he⟩ := exists_extension_norm_eq (LinearMap.range Q) A
  refine ⟨(InnerProductSpace.toDual ℝ V).symm a,?_,fun w => ?_⟩
  · rw [LinearIsometryEquiv.norm_map,he]
    exact G.mkContinuous_norm_le hB hg
  rw [InnerProductSpace.toDual_symm_apply]
  have h := hb (S (Q.rangeRestrict w) - w)
  rw [map_sub,map_sub,hs] at h
  change |F (S (Q.rangeRestrict w)) - F w| ≤ B * ‖Q w - Q w‖ at h
  rw [sub_self,norm_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at h
  exact (ha (Q.rangeRestrict w)).trans h

end NonLocalLib.Application.B7.Flow
