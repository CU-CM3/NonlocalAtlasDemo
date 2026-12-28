module

public import NonLocalLib.Application.I6FifthInjection
public import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A weak functional bounded in the inclusion norm is an L² load
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open InnerProductSpace
variable {H F : Type*} [NormedAddCommGroup H] [NormedAddCommGroup F]
    [InnerProductSpace ℝ H] [InnerProductSpace ℝ F] [CompleteSpace H] [CompleteSpace F]

theorem recover_load (I : F →L[ℝ] H) (hinj : Function.Injective I)
    (v : F) {R : ℝ} (hr : 0 ≤ R) (h : ∀ w, |⟪v,w⟫| ≤ R * ‖I w‖) :
    ∃ f : H, I.adjoint f = v ∧ ‖f‖ ≤ R := by
  let E : F ≃ₗ[ℝ] LinearMap.range I.toLinearMap := LinearEquiv.ofInjective I.toLinearMap hinj
  let f := (innerSL ℝ v).toLinearMap.comp E.symm.toLinearMap
  have hb (x : LinearMap.range I.toLinearMap) : ‖f x‖ ≤ R*‖x‖ := by
    obtain ⟨w,rfl⟩ := E.surjective x
    have he : ‖f (E w)‖ = |⟪v,w⟫| := by
      change ‖⟪v,E.symm (E w)⟫‖ = _
      rw [E.symm_apply_apply,Real.norm_eq_abs]
    rw [he]
    exact h w
  let q := f.mkContinuous R hb
  have hq : ‖q‖ ≤ R := LinearMap.mkContinuous_norm_le _ hr _
  obtain ⟨g,hg,hn⟩ := exists_extension_norm_eq _ q
  refine ⟨(toDual ℝ H).symm g,?_,?_⟩
  · apply ext_inner_right ℝ
    intro w
    rw [I.adjoint_inner_left]
    change (toDual ℝ H) ((toDual ℝ H).symm g) (I w) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    change g (E w) = _
    rw [hg]
    change ⟪v,E.symm (E w)⟫ = _
    rw [E.symm_apply_apply]
  rw [LinearIsometryEquiv.norm_map,hn]
  exact hq

#print axioms recover_load

end NonLocalLib.Application.I6.Graded.Fifth
