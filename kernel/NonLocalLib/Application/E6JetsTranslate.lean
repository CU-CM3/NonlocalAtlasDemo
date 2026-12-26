module

public import NonLocalLib.Application.E6JetsWindow
public import NonLocalLib.Application.E6JetsUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Uniform approximation on a common compact set by finite tensor sums
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Jets

open E5Harmonic E5Physical Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {F : E × ℝ → ℝ} {r R σ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}

def moved (a : Atom E) (z : E × ℝ) : Atom E :=
  (⟨fun y => a.1.val (y + -z.2),a.1.smooth.comp (contDiff_id.add contDiff_const),
    a.1.compact.comp_homeomorph (Homeomorph.addRight (-z.2))⟩,
    E5Harmonic.shift a.2 z.1)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem translated (a : Atom E) (z x : E × ℝ) :
    jet (tensor (moved a z)) x = jet (tensor a) (x-z) := by
  have ht : tensor (moved a z) = fun w => tensor a (w-z) := by
    funext w
    simp only [tensor,moved,E5Harmonic.shift,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,sub_eq_add_neg]
  have hd := (tensor_diff a).differentiable (by norm_num)
  have h : HasFDerivAt (tensor (moved a z)) (fderiv ℝ (tensor a) (x-z)) x := by
    rw [ht]
    simpa using! (hd (x-z)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub (hasFDerivAt_const z x))
  exact Prod.ext (congrFun ht x) h.fderiv

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem shifted_mem (hF : Function.support F ⊆ Metric.closedBall 0 R) (a : Atom E)
    (hf : ContDiff ℝ ∞ a.1.val) (ha : Function.support (tensor a) ⊆ Metric.ball 0 r) (hr : r ≤ 1) (z : E × ℝ) :
    sectionAt (R+1) F (tensor_diff a) z ∈
      (bounded E (R+1) ⊓ smoothSpace E).map (restrictSum E (R+1)) := by
  have he : sectionAt (R+1) F (tensor_diff a) z =
      F z • visible (R+1) (tensor_diff (moved a z)) := by
    apply ContinuousMap.ext
    intro x
    exact congrArg (F z • ·) (translated a z x.val).symm
  by_cases hh : F z = 0
  · have ht : sectionAt (R+1) F (tensor_diff a) z = 0 := by
      apply ContinuousMap.ext
      intro x
      change F z • jet (tensor a) (x.val-z) = 0
      rw [hh,zero_smul]
    rw [ht]
    exact Submodule.zero_mem _
  rw [he]
  apply Submodule.smul_mem
  have hm : ContDiff ℝ ∞ (moved a z).1.val :=
    hf.comp (contDiff_id.add contDiff_const)
  apply visible_mem (moved a z) hm
  intro x hx
  have h : dist x z < r := by
    rw [dist_eq_norm]
    have he := congrArg Prod.fst (translated a z x)
    have h' := ha (show x-z ∈ Function.support (tensor a) from
      fun hh => hx ((show tensor (moved a z) x = tensor a (x-z) from he).trans hh))
    simpa only [Metric.mem_ball,dist_zero_right] using h'
  have hz : dist z 0 ≤ R := hF hh
  rw [Metric.mem_closedBall]
  linarith only [dist_triangle x z 0,h,hz,hr]

#print axioms shifted_mem

end Jets

end NonLocalLib.Application.E6Continue
