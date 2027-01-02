module

public import NonLocalLib.Kernel.BondCompactMinimum
public import NonLocalLib.Kernel.Lifting
public import NonLocalLib.Kernel.SignedParameter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Changing the space of the resolvent test

The compact form is inverted on the test space X, but the spectral
parameter can equally be tested on the displacement space Z. Transfer
the resolvent explicitly at every nonzero point.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.SignedEquilibrium

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open BondMinimum Variational

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace X]

variable [CompleteSpace Z]

theorem transfer (J : X →L[ℝ] Z) (T : Z →L[ℝ] X) {r : ℝ} (hr : r ≠ 0)
    (h : r ∉ spectrum ℝ (T.comp J)) : r ∉ spectrum ℝ (J.comp T) := by
  rw [spectrum.notMem_iff,ContinuousLinearMap.isUnit_iff_bijective] at h ⊢
  change Function.Bijective (fun x => r • x - T (J x)) at h
  change Function.Bijective (fun y => r • y - J (T y))
  constructor
  · intro y z he
    change r • y - J (T y) = r • z - J (T z) at he
    have ht : T y = T z := by
      apply h.1
      simpa only [map_sub,map_smul] using congrArg T he
    rw [ht] at he
    exact (smul_right_injective _ hr) (sub_left_inj.mp he)
  intro y
  obtain ⟨x,hx⟩ := h.2 (T y)
  change r • x - T (J x) = T y at hx
  have ht : T (r⁻¹ • (y + J x)) = x := by
    rw [map_smul,map_add,← sub_eq_iff_eq_add.mp hx,inv_smul_smul₀ hr]
  refine ⟨r⁻¹ • (y + J x),?_⟩
  change r • (r⁻¹ • (y + J x)) - J (T (r⁻¹ • (y + J x))) = y
  rw [ht,smul_inv_smul₀ hr,add_sub_cancel_right]

theorem resonance_iff (J : X →L[ℝ] Z) (T : Z →L[ℝ] X) (t : ℝ) :
    Resonant (J.comp T) t ↔ Resonant (T.comp J) t := by
  constructor
  · rintro ⟨ht,hs⟩
    exact ⟨ht,Classical.byContradiction fun h => transfer J T (neg_ne_zero.mpr (inv_ne_zero ht)) h hs⟩
  rintro ⟨ht,hs⟩
  exact ⟨ht,Classical.byContradiction fun h => transfer T J (neg_ne_zero.mpr (inv_ne_zero ht)) h hs⟩

end NonLocalLib.Kernel.SignedEquilibrium
