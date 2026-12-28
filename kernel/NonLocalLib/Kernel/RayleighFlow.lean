module

public import NonLocalLib.Kernel.Flow
public import NonLocalLib.Kernel.Semigroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infimum of the dissipation quotient on an invariant class

The infimum can be zero or negative. Only the trajectory after
subtracting a stationary state needs to belong to the class.
-/

@[expose] public section
noncomputable section
open Set NonLocalLib.Kernel.Semigroup
open scoped RealInnerProductSpace
namespace NonLocalLib.Kernel.RayleighFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ratios (A : E →L[ℝ] E) (P : E → Prop) : Set ℝ :=
  {s | ∃ x : E, P x ∧ x ≠ 0 ∧ s = -⟪x,A x⟫ / ‖x‖ ^ 2}

def bottom (A : E →L[ℝ] E) (P : E → Prop) := sInf (ratios A P)

theorem lower (A : E →L[ℝ] E) (P : E → Prop) :
    BddBelow (ratios A P) := by
  refine ⟨-‖A‖,?_⟩
  rintro _ ⟨x,_,hx,rfl⟩
  have h := (real_inner_le_norm x (A x)).trans
    (mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg x))
  rw [le_div_iff₀ (by positivity : 0 < ‖x‖ ^ 2)]
  linarith

theorem test (A : E →L[ℝ] E) (P : E → Prop) {x : E} (hx : P x) :
    ⟪x,A x⟫ ≤ -bottom A P * ‖x‖ ^ 2 := by
  by_cases h : x = 0
  · simp [h]
  have hl := csInf_le (lower A P) (show -⟪x,A x⟫ / ‖x‖ ^ 2 ∈ ratios A P from
    ⟨x,hx,h,rfl⟩)
  rw [le_div_iff₀ (by positivity : 0 < ‖x‖ ^ 2)] at hl
  unfold bottom
  linarith

theorem subtract [CompleteSpace E] (A : E →L[ℝ] E) (P : E → Prop) (u k : E) (hk : A k = 0)
    (hp : ∀ t, 0 ≤ t → P (evolve A u t - k)) {T : ℝ} (ht : 0 ≤ T) :
    ‖evolve A u T - k‖ ≤ Real.exp (-bottom A P * T) * ‖u - k‖ := by
  have hd : ∀ t, HasDerivAt (fun s => evolve A u s - k) (A (evolve A u t - k)) t := by
    intro t
    rw [map_sub,hk,sub_zero]
    exact (derivative A u t).sub_const _
  have hc := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  simpa only [initial] using Flow.decay ht _ hc.continuousOn
    (fun t h => ⟨_,hd t,test A P (hp t h.1.le)⟩)

#print axioms subtract

end NonLocalLib.Kernel.RayleighFlow
