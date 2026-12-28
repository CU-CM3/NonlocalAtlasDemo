module

public import NonLocalLib.Application.H7FifthSurjectivity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Canonical load functions, uniqueness and continuity on the wedge
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}

/-- The candidate is defined on all complex arguments. Its values outside the
admissible set play no part in the integral formulas. -/
def resolve (T : E →ₗ[ℂ] E) (f : E) (z : ℂ) :=
  Function.invFun (pencil T z) f

-- claim: H7-t4-1@1
/-- The complex load equation is solvable without a symmetry hypothesis. -/
theorem resolves [CompleteSpace E] (S : Sectorial T K) (hK : 0 < K) (f : E) :
    Solves T K f (resolve T f) := by
  intro z hz
  exact Function.rightInverse_invFun (pencil_bijective S hK hz).2 f

theorem same_load [CompleteSpace E] (S : Sectorial T K) (hK : 0 < K) (hz : Wedge K z)
    (l : Load T z f g) : resolve T f z = g :=
  (pencil_bijective S hK hz).1 ((resolves S hK f _ hz).trans l.symm)

theorem continuous_load {L : ℂ → E} (S : Sectorial T K) (hK : 0 ≤ K)
    (l : Solves T K f L) : ContinuousOn L {z | Wedge K z} := by
  intro w hw
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h : Tendsto (fun z : ℂ => ‖w-z‖) (𝓝[{z | Wedge K z}] w) (𝓝 0) := by
    have hc : Continuous (fun z : ℂ => ‖w-z‖) := (continuous_const.sub continuous_id).norm
    simpa only [sub_self,norm_zero] using
      (hc.continuousWithinAt (x := w) (s := {z | Wedge K z})).tendsto
  have hh := (h.mul_const ‖T (L w)‖).const_mul (gain K)
  rw [zero_mul,mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact ((l _ hz).temporal S hz hK (l _ hw)).1

#print axioms resolves
#print axioms continuous_load

end NonLocalLib.Application.H7.Fifth
