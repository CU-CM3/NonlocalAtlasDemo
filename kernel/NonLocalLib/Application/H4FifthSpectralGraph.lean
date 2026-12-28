module

public import NonLocalLib.Application.H4FifthTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The exact domain of a semigroup generator through dual eigenprobes
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real
namespace Unique
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u v d e : ℝ → E} {β a t : ℝ} {μ : ℕ → ℝ} {J : ℕ → E →L[ℝ] ℝ}
variable {T : ℝ → E →L[ℝ] E} {x y : E}

/-- The ordinary heat action diagonalized by a separating family
of continuous linear measurements. -/
structure Diagonal (T : ℝ → E →L[ℝ] E) (μ : ℕ → ℝ)
    (J : ℕ → E →L[ℝ] ℝ) : Prop where
  action : Action T
  complete : Separates J
  eigen : ∀ s ≥ 0, ∀ n x, J n (T s x) = exp (-μ n*s) * J n x

namespace Diagonal

variable (k : Diagonal T μ J)
include k

omit [CompleteSpace E] in
theorem projected (hd : graph T x y) (n : ℕ) : J n y = -μ n * J n x := by
  have hv := (J n).hasFDerivAt.comp_hasDerivWithinAt 0 hd
  have he : HasDerivAt (fun s => exp (-μ n*s) * J n x) (-μ n * J n x) 0 := by
    simpa only [mul_one,mul_zero,exp_zero,one_mul] using
      (((hasDerivAt_id' (0:ℝ)).const_mul (-μ n)).exp).mul_const (J n x)
  exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ hv
    (he.hasDerivWithinAt.congr_of_mem (fun s hs => k.eigen s hs n x) self_mem_Ici)

theorem primitive (hs : 0 ≤ t) (hd : ∀ n, J n y = -μ n * J n x) :
    T t x - x = prim (orbit T y) t := by
  apply k.complete
  intro n
  rw [map_sub,k.eigen t hs,prim,← (J n).intervalIntegral_comp_comm
    ((k.action.strong y).intervalIntegrable 0 t)]
  symm
  have ht : ∀ s ∈ Ioo 0 t,
      HasDerivAt (fun r => exp (-μ n*r)*J n x) (J n (orbit T y s)) s := by
    intro s hs'
    rw [orbit,k.eigen s hs'.1.le,hd n]
    have he := (((hasDerivAt_id' s).const_mul (-μ n)).exp).mul_const (J n x)
    rw [mul_one,mul_assoc] at he
    exact he
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
    (f:=fun r => exp (-μ n*r)*J n x)
    (((continuous_const.mul continuous_id).rexp.mul continuous_const).continuousOn) ht
    (((J n).continuous.comp (k.action.strong y)).intervalIntegrable _ _)
  simpa only [mul_zero,exp_zero,one_mul] using hi

theorem domain : graph T x y ↔ ∀ n, J n y = -μ n * J n x := by
  refine ⟨k.projected,fun hd => ?_⟩
  have hh := (prim_deriv (k.action.strong y) 0).add_const x
  rw [show orbit T y 0 = y from k.action.start _] at hh
  refine hh.hasDerivWithinAt.congr_of_mem ?_ self_mem_Ici
  intro r hr
  exact sub_eq_iff_eq_add.mp (k.primitive hr hd)

#print axioms domain

end Diagonal
end Unique

end NonLocalLib.Application.H4.Fifth
