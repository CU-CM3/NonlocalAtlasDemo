module
public import NonLocalLib.Kernel.LocalScreenEstimate
public import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extend a relation with a two-point height estimate to a global Lipschitz graph
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {s t K M : ℝ} {f g : E → ℝ} {y z : E}

open TopologicalSpace
variable {V : E → ℝ → ℝ} {a b c l u : ℝ}
variable {T : E → ℝ → Prop} {C : ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem extend_height (h : ∀ x t, T x t → ∀ y u, T y u → t < u → u-t ≤ C * dist x y) :
    ∃ g : E → ℝ, LipschitzWith (Real.toNNReal C) g ∧ ∀ x t, T x t → g x = t := by
  classical
  have hl (x t) (hx : T x t) (y u) (hy : T y u) :
      dist t u ≤ (Real.toNNReal C : ℝ) * dist x y := by
    rcases lt_trichotomy t u with ht|ht|ht
    · rw [Real.dist_eq,abs_of_neg (by linarith),neg_sub]
      exact (h x t hx y u hy ht).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
    · rw [ht,dist_self]; positivity
    · rw [Real.dist_eq,abs_of_pos (by linarith),dist_comm x y]
      exact (h y u hy x t hx ht).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  let A := {x | ∃ t, T x t}
  let j := fun x : E => if h : ∃ t, T x t then Classical.choose h else 0
  have hj : ∀ x ∈ A, T x (j x) := by
    intro x hx
    simpa only [j,dite_eq_left (show ∃ t, T x t from hx)] using Classical.choose_spec
      (show ∃ t, T x t from hx)
  have hg : LipschitzOnWith (Real.toNNReal C) j A :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => hl _ _ (hj _ hx) _ _ (hj _ hy)
  obtain ⟨g,hg,he⟩ := hg.extend_real
  refine ⟨g,hg,fun x t ht => ?_⟩
  have hx : x ∈ A := ⟨t,ht⟩
  rw [← he hx]
  exact dist_le_zero.mp (by simpa using hl _ _ (hj _ hx) _ _ ht)

#print axioms extend_height

end NonLocalLib.Kernel.Slicing
