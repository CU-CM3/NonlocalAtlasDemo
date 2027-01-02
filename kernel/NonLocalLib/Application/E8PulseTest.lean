module

public import NonLocalLib.Application.E8PathsEvolution
public import NonLocalLib.Application.B8JumpSigns
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import NonLocalLib.Application.E8PulseWeak
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · The spatial pairing in the weak time identity
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E8.Pulse

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm NonLocalLib.Kernel.MintyStep
open NonLocalLib.Application.B8.Jump NonLocalLib.Application.B7.Flow

variable {α c M T r : ℝ}

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {J : X →L[ℝ] H}

open NonLocalLib.Application.E8.Boundary (clip clip_bound clip_eq clip_lip)
open Real (sinh arsinh)
variable {k : ℕ} {a b : ℝ}

variable {x y p q : X} {u w : ℝ → X} {g f : H}

def Tested (α c T : ℝ) (J : X →L[ℝ] H) (u : ℝ → X) :=
  ∃ (U : Paths T H) (p : ℝ → X), MemLp p 2 (clock T) ∧
    (∀ᵐ t ∂clock T, Pair J (u t) (p t) (U t)) ∧
    ∀ w z : ℝ → X, Ascending.Path T w z → MemLp z 2 (clock T) → w 0 = 0 → w T = 0 →
      (∫ t, ⟪U t,J (z t)⟫ ∂clock T) =
        ∫ t, form (kernel α c) (J (p t)) (J (w t)) ∂clock T

theorem Solution.test (hu : Solution J T x u) (hj : Realizes α c J) (ht : 0 < T) :
    Tested α c T J u := by
  obtain ⟨_,v,U,hv,hi,h⟩ := hu
  refine ⟨U,fun t => -v t,hi.neg,h,?_⟩
  intro w z hw hz h₀ hT
  have ha := integrate ht hv hi hw hz h₀ hT
  refine Eq.trans ?_ (ha.trans ?_)
  · apply integral_congr_ae
    filter_upwards [h] with t he
    rw [← he.1,ContinuousLinearMap.adjoint_inner_left]
  · apply integral_congr_ae
    filter_upwards with t
    rw [real_inner_comm,hj.pair]

#print axioms Solution.test

end NonLocalLib.Application.E8.Pulse
